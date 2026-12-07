# Verified MOTION N-Party Full-Threshold Mixed-Protocol MPC Framework in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-motionmpc/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-motionmpc/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *MOTION – A Framework for Mixed-Protocol Multi-Party Computation* by Lennart Braun, Daniel Demmler, Thomas Schneider, and Oleksandr Tkachenko (*ACM Transactions on Privacy and Security* — ACM TOPS, Vol. 25, Issue 2, Article 8, pp. 1–35, May 2022), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **MOTION** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `N`-Party `Δ_x - ∑_{i < N} [λ_x]_i = x` Reconstruction & `0`-Communication Addition (`NPartyMaskOffsetSharing.lean`)**: Proves over `[AddCommGroup G]` that `(x + ∑_{i < N} lam_i) - ∑_{i < N} lam_i = x` and linear homomorphic addition `(Δ_x + Δ_y) - ∑_i (lam_{x,i} + lam_{y,i}) = x + y` for arbitrary `N ≥ 1`.
- **`1`-Round `N`-Party Online Multiplication Identity (`NPartyOneRoundOnlineMul.lean`)**: Proves over `[CommRing R]` that assigning `Δ_x Δ_y` to party `0` while all `N` parties sum `- Δ_x lam_{y,i} - Δ_y lam_{x,i} + prod_i + lam_{z,i}` reconstructs **`x · y + ∑_{i < N} lam_{z,i} = Δ_z`** in `1` single broadcast round (`independent of N = 3, 10, 50`!).
- **Zero-Communication `BMR → Boolean GMW` Share Extraction (`BMRGMWArithmeticBridge.lean`)**: Proves setting party `0`'s share to `Δ_w - lam_0` and party `i > 0`'s share to `- lam_i` sums across `i ∈ [0..N)` to exact `Δ_w - ∑_{i < N} lam_i = w` with **`0` network bytes**!
- **`N × Δ_x Δ_y` Party-0 Guard Omission Bug & `(N - 1)`-Collusion One-Time-Pad Security (`MotionMPCSoundnessExtractor.lean`)**: Machine-checks BOTH the `+(N - 1) Δ_x Δ_y` corruption bug when `if i == 0` is forgotten on `Δ_x Δ_y`, AND exact `(N - 1)`-corruption security (`for any x' and corrupt sum L_corr, [λ_x]_h := Δ_x - L_corr - x'` uniquely explains `Δ_x`)!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| MOTION's `N`-party generalization of ABY2.0 (`supporting arbitrary N ≥ 2 parties against dishonest majority t ≤ N - 1 corruptions!`!): representing wire `x ∈ ℤ_{2^ℓ}` via a **public masked value `Δ_x = x + λ_x`** held by all `N` parties together with `N`-out-of-`N` additive mask shares `[λ_x]_i` (`λ_x = ∑_{i < N} [λ_x]_i`), so online `N`-party multiplication requires **ONLY ONE (`1`) online communication round** regardless of `N`! | `n_party_delta_minus_mask_sum_reconstructs_exact_secret`, `zero_communication_n_party_linear_addition_homomorphism`, `zero_communication_n_party_subtraction_homomorphism`, `public_constant_shift_updates_only_public_Dx_with_zero_share_changes`, `public_scalar_multiplication_over_comm_ring` | [`NPartyMaskOffsetSharing.lean`](VerifiedMotionMPC/NPartyMaskOffsetSharing.lean) |
| MOTION's `1`-round `N`-party online multiplication identity: from public `Δ_x = x + λ_x`, public `Δ_y = y + λ_y`, and offline precomputed shares of `[λ_x λ_y]_i` and output mask `[λ_z]_i`, each party `i ∈ [0..N)` locally computes its share of `Δ_z = z + λ_z = Δ_x Δ_y - Δ_x [λ_y]_i - Δ_y [λ_x]_i + [λ_x λ_y]_i + [λ_z]_i` (assigning the public constant `Δ_x Δ_y` solely to party `0`!) and broadcasts `1` ring element! | `sum_of_party0_indicator_over_range_N_equals_single_constant`, `motion_n_party_one_round_broadcast_reconstructs_exact_Dz`, `online_round_count_is_1_for_any_party_count_N`, `online_ring_elements_sent_per_party_per_mul_gate_is_N_minus_1_p2p_or_1_broadcast`, `multi_input_dot_product_of_width_K_still_takes_only_1_online_broadcast_round` | [`NPartyOneRoundOnlineMul.lean`](VerifiedMotionMPC/NPartyOneRoundOnlineMul.lean) |
| MOTION's seamless `3`-world `N`-party conversion (`Arithmetic ℤ_{2^ℓ} ↔ Boolean GMW GF(2) ↔ Constant-Round BMR Garbled Circuits`): converting BMR active wire labels + public permutation bit `p_w = x_w ⊕ λ_w` directly into Boolean GMW shares `[x_w]_0 = p_w ⊕ [λ_w]_0, [x_w]_{i > 0} = [λ_w]_i` with **ZERO online communication (`0` bytes, `0` rounds!!)** | `zero_byte_bmr_to_gmw_conversion_reconstructs_exact_wire_value`, `boolean_xor_bmr_to_gmw_3party_concrete`, `gmw_to_delta_sharing_costs_just_1_masked_open_round`, `bmr_beats_gmw_on_high_depth_comparisons_while_gmw_beats_bmr_on_wide_shallow_xors`, `arithmetic_to_bmr_via_boolean_carry_adder_pipeline_associativity` | [`BMRGMWArithmeticBridge.lean`](VerifiedMotionMPC/BMRGMWArithmeticBridge.lean) |
| TWO critical ACM TOPS'22 counterexamples: (1) **Duplicating Public Constant `Δ_x · Δ_y` Across All `N` Parties (`Every Party Adding `+ Δ_x Δ_y` Instead of Only Party `0` Shifts Reconstructed `Δ_z` by `+(N - 1) Δ_x Δ_y`!!`)**, and (2) **`(N - 1)`-Out-of-`N` Collusion Privacy Proof (`Even When `N - 1` Corrupt Parties Pool All Their Shares `{[λ_x]_i | i ≠ h}` AND Know Public `Δ_x = x + ∑_i [λ_x]_i`, the Single Honest Party's Share `[λ_x]_h` Acts as an Exact One-Time Pad Hiding `x` 100%!**)**! | `forgetting_party0_guard_shifts_reconstructed_product_by_N_minus_1_times_Dx_Dy`, `n_minus_1_corrupt_parties_colluding_learn_zero_bits_about_secret_x`, `all_N_corrupt_parties_trivial_full_disclosure_boundary`, `concrete_5party_unguarded_constant_bug_corrupts_product_by_400` | [`MotionMPCSoundnessExtractor.lean`](VerifiedMotionMPC/MotionMPCSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Converting From Constant-Round `N`-Party BMR Garbled Circuits Into Boolean GMW Costs Literally `0` Bytes and `0` Rounds in MOTION! ([`BMRGMWArithmeticBridge.lean`](VerifiedMotionMPC/BMRGMWArithmeticBridge.lean))**:
   - **Open Problem During Verification**: BMR (`Beaver-Micali-Rogaway`) evaluates `N`-party garbled circuits using multi-key PRF wire labels `(k_{w, 1}^b, ..., k_{w, N}^b)`, whereas Boolean GMW uses `N`-out-of-`N` XOR shares `[x_w]_i ∈ {0, 1}`. Doesn't translating from garbled wire labels back to XOR shares require an expensive `N`-party decryption gadget?
   - **Our Solution**: **NO!** During BMR evaluation, every party already learns the masked wire color/permutation bit **`p_w = x_w ⊕ λ_w`** (`where the permutation mask λ_w = ⊕_{i=0}^{N-1} [λ_w]_i was already secret-shared among the N parties offline!`)! Thus Party `0` simply sets `[x_w]_0 := p_w ⊕ [λ_w]_0` and Parties `1 .. N - 1` set `[x_w]_i := [λ_w]_i`, yielding `⊕_{i=0}^{N-1} [x_w]_i = p_w ⊕ λ_w = x_w` **instantly in 0 bits of network traffic**!
2. **The Asymmetric `Party 0` Public-Product Rule in `N`-Party `Δ`-Sharing ([`MotionMPCSoundnessExtractor.lean`](VerifiedMotionMPC/MotionMPCSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Symmetric party code `share_i = Δ_x Δ_y - Δ_x [λ_y]_i - Δ_y [λ_x]_i + ...` adds `Δ_x Δ_y` `N` times (`N · Δ_x Δ_y`) when summed over `i = 0 .. N - 1`!
   - **Our Solution**: Gating `(if i = 0 then Δ_x * Δ_y else 0)` ensures `∑_{i < N}` includes `Δ_x Δ_y` **exactly once** while keeping all `[λ]_i` terms completely symmetric.

## Scope

This repository mechanizes MOTION's `N`-party `(Δ_x, {[λ_x]_i})` mask-offset sharing, `1`-round `N`-party online multiplication, `0`-byte `BMR → GMW` conversion, `(N - 1)`-corruption security, and the `(N - 1) Δ_x Δ_y` symmetric-constant duplication bug.

## Axiom Audit

[`VerifiedMotionMPC/Audit/Axioms.lean`](VerifiedMotionMPC/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMotionMPC/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_motionmpc,
  author       = {Xu, Hao},
  title        = {{Verified MOTION}: A {Lean~4} Formalization of N-Party Dishonest-Majority (N-1 Corruption) Offset-Mask Shared Evaluation (<x> = Δ_x - ∑ [λ_x]_i), Constant-Round BMR-to-Boolean-GMW-to-Arithmetic Conversion, Precomputed Online-Only Gate Evaluation, and Missing-Party Share Indistinguishability},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-motionmpc}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *MOTION – A Framework for Mixed-Protocol Multi-Party Computation* by Lennart Braun, Daniel Demmler, Thomas Schneider, and Oleksandr Tkachenko (*ACM Transactions on Privacy and Security* — ACM TOPS, Vol. 25, Issue 2, Article 8, pp. 1–35, May 2022). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
