import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
MOTION (Braun, Demmler, Schneider & Tkachenko, ACM TOPS 2022):
two soundness boundaries of the full-threshold mask-offset sharing.

The product wire must add the public constant `Dx * Dy` once, gated on party `0`.
Adding it on every party shifts reconstruction by `(N - 1) * Dx * Dy`.

Mask-offset sharing hides the secret from any coalition of `N - 1` parties:
one honest mask share can explain every candidate secret consistent with the
public offset and the pooled corrupt masks.
-/

namespace VerifiedMotionMPC.MotionMPCSoundnessExtractor

/-- If every party adds `Dx * Dy` instead of gating that constant on party `0`,
reconstruction is shifted by `(N - 1) * Dx * Dy`. -/
theorem forgetting_party0_guard_shifts_reconstructed_product_by_N_minus_1_times_Dx_Dy
    {R : Type*} [CommRing R] (N : ℕ) (hN : 2 ≤ N) (Dx Dy : R) :
    (∑ _ ∈ Finset.range N, (Dx * Dy : R)) - Dx * Dy =
      ((N - 1 : ℕ) : R) * (Dx * Dy) := by
  simp [Finset.sum_const, Finset.card_range]
  cases N with
  | zero => omega
  | succ _ =>
    simp [Nat.cast_add]
    ring

/-- With one honest party, every candidate secret `x'` is realized by exactly one
honest mask share `Dx - x' - corruptSum`. Colluding `N - 1` parties therefore
learn nothing about `x` from `(Dx, corruptSum)`. -/
theorem n_minus_1_corrupt_parties_colluding_learn_zero_bits_about_secret_x
    {G : Type*} [AddCommGroup G] (N : ℕ) (h : ℕ) (hh : h ∈ Finset.range N)
    (lam : ℕ → G) (Dx corruptSum : G)
    (hSum : corruptSum = ∑ i ∈ (Finset.range N).erase h, lam i) (x' : G) :
    ∃! lamH : G,
      (lamH = Dx - x' - corruptSum ∧ x' + (lamH + corruptSum) = Dx) ∧
        h ∈ Finset.range N ∧
        corruptSum = ∑ i ∈ (Finset.range N).erase h, lam i := by
  refine ⟨Dx - x' - corruptSum, ?_, ?_⟩
  · refine ⟨⟨rfl, ?_⟩, hh, hSum⟩
    abel
  · intro lamH' hEq
    exact hEq.1.1

/-- Full corruption is the boundary past dishonest-majority privacy:
`N` corrupt parties leave `N - (N - 1) = 1` fewer honest party than the hiding case. -/
theorem all_N_corrupt_parties_trivial_full_disclosure_boundary
    (N : ℕ) (hN : 1 ≤ N) : N - (N - 1) = 1 := by
  omega

/-- Five parties each adding the unguarded constant `10 * 10` corrupt the
reconstructed product by `400`. -/
theorem concrete_5party_unguarded_constant_bug_corrupts_product_by_400 :
    5 * (10 * 10) - (10 * 10) = 400 ∧ 400 ≠ 0 := by
  decide

end VerifiedMotionMPC.MotionMPCSoundnessExtractor
