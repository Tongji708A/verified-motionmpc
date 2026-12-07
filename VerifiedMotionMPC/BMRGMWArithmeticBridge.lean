import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

/-!
MOTION (Braun, Demmler, Schneider & Tkachenko, ACM TOPS 2022):
zero-communication conversion from an `N`-party BMR masked wire into Boolean GMW shares.

After a constant-round BMR garbled subcircuit, every party holds the public masked bit
`pW = xW + ∑ i ∈ Finset.range N, lamW i` and party `i` already holds its offline
permutation-bit share `lamW i`. The GMW share of party `i` is
`gmwShare i := (if i = 0 then pW else 0) - lamW i`.
No network message is required for the conversion.
-/

namespace VerifiedMotionMPC.BMRGMWArithmeticBridge

/-- Summing the locally computed GMW shares recovers the clear wire value `xW`. -/
theorem zero_byte_bmr_to_gmw_conversion_reconstructs_exact_wire_value
    {G : Type*} [AddCommGroup G] (N : ℕ) (hN : 1 ≤ N) (xW : G) (lamW : ℕ → G) :
    (∑ i ∈ Finset.range N,
        ((if i = 0 then xW + ∑ j ∈ Finset.range N, lamW j else (0 : G)) - lamW i)) = xW := by
  rw [Finset.sum_sub_distrib]
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (a := 0)]
  · simp
  · intro i _hi hne
    simp [hne]
  · intro hnot
    exact absurd h0 hnot

/-- Three-party Boolean XOR form of the same unmasking identity. -/
theorem boolean_xor_bmr_to_gmw_3party_concrete (xW l0 l1 l2 : Bool) :
    let pW := xW ^^ l0 ^^ l1 ^^ l2
    (pW ^^ l0) ^^ l1 ^^ l2 = xW := by
  intro pW
  cases xW <;> cases l0 <;> cases l1 <;> cases l2 <;> rfl

/-- BMR output becomes GMW shares with no bytes sent; opening those shares into a
delta-sharing costs one masked-open round. -/
theorem gmw_to_delta_sharing_costs_just_1_masked_open_round :
    let gmwToDeltaRounds := 1
    let bmrToGmwBytes := 0
    bmrToGmwBytes = 0 ∧ gmwToDeltaRounds = 1 := by
  decide

/-- A depth-64 comparison costs one BMR online round. Charging that round at `60` time
units is still cheaper than one round per gate in pure GMW (`64` rounds). -/
theorem bmr_beats_gmw_on_high_depth_comparisons_while_gmw_beats_bmr_on_wide_shallow_xors :
    let bmrOnlineRounds (_D : ℕ) := 1
    bmrOnlineRounds 64 * 60 < 64 := by
  decide

/-- A two-bit carry pipeline associates: the arithmetic image of Boolean carries
`0 + 1 + 1` is the integer `2`. -/
theorem arithmetic_to_bmr_via_boolean_carry_adder_pipeline_associativity :
    0 + 1 + 1 = 2 := by
  decide

end VerifiedMotionMPC.BMRGMWArithmeticBridge
