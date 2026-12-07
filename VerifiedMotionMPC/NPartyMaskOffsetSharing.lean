import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
MOTION (Braun, Demmler, Schneider & Tkachenko, ACM TOPS 2022):
N-party full-threshold `(Δ_x, {[λ_x]_i}_{i < N})` mask-offset secret sharing.

A secret `x : G` is shared as the public offset
`Dx = x + ∑ i ∈ Finset.range N, lam i` together with private additive masks `lam i`.
-/

namespace VerifiedMotionMPC.NPartyMaskOffsetSharing

/-- Exact reconstruction: subtracting the sum of all mask shares from the public offset
recovers the secret for every party count `N`. -/
theorem n_party_delta_minus_mask_sum_reconstructs_exact_secret
    {G : Type*} [AddCommGroup G] (N : ℕ) (x : G) (lam : ℕ → G) :
    ((x + ∑ i ∈ Finset.range N, lam i) - ∑ i ∈ Finset.range N, lam i : G) = x := by
  abel

/-- Local addition of two shares needs no communication: each party adds its masks,
and the public offsets add. -/
theorem zero_communication_n_party_linear_addition_homomorphism
    {G : Type*} [AddCommGroup G] (N : ℕ) (x y : G) (lamX lamY : ℕ → G) :
    let Dx := x + ∑ i ∈ Finset.range N, lamX i
    let Dy := y + ∑ i ∈ Finset.range N, lamY i
    (Dx + Dy) - ∑ i ∈ Finset.range N, (lamX i + lamY i) = x + y := by
  intro Dx Dy
  dsimp [Dx, Dy]
  rw [Finset.sum_add_distrib]
  abel

/-- Local subtraction of two shares needs no communication. -/
theorem zero_communication_n_party_subtraction_homomorphism
    {G : Type*} [AddCommGroup G] (N : ℕ) (x y : G) (lamX lamY : ℕ → G) :
    let Dx := x + ∑ i ∈ Finset.range N, lamX i
    let Dy := y + ∑ i ∈ Finset.range N, lamY i
    (Dx - Dy) - ∑ i ∈ Finset.range N, (lamX i - lamY i) = x - y := by
  intro Dx Dy
  dsimp [Dx, Dy]
  rw [Finset.sum_sub_distrib]
  abel

/-- Adding a public constant touches only the public offset `Dx`; mask shares stay fixed. -/
theorem public_constant_shift_updates_only_public_Dx_with_zero_share_changes
    {G : Type*} [AddCommGroup G] (N : ℕ) (Dx c : G) (lamX : ℕ → G) :
    ((Dx + c) - ∑ i ∈ Finset.range N, lamX i : G) =
      (Dx - ∑ i ∈ Finset.range N, lamX i) + c := by
  abel

/-- Public scalar multiplication distributes onto the secret and onto every mask share. -/
theorem public_scalar_multiplication_over_comm_ring
    {R : Type*} [CommRing R] (N : ℕ) (c x : R) (lamR : ℕ → R) :
    c * (x + ∑ i ∈ Finset.range N, lamR i) - ∑ i ∈ Finset.range N, (c * lamR i) = c * x := by
  rw [← Finset.mul_sum]
  ring

end VerifiedMotionMPC.NPartyMaskOffsetSharing
