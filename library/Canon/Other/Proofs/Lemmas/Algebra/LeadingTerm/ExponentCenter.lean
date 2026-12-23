import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.Exponent
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The rank over the centre from leading exponents

Let an algebra have rank at most `r` over a commutative ring of central scalars. Central elements
independent over the scalars times elements independent over the centre are independent over the
scalars. So once `r` is the product of the numbers of two such families, the rank over the centre
is the number of the second, and no larger family in the centre has incongruent exponents.

## Main results

* `Canon.rank_center_eq_card`
* `Canon.card_mul_card_le_of_center`
-/

noncomputable section

open Finset

namespace Canon

variable {C A : Type*} [CommRing C] [Ring A] [Algebra C A]

/-- Central elements independent over the scalars times elements independent over the centre are
independent over the scalars. -/
theorem linearIndependent_center_mul {σ ι : Type*} [Fintype σ] [Fintype ι] {b : σ → A}
    (hb : ∀ i, b i ∈ Subring.center A) (hbli : LinearIndependent C b) {x : ι → A}
    (hx : LinearIndependent (Subring.center A) x) :
    LinearIndependent C fun p : σ × ι => b p.1 * x p.2 := by
  rw [Fintype.linearIndependent_iff] at hx hbli ⊢
  intro a ha
  have hz : ∀ j, ∑ i, a (i, j) • b i ∈ Subring.center A := fun j => sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (Subring.mem_center_iff.2 fun y => (Algebra.commutes _ y).symm) (hb i)
  have h0 := hx (fun j => ⟨_, hz j⟩) (by
    simp only [Subring.smul_def, smul_eq_mul, sum_mul, smul_mul_assoc]
    rw [Fintype.sum_prod_type, sum_comm] at ha
    exact ha)
  rintro ⟨i, j⟩
  exact hbli (fun i => a (i, j)) (congrArg Subtype.val (h0 j)) i

/-- Such products are no more than the rank over the scalars. -/
theorem card_mul_card_le_of_center [Nontrivial C] {σ ι : Type*} [Fintype σ] [Fintype ι]
    {b : σ → A} (hb : ∀ i, b i ∈ Subring.center A) (hbli : LinearIndependent C b) {x : ι → A}
    (hx : LinearIndependent (Subring.center A) x) {r : ℕ} (hr : Module.rank C A ≤ r) :
    Fintype.card σ * Fintype.card ι ≤ r := by
  have h := (linearIndependent_center_mul hb hbli hx).cardinal_lift_le_rank.trans
    (Cardinal.lift_le.2 hr)
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le,
    Fintype.card_prod] at h
  exact h

/-- **The rank over the centre.** -/
theorem rank_center_eq_card [Nontrivial C] [Nontrivial (Subring.center A)] {σ ι : Type*}
    [Fintype σ] [Nonempty σ] [Fintype ι] {b : σ → A} (hb : ∀ i, b i ∈ Subring.center A)
    (hbli : LinearIndependent C b) {x : ι → A} (hx : LinearIndependent (Subring.center A) x)
    (hr : Module.rank C A ≤ (Fintype.card σ * Fintype.card ι : ℕ)) :
    Module.rank (Subring.center A) A = (Fintype.card ι : Cardinal) := by
  refine le_antisymm (rank_le fun s hs => ?_) ?_
  · have h := card_mul_card_le_of_center hb hbli hs hr
    rw [Fintype.card_coe] at h
    exact Nat.le_of_mul_le_mul_left h Fintype.card_pos
  · simpa using hx.cardinal_lift_le_rank

end Canon
