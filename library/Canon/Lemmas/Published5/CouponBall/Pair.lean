/-
A sequence of two modules, as an example for the balls with one coupon.
-/
import Canon.CGP.Sphere
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# The sequence `((V_0, +), (V_0, -))`

The module `V_0` is projective, and the degrees of the sequence add up to `0` with the signs.

## Main definitions

* `Published5.CouponModel.pair r`: the sequence.
* `Published5.CouponModel.pairDegree r`: the degrees.
-/

open CategoryTheory QuantumGroup.UnrolledSl2 CGP

noncomputable section

namespace Published5.CouponModel

variable (r : ℕ)

/-- The sequence `((V_0, +), (V_0, -))`. -/
def pair : List (WeightModuleB r × Bool) :=
  [(typicalModule r 0, true), (typicalModule r 0, false)]

/-- The degrees of the modules of the sequence. -/
def pairDegree (_ : Fin (pair r).length) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (sphereRightMark r).degree

/-- The modules have these degrees. -/
theorem hasDegree_pair (k : Fin (pair r).length) :
    WeightModuleB.hasDegree r (pairDegree r k) (pair r)[k].1 := by
  fin_cases k <;> exact (sphereRightMark r).hasDegree

/-- The degrees add up to `0` with the signs. -/
theorem sum_pairDegree :
    ∑ k : Fin (pair r).length, (if (pair r)[k].2 then pairDegree r k else -pairDegree r k) = 0 :=
  (Fin.sum_univ_two fun k : Fin 2 =>
    if (pair r)[k].2 then pairDegree r k else -pairDegree r k).trans (add_neg_cancel _)

/-- One of the modules is projective. -/
theorem exists_projective_pair [NeZero r] : ∃ k : Fin (pair r).length, Projective (pair r)[k].1 :=
  ⟨(0 : Fin 2), WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)⟩

/-- A point of a union over the sequence, where the signs decide between two sets. -/
theorem mem_or_mem_of_mem_iUnion_pair {α : Type*} {A B : Fin (pair r).length → Set α} {z : α}
    (h : z ∈ ⋃ k : Fin (pair r).length, if (pair r)[k].2 then A k else B k) :
    z ∈ A (0 : Fin 2) ∨ z ∈ B (1 : Fin 2) := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
  have key : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  obtain rfl | rfl := key k
  · exact Or.inl hk
  · exact Or.inr hk

end Published5.CouponModel
