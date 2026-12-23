/-
The entries of bent morphisms and of values at a triangle.
-/
import Canon.Lemmas.SLnSkein.TriangleValue

/-!
# The entries of the bent morphism

The bent morphism is the sum over the states of the bent parts of the entries of the morphism
against those of the pairings.  So the value at a triangle is linear in the morphism and depends
on it only through its entries.

## Main results

* `SLnSkein.VectorCat.mat_bendSides`: the entries.
* `SLnSkein.VectorCat.triangleValue_eq_sum`: the value as a sum over the entries.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u w

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]

namespace RMat

/-- The entries of a morphism bent at its first factor. -/
theorem bendLeft_apply {A A' X : RMat R} (e : A' ⊗ A ⟶ 𝟙_ (RMat R)) (G : 𝟙_ (RMat R) ⟶ A ⊗ X)
    (p : A'.ι) (x : X.ι) :
    bendLeft e G p x = ∑ a, e (p, a) PUnit.unit * G PUnit.unit (a, x) := by
  unfold bendLeft
  rw [rightUnitor_inv, perm_comp_apply, whiskerLeft_comp_apply]
  refine (sum_tensorObj _).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_eq_single x (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [associator_inv_comp_apply, whiskerRight_comp_apply, sum_unitObj, leftUnitor_hom, perm,
      if_pos rfl, mul_one, mul_comm]
  · rw [associator_inv_comp_apply, whiskerRight_comp_apply, sum_unitObj, leftUnitor_hom, perm,
      if_neg hy, mul_zero, mul_zero]

/-- The entries of a morphism bent at its last factor. -/
theorem bendRight_apply {P M C C' : RMat R} (e : C ⊗ C' ⟶ 𝟙_ (RMat R)) (F : P ⟶ M ⊗ C)
    (p : P.ι) (r : C'.ι) (b : M.ι) :
    bendRight e F (p, r) b = ∑ c, F p (b, c) * e (c, r) PUnit.unit := by
  unfold bendRight
  rw [whiskerRight_comp_apply]
  refine (sum_tensorObj _).trans ?_
  rw [Finset.sum_eq_single b (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [associator_comp_apply, whiskerLeft_comp_apply, sum_unitObj, rightUnitor_hom, perm,
      if_pos rfl, mul_one]
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [associator_comp_apply, whiskerLeft_comp_apply, sum_unitObj, rightUnitor_hom, perm,
      if_neg hy, mul_zero, mul_zero]

end RMat

namespace VectorCat

variable {A M C : Word Bool} {T T' : Bool → Fin n → Fin n → B}

/-- The entries of the bent morphism. -/
theorem mat_bendSides (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (p : ((vectorBraiding (R := R) n v).val A.flip).ι)
    (r : ((vectorBraiding (R := R) n v).val C.flip).ι)
    (b : ((vectorBraiding (R := R) n v).val M).ι) :
    mat (bendSides G) (p, r) b = ∑ c, ∑ a,
      mat (pairLeft v A) (p, a) PUnit.unit * mat G PUnit.unit (a, (b, c)) *
        mat (pairRight v C) (c, r) PUnit.unit := by
  refine (RMat.bendRight_apply (mat (pairRight v C))
    (bendLeft (A := (vectorBraiding (R := R) n v).val A)
      (X := (vectorBraiding (R := R) n v).val (.tensor M C)) (mat (pairLeft v A)) (mat G))
    p r b).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [RMat.bendLeft_apply, Finset.sum_mul]

/-- **The value as a sum over the entries.** -/
theorem triangleValue_eq_sum (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (a b c) : triangleValue T T' G a b c = ∑ p, ∑ r, ∑ c', ∑ a',
      mat G PUnit.unit (a', (b, c')) •
        ((mat (pairLeft v A) (p, a') PUnit.unit * mat (pairRight v C) (c', r) PUnit.unit) •
          (wordTransport v T' C.flip r ((flipState v C).symm c) *
            wordTransport v T A.flip p ((flipState v A).symm a))) := by
  unfold triangleValue
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [mat_bendSides, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [smul_smul, mul_comm (mat (pairLeft v A) _ _) (mat G _ _), mul_assoc]

end VectorCat

end SLnSkein
