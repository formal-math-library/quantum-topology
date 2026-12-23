/-
Filling a hole induces a bijection on homology in the range.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Range
import Canon.Lemmas.StableMappingClass.Closing.Protected.Shift

/-!
# The faces of the capping resolution on homology

Doubling the hole `0` is adding a protected handle, so it is a bijection on homology in the range
of stability.  Filling is a left inverse of doubling for both holes of a pair, so by induction
along the holes all doublings of one level induce one bijection and all fillings its inverse.

## Main results

* `StableMappingClass.Closing.bijective_discMap_skip`: filling a hole.
* `StableMappingClass.Closing.trivialMap_discMap_skip_eq`: all fillings agree.
-/

open CategoryTheory
open StableMappingClass.Boundaries StableMappingClass.Assembly StableMappingClass.GroupStability

noncomputable section

namespace StableMappingClass.Closing

variable {g p i : ℕ}

/-- Doubling the hole `0` is a bijection on homology in the range. -/
theorem bijective_discMap_double_zero (H : IsExactInRange) (hi : 3 * i + 3 ≤ g) :
    Function.Bijective (trivialMap (discMap g (doubleMap p 0)) i) := by
  have hT : Function.Bijective
      (trivialMap (protectedExt (frontShift g p) protected_frontShift) i) := by
    refine bijective_protectedExt _ _ (trivialMap_stabExt_of_val (by omega) (frontShift g p)
      frontShift_val (bijective_stabExt_back_of_exact H (by omega))) ?_ ?_
    · exact Nat.add_comm g p ▸ bijective_protectedIncl_of_exact H p hi
    · exact Nat.add_comm g (p + 1) ▸ bijective_protectedIncl_of_exact H (p + 1) hi
  have hsq : trivialMap (discMap g (doubleMap p 0)) i ≫
      trivialMap (protectedEquiv g (p + 1)).toMonoidHom i =
        trivialMap (protectedEquiv g p).toMonoidHom i ≫
          trivialMap (protectedExt (frontShift g p) protected_frontShift) i := by
    rw [← trivialMap_comp, ← trivialMap_comp, protectedEquiv_double]
  refine (Function.Bijective.of_comp_iff'
    (bijective_trivialMap_mulEquiv (protectedEquiv g (p + 1)) i) _).1 ?_
  rw [← CategoryTheory.hom_comp, hsq, CategoryTheory.hom_comp]
  exact hT.comp (bijective_trivialMap_mulEquiv (protectedEquiv g p) i)

/-- Filling either hole of a doubled pair undoes the doubling. -/
theorem trivialMap_double_skip (j : Fin (p + 1)) (l : Fin (p + 2))
    (hl : l = j.castSucc ∨ l = j.succ) :
    trivialMap (discMap g (doubleMap p j)) i ≫ trivialMap (discMap g (skipMap p l)) i = 𝟙 _ := by
  rw [← trivialMap_comp]
  have h : (discMap g (skipMap p l)).comp (discMap g (doubleMap p j)) = MonoidHom.id _ := by
    rcases hl with rfl | rfl
    · exact (discSystem g).face_deg_self p j
    · exact (discSystem g).face_deg_succ p j
  rw [h]
  exact (groupHomology.map_congr rfl rfl i).trans (groupHomology.map_id i)

/-- The induced map of filling a hole is an isomorphism in the range, the same for all holes. -/
theorem isIso_and_eq_trivialMap_discMap_skip (H : IsExactInRange) (hi : 3 * i + 3 ≤ g)
    (l : Fin (p + 2)) :
    IsIso (trivialMap (discMap g (skipMap p l)) i) ∧
      trivialMap (discMap g (skipMap p l)) i = trivialMap (discMap g (skipMap p 0)) i := by
  have h0 : IsIso (trivialMap (discMap g (skipMap p 0)) i) := by
    have := (ConcreteCategory.isIso_iff_bijective _).2 (bijective_discMap_double_zero H hi (p := p))
    have h := IsIso.eq_inv_of_hom_inv_id
      (trivialMap_double_skip (g := g) (i := i) (0 : Fin (p + 1)) 0 (Or.inl (by simp)))
    rw [h]
    infer_instance
  induction l using Fin.induction with
  | zero => exact ⟨h0, rfl⟩
  | succ j ih =>
    have := ih.1
    have h : trivialMap (discMap g (skipMap p j.succ)) i =
        trivialMap (discMap g (skipMap p j.castSucc)) i := by
      have e₁ := trivialMap_double_skip (g := g) (i := i) j j.castSucc (Or.inl rfl)
      have e₂ := trivialMap_double_skip (g := g) (i := i) j j.succ (Or.inr rfl)
      rw [comp_hom_eq_id] at e₁
      rw [e₁, IsIso.inv_comp_eq, Category.comp_id] at e₂
      exact e₂
    rw [h, ih.2]
    exact ⟨h0, rfl⟩

/-- **Filling a hole is a bijection on homology in the range.** -/
theorem bijective_discMap_skip (H : IsExactInRange) (hi : 3 * i + 3 ≤ g) (l : Fin (p + 2)) :
    Function.Bijective (trivialMap (discMap g (skipMap p l)) i) :=
  (ConcreteCategory.isIso_iff_bijective _).1 (isIso_and_eq_trivialMap_discMap_skip H hi l).1

/-- **All fillings of one level induce the same map in the range.** -/
theorem trivialMap_discMap_skip_eq (H : IsExactInRange) (hi : 3 * i + 3 ≤ g) (l l' : Fin (p + 2)) :
    trivialMap (discMap g (skipMap p l)) i = trivialMap (discMap g (skipMap p l')) i :=
  (isIso_and_eq_trivialMap_discMap_skip H hi l).2.trans
    (isIso_and_eq_trivialMap_discMap_skip H hi l').2.symm

end StableMappingClass.Closing
