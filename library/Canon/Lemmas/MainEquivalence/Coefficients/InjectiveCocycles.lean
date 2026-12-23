import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Maps into injective complexes

Maps from an object to a translate of a K-injective complex are classes of cocycles with values in
this degree.

## Main results

* `DerivedCategory.eq_zero_of_isKInjective`: they are zero if the cocycles are coboundaries.
* `CochainComplex.exists_class`: cocycles of complexes of modules and their classes.
-/

noncomputable section

universe w v u

open CategoryTheory Limits CochainComplex.HomComplex

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Maps from an object to a translate of a K-injective complex are zero if the cocycles with
values in this degree are coboundaries. -/
theorem eq_zero_of_isKInjective {N : C} {I : CochainComplex C ℤ} [I.IsKInjective] {i : ℤ}
    (h : ∀ f : N ⟶ I.X i, f ≫ I.d i (i + 1) = 0 → ∃ g : N ⟶ I.X (i - 1), g ≫ I.d (i - 1) i = f)
    (φ : (singleFunctor C 0).obj N ⟶ (Q.obj I)⟦i⟧) : φ = 0 := by
  let K := (CochainComplex.singleFunctor C 0).obj N
  let a : Q.obj K ≅ (singleFunctor C 0).obj N := ((singleFunctorIsoCompQ C 0).app N).symm
  let b : (Q.obj I)⟦i⟧ ≅ Q.obj (I⟦i⟧) := ((Q.commShiftIso i).app I).symm
  obtain ⟨ψ, hψ⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C (.up ℤ)).obj K) (I⟦i⟧)).2
    ((quotientCompQhIso C).hom.app K ≫ a.hom ≫ φ ≫ b.hom ≫ (quotientCompQhIso C).inv.app _)
  suffices ψ = 0 by
    rw [this, Functor.map_zero] at hψ
    simpa using hψ.symm
  obtain ⟨z, rfl⟩ := (CohomologyClass.toHom_bijective K I i).2 ψ
  obtain ⟨z, rfl⟩ := z.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z i (zero_add i) (i + 1) rfl
  exact (CohomologyClass.toHom_mk_eq_zero_iff _).2
    ((Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (i - 1) (by omega)).2 (h f hf))

end DerivedCategory

/-- A cocycle of a complex of modules has a class, and multiples of the class are zero if those of
the cocycle are coboundaries. -/
theorem CochainComplex.exists_class {R : Type u} [Ring R] (I : CochainComplex (ModuleCat.{v} R) ℤ)
    {i : ℤ} {v : I.X i} (hv : (I.d i (i + 1)).hom v = 0) :
    ∃ h : I.homology i, ∀ r : R, r • h = 0 ↔ ∃ u, (I.d (i - 1) i).hom u = r • v := by
  let S := I.sc' (i - 1) i (i + 1)
  let e := (I.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv
  let x : S.moduleCatLeftHomologyData.H := Submodule.Quotient.mk ⟨v, hv⟩
  refine ⟨e.symm x, fun r => ?_⟩
  refine (Iff.of_eq (congrArg (· = 0) (e.symm.map_smul r x).symm)).trans
    ((e.symm.map_eq_zero_iff).trans ((Submodule.Quotient.mk_eq_zero _).trans ?_))
  exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩

end
