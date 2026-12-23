/-
Transformations of functors to complexes that are pointwise quasi-isomorphisms.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Pointwise quasi-isomorphisms

A transformation of functors to complexes that is a quasi-isomorphism at every object is one for
`(HomologicalComplex.quasiIso A (up ℤ)).functorCategory C`.  Statements in this form are compared by
their transformations, not by the values of the functors, which keeps them quick to check.
-/

open CategoryTheory Limits ComplexShape

namespace KernelCalculus.CategoryTheory

variable {C A : Type*} [Category C] [Category A]

/-- Being a quasi-isomorphism at an object. -/
def NatTrans.IsQuasiIsoAt [HasZeroMorphisms A] [CategoryWithHomology A]
    {F G : C ⥤ CochainComplex A ℤ} (τ : F ⟶ G) (X : C) : Prop :=
  QuasiIso (τ.app X)

/-- An isomorphism followed by a pointwise quasi-isomorphism. -/
theorem quasiIso_functorCategory_comp [HasZeroMorphisms A] [CategoryWithHomology A]
    {F G H : C ⥤ CochainComplex A ℤ} {α : F ⟶ G} {β : G ⟶ H} {γ : F ⟶ H} (h : γ = α ≫ β)
    (hα : IsIso α) (hβ : (HomologicalComplex.quasiIso A (up ℤ)).functorCategory _ β) :
    (HomologicalComplex.quasiIso A (up ℤ)).functorCategory _ γ := by
  subst h
  intro X
  have := (HomologicalComplex.mem_quasiIso_iff _).1 (hβ X)
  rw [HomologicalComplex.mem_quasiIso_iff, NatTrans.comp_app]
  infer_instance

/-- A pointwise quasi-isomorphism followed by an isomorphism. -/
theorem quasiIso_functorCategory_comp_iso [HasZeroMorphisms A] [CategoryWithHomology A]
    {F G H : C ⥤ CochainComplex A ℤ} {α : F ⟶ G} {β : G ⟶ H} {γ : F ⟶ H} (h : γ = α ≫ β)
    (hα : (HomologicalComplex.quasiIso A (up ℤ)).functorCategory _ α) (hβ : IsIso β) :
    (HomologicalComplex.quasiIso A (up ℤ)).functorCategory _ γ := by
  subst h
  intro X
  have := (HomologicalComplex.mem_quasiIso_iff _).1 (hα X)
  rw [HomologicalComplex.mem_quasiIso_iff, NatTrans.comp_app]
  infer_instance

/-- A pointwise quasi-isomorphism is an isomorphism of functors to the derived category. -/
theorem isIso_whiskerRight_Q [Abelian A] [HasDerivedCategory A] {F G : C ⥤ CochainComplex A ℤ}
    {α : F ⟶ G} (hα : (HomologicalComplex.quasiIso A (up ℤ)).functorCategory _ α) :
    IsIso (Functor.whiskerRight α DerivedCategory.Q) := by
  have (K : C) : IsIso ((Functor.whiskerRight α DerivedCategory.Q).app K) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      ((HomologicalComplex.mem_quasiIso_iff _).1 (hα K))
  exact NatIso.isIso_of_isIso_app _

/-- A map of systems that is invertible on a family of members is a pointwise quasi-isomorphism of
their Čech complexes. -/
theorem AlternatingCech.quasiIso_totalOnMap {ι : Type*} [LinearOrder ι] [Fintype ι] {A B : Type*}
    [Category A] [Category B] [Preadditive A] [Abelian B] {F F' : A ⥤ Finset ι ⥤ B} [F.Additive]
    [F'.Additive] {U : Finset (Finset ι)} (hU : AlternatingCech.IsUpperFamily U) (τ : F ⟶ F')
    (h : ∀ M, ∀ S ∈ U, IsIso ((τ.app M).app S)) :
    (HomologicalComplex.quasiIso B (up ℤ)).functorCategory _ (AlternatingCech.totalOnMap hU τ) := by
  intro K
  rw [HomologicalComplex.mem_quasiIso_iff]
  refine AlternatingCech.quasiIso_mapTotal _ ((AlternatingCech.systemMap τ).app K) fun S hS => ?_
  have (p : ℤ) : IsIso ((((AlternatingCech.systemMap τ).app K).app S).f p) := h (K.X p) S hS
  have := HomologicalComplex.Hom.isIso_of_components (((AlternatingCech.systemMap τ).app K).app S)
  infer_instance

end KernelCalculus.CategoryTheory
