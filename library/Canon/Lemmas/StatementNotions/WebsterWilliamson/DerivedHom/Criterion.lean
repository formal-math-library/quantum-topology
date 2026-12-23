import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.SecondVariable
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# Right derived functors of functors of two complexes

Let `F` be a functor of two bounded below complexes `K` and `L`, contravariant in `K`, with values
in a derived category. Suppose that functors `X j` of `K` and `L` in the derived category are given,
with natural maps from the cohomology of `F K L` to them, which are isomorphisms if `L` consists of
injective objects. Then `F` has a right derived functor in both variables, and the functors `X j`
are its cohomology.

## Main results

* `WebsterWilliamson.hasRightDerivedFunctor_of_isIso`: the right derived functor exists.
* `WebsterWilliamson.isIso_rightDerived_app`: its values, if `L` consists of injective objects.
* `WebsterWilliamson.exists_homology_rightDerived_iso`: its cohomology.
-/

open CategoryTheory DerivedCategory HomotopicalAlgebra Opposite

noncomputable section

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A]

instance : (CochainComplex.Plus.quasiIso A).ContainsIdentities :=
  inferInstanceAs ((HomologicalComplex.quasiIso A (.up ℤ)).inverseImage
    (CochainComplex.Plus.ι A)).ContainsIdentities

instance [EnoughInjectives A] [HasDerivedCategory A] :
    (Plus.Q (C := A)).IsLocalization (CochainComplex.Plus.quasiIso A) :=
  inferInstanceAs ((HomotopyCategory.Plus.quotient A ⋙ Plus.Qh).IsLocalization _)

variable (A) in
/-- The pairs of quasi-isomorphisms between bounded below complexes, the first in the opposite
direction. -/
abbrev quasiIsoPairs :
    MorphismProperty ((CochainComplex.Plus A)ᵒᵖ × CochainComplex.Plus A) :=
  (CochainComplex.Plus.quasiIso A).op.prod (CochainComplex.Plus.quasiIso A)

variable (A) in
/-- The functor from pairs of bounded below complexes to the derived category. -/
abbrev derivedPairs [HasDerivedCategory A] :
    (CochainComplex.Plus A)ᵒᵖ × CochainComplex.Plus A ⥤ (Plus A)ᵒᵖ × Plus A :=
  Plus.Q.op.prod Plus.Q

variable [EnoughInjectives A]

open CochainComplex.Plus.modelCategoryQuillen

variable (A) in
/-- The pairs of complexes of which the second consists of injective objects. -/
abbrev injectivePairs : LocalizerMorphism ((CochainComplex.Plus.quasiIso A).op.prod
    (weakEquivalences (FibrantObject (CochainComplex.Plus A)))) (quasiIsoPairs A) :=
  secondVariable _ (FibrantObject.localizerMorphism (CochainComplex.Plus A))

instance : (injectivePairs A).IsRightDerivabilityStructure :=
  isRightDerivabilityStructure_secondVariable _
    (FibrantObject.localizerMorphism (CochainComplex.Plus A))

variable [HasDerivedCategory A] {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  {F : (CochainComplex.Plus A)ᵒᵖ × CochainComplex.Plus A ⥤ DerivedCategory B}
  {X : ℤ → (Plus A)ᵒᵖ × Plus A ⥤ B}
  (t : ∀ j, F ⋙ homologyFunctor B j ⟶ derivedPairs A ⋙ X j)
  (ht : ∀ j (K I : CochainComplex.Plus A), (∀ n, Injective (I.obj.X n)) →
    IsIso ((t j).app (op K, I)))

include ht

theorem derives_of_isIso : (injectivePairs A).Derives F := fun P P' f hf ↦
  (DerivedCategory.isIso_iff _ _).2 fun j ↦ by
    have h (P) : IsIso ((t j).app ((injectivePairs A).functor.obj P)) :=
      ht j P.1.unop P.2.obj inferInstance
    have : IsIso ((derivedPairs A).map ((injectivePairs A).functor.map f)) :=
      Localization.inverts (derivedPairs A) (quasiIsoPairs A) _ ((injectivePairs A).map _ hf)
    have : IsIso ((t j).app ((injectivePairs A).functor.obj P) ≫
        (X j).map ((derivedPairs A).map ((injectivePairs A).functor.map f))) := inferInstance
    refine (isIso_comp_right_iff _ ((t j).app ((injectivePairs A).functor.obj P'))).1 ?_
    exact ((t j).naturality ((injectivePairs A).functor.map f)).symm ▸ this

/-- A functor of two complexes has a right derived functor in both variables, if its cohomology on
complexes of injective objects is a functor in the derived category. -/
theorem hasRightDerivedFunctor_of_isIso : F.HasRightDerivedFunctor (quasiIsoPairs A) :=
  have := (derives_of_isIso t ht).hasPointwiseRightDerivedFunctor
  inferInstance

/-- A right derived functor does not change the values on complexes of injective objects. -/
theorem isIso_rightDerived_app {RF : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory B}
    (α : F ⟶ derivedPairs A ⋙ RF) [RF.IsRightDerivedFunctor α (quasiIsoPairs A)]
    (K : CochainComplex.Plus A) {I : CochainComplex.Plus A} (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso (α.app (op K, I)) :=
  (derives_of_isIso t ht).isIso_of_isRightDerivedFunctor α
    (op K, ⟨I, (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff I).2 hI⟩)

/-- The functors `X j` are the cohomology of the right derived functor. -/
theorem exists_homology_rightDerived_iso (RF : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory B)
    (α : F ⟶ derivedPairs A ⋙ RF) [RF.IsRightDerivedFunctor α (quasiIsoPairs A)] (j : ℤ) :
    ∃ e : RF ⋙ homologyFunctor B j ≅ X j, ∀ P,
      (homologyFunctor B j).map (α.app P) ≫ e.hom.app ((derivedPairs A).obj P) = (t j).app P := by
  have h := derives_of_isIso t ht
  have h₁ : (injectivePairs A).Derives (F ⋙ homologyFunctor B j) := fun _ _ f hf ↦
    have := h f hf
    inferInstanceAs (IsIso ((homologyFunctor B j).map (((injectivePairs A).functor ⋙ F).map f)))
  let β : F ⋙ homologyFunctor B j ⟶ derivedPairs A ⋙ RF ⋙ homologyFunctor B j :=
    Functor.whiskerRight α (homologyFunctor B j)
  have : (RF ⋙ homologyFunctor B j).IsRightDerivedFunctor β (quasiIsoPairs A) :=
    h₁.isRightDerivedFunctor_of_isIso β fun P ↦
      have := h.isIso_of_isRightDerivedFunctor α P
      inferInstanceAs (IsIso ((homologyFunctor B j).map (α.app ((injectivePairs A).functor.obj P))))
  have : (X j).IsRightDerivedFunctor (t j) (quasiIsoPairs A) :=
    h₁.isRightDerivedFunctor_of_isIso (t j) fun P ↦ ht j P.1.unop P.2.obj inferInstance
  exact ⟨Functor.rightDerivedUnique _ _ β (t j) (quasiIsoPairs A), fun P ↦
    (Functor.rightDerivedNatTrans_app _ _ β (t j) (quasiIsoPairs A) (𝟙 _) P).trans
      (Category.id_comp _)⟩

end WebsterWilliamson
