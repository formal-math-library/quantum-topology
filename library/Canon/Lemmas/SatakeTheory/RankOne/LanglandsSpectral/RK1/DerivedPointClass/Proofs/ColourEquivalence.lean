import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours

/-!
# Pullback along equivalences on monoidal homotopy categories

Pullback of sheaves along a map of prestacks that is an equivalence on points is an equivalence of
monoidal homotopy categories.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_pullbackColourMap`
-/

universe u

open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Pullback along an equivalence is an equivalence.** -/
theorem isEquivalence_pullbackColourMap {X Y : Prestack k} (f : X ⟶ Y)
    (hf : InfinityCat.IsEquivalence (Hom.points f)) :
    (pullbackColourMap hm f).IsEquivalence := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm' := hm.1
  have := hm'.1
  have : Quasicategory (moduleFamily k) := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have := (isStableCategory_qcoh X).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  have hF : ((hoFunctor.map (underlyingPullback f)).toFunctor).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_of_isEquivalence f hf)
  let F : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hm X)) :=
    (hoFunctor.map (underlyingPullback f)).toFunctor
  let L₀ := underlyingToColours (qcohMonoidal hm Y)
  let L₁ := underlyingToColours (qcohMonoidal hm X)
  have : L₀.IsEquivalence := isEquivalence_underlyingToColours _
  have hL₁ : L₁.IsEquivalence := isEquivalence_underlyingToColours _
  let i : L₀ ⋙ pullbackColourMap hm f ≅ F ⋙ L₁ :=
    underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm f)
  have : (L₀ ⋙ pullbackColourMap hm f).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ i.symm
      (@Functor.isEquivalence_trans _ _ _ _ _ _ F L₁ hF hL₁)
  exact Functor.isEquivalence_of_comp_left L₀ (pullbackColourMap hm f)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
