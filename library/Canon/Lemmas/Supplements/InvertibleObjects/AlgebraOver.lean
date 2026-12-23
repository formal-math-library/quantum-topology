import Canon.Lemmas.AdditionalLemmas.AlgebraFrom
import Canon.Lemmas.InfinityCat.ModuleCategory.AssociatedEnds
import Canon.Lemmas.InfinityCat.ModuleCategory.TrivialCentre
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness
import Canon.Lemmas.Supplements.AlgebrasUnder.Presentable
import Canon.Lemmas.Supplements.InvertibleObjects.InvertibleFunctors

/-!
# Algebras over a presentable symmetric monoidal infinity-category

Let `B` be a commutative algebra among presentable infinity-categories.  A commutative algebra among
those that are linear over `B` is a presentable symmetric monoidal infinity-category `C` with a
symmetric monoidal functor from `B` that preserves small colimits.  The linear functors from `B` to
this algebra are the objects of `C`, and the invertible ones are the invertible objects.

## Main results

* `Supplements.InvertibleObjects.isPresentablySymmetricMonoidal_of_isAlgebraOver`
* `Supplements.InvertibleObjects.exists_isEquivalence_of_isAlgebraOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open AdditionalLemmas FurtherTheory SymmetricMonoidalInfinityCategory

namespace Supplements.InvertibleObjects

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌}

/-- **An algebra over `B`** is a presentable symmetric monoidal infinity-category with a symmetric
monoidal functor from one, which preserves small colimits. -/
theorem isPresentablySymmetricMonoidal_of_isAlgebraOver {C D : SSet.{u}} {qC : C ⟶ NFin.{u}}
    {f : D ⟶ C} {c : catElements (PrLTensor.algebraDiagram B) ⟶ D}
    (hD : IsEquivalenceOver (catElements.proj _) (f ≫ qC) c) (h : IsAlgebraOver B H qC (c ≫ f)) :
    ∃ (hD : IsSymmetricMonoidal (f ≫ qC)) (hC : IsSymmetricMonoidal qC),
      IsPresentablySymmetricMonoidal.{w} ⟨D, f ≫ qC, hD⟩ ∧
        IsPresentablySymmetricMonoidal.{w} ⟨C, qC, hC⟩ ∧ IsSymMonFunctor (f ≫ qC) qC f ∧
          SSet.PreservesSmallColimits.{w} (fibreMap (q := qC) f rfl (NFin.pt 1)) := by
  have h : IsAlgebraFrom B H qC f := ⟨c, hD, h⟩
  obtain ⟨⟨c₀, hc₀⟩, c₁, hc₁⟩ := h.exists_isClassifyingEquivalence
  obtain ⟨G, hG, -, -, h⟩ := isAlgebraFrom_iff.1 h
  have hF := isOperadMap_forgetLinear B
  have hH := isOperadMap_algebraSection _ H
  have hO := isOperadMap_algebraSection _ B
  have hO' : IsOperadMap (𝟙 _) PrLTensor.proj (algebraSection _ H ≫ forgetLinear B) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF.1).trans hH.1),
      fun e he => hF.2 _ (hH.2 e he)⟩
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  exact ⟨PrLTensor.isSymmetricMonoidal_of_isClassifyingEquivalence hO hc₀,
    PrLTensor.isSymmetricMonoidal_of_isClassifyingEquivalence hO' hc₁,
    AlgebrasUnder.isPresentablySymmetricMonoidal hO ⟨D, _, _⟩ hc₀,
    AlgebrasUnder.isPresentablySymmetricMonoidal hO' ⟨C, _, _⟩ hc₁,
    ⟨rfl, fun _ => h.isCoCartesianEdge_app (isCoCartesianFibration_catElementsProj _)⟩,
    AlgebrasUnder.preservesSmallColimits_fibreMap (G := G ≫ forgetLinear B)
      ((Category.assoc _ _ _).trans ((congrArg (G ≫ ·) hF.1).trans hG)) h⟩

/-- **The functor of invertible objects.**  Let `C` be an algebra over `B`, with the functor `f`
from `D`, which is `B`.  The linear functors from `B` to `C` that preserve small colimits are the
objects of `C`: here `v` sends such a functor `F` to its value at the unit, and `φ F`, which is `F`
on objects, sends `a` to `f a ⊗ v F`.  The functor `F` has an inverse `G`, for which `F a ⊗ G b` is
`f (a ⊗ b)`, exactly when the object `v F` has an inverse for the tensor product. -/
theorem exists_isEquivalence_of_isAlgebraOver {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : D.total ⟶ C.total} {c : catElements (PrLTensor.algebraDiagram B) ⟶ D.total}
    (hD : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) D.proj c)
    (h : IsAlgebraOver B H C.proj (c ≫ f)) (hf : f ≫ C.proj = D.proj)
    {μ₀ : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶ underlying D.proj}
    {μ : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hμ₀ : D.IsTensorProduct μ₀) (hμ : C.IsTensorProduct μ) :
    ∃ (v : linearFunctorsFrom.{w} hf ⟶ underlying C.proj)
      (φ : (linearFunctorsFrom.{w} hf) _⦋0⦌ →
        ((underlying D.proj : SSet.{u}) ⟶ underlying C.proj)),
      InfinityCat.IsEquivalence v ∧
        (∀ F (hF : IsLinearFunctor _ _ _ ((homVertexEquiv _ _).symm F.1)), AreNaturallyEquivalent
          (hF.underlying ≫ ModuleAlong.fibreSource (Limits.pullback.lift_snd _ _ _) 0 ≫
            associativeUnderlying C.proj)
          (UnitValue.source₀ _ ≫ associativeUnderlying D.proj ≫ φ F)) ∧
        (∀ F, AreNaturallyEquivalent (φ F)
          (lift (fibreMap f hf (NFin.pt 1)) (SSet.const (v.app _ F)) ≫ μ)) ∧
        ∀ F, (∃ G, AreNaturallyEquivalent ((φ F ⊗ₘ φ G) ≫ μ) (μ₀ ≫ fibreMap f hf (NFin.pt 1))) ↔
          ∃ y, C.IsUnitObject (μ.app _ (v.app _ F, y)) := by
  obtain ⟨_, _, -, hC, hs, hfc⟩ :=
    isPresentablySymmetricMonoidal_of_isAlgebraOver (hf.symm ▸ hD.2) h
  have key {q : D.total ⟶ NFin.{u}} (hq : f ≫ C.proj = q) :
      SSet.PreservesSmallColimits.{w} (fibreMap f hq (NFin.pt 1)) := by
    subst hq
    exact hfc
  exact exists_isEquivalence_linearFunctorsFrom (hf ▸ hs) (key hf) (hC.2 _ hμ) hμ₀ hμ

end Supplements.InvertibleObjects
