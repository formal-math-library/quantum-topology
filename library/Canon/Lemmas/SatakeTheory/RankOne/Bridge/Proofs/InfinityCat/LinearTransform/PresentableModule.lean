import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ActionTensor
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.FunctorModule.Comparison

/-!
# A presentably monoidal infinity-category as presentably left tensored along a monoidal functor

Let `f : A ⟶ B` be a monoidal functor whose underlying functor preserves small colimits, and let
the underlying infinity-category of `B` be presentable with tensor product preserving small
colimits in each variable.  Then `B` is presentably left tensored over `A`.

See more: Lurie, *Higher algebra*, Sections 4.2.3 and 4.8.4.

## Main results

* `InfinityCat.IsMonoidalFunctor.isPresentablyLeftTensored_module`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap coreMap_comp coreMap_id kanComplex_core rlp_coreMap

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

open leftModuleOfFunctor in
/-- **`B` is presentably left tensored over `A`** along a monoidal functor with colimit-preserving
underlying functor, when it is presentable with a tensor product that preserves colimits in each
variable. -/
theorem IsMonoidalFunctor.isPresentablyLeftTensored_module (hp : IsDeltaMonoidal 1 p)
    (hf : IsMonoidalFunctor p q f)
    [Quasicategory (deltaUnderlying 1 q : SSet.{u})]
    (hU : InfinityCat.IsPresentable.{w} (deltaUnderlying 1 q : SSet.{u}))
    (hf₁ : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1)))
    {T₂ : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hT₂ : IsMonoidalProduct q T₂)
    (hc : PreservesColimitsInEachVariable.{w} T₂) :
    IsPresentablyLeftTensored.{w} p (toAlgebra q f) := by
  have hlt := hf.isLeftTensored_module hp hT₂.1
  have := hp.isCoCartesianFibration.1
  have := hlt.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have := hT₂.1.isCoCartesianFibration.1
  have := fun t => quasicategory_fibre q t
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) := quasicategory_fibre _ _
  have hS₀ : IsEquivalence (fibreSource hf.1 0 :
      (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hT₂.1 hf)
  refine ⟨hlt, ⟨inferInstance, hS₀.isPresentable_iff.2 hU⟩, fun T hT => ?_⟩
  exact PreservesColimitsInEachVariable.of_preserves (fun K hK => hU.hasColimitsOfShape hK) hc
    hf₁ hS₀.preservesSmallColimits
    (fun _ h => preservesSmallColimits_of_comp_isEquivalence hS₀ h)
    (areNaturallyEquivalent_of_areEquivalentMaps (hT.areEquivalentMaps_module hp hf hT₂))

end SatakeTheory.RankOne.InfinityCat
