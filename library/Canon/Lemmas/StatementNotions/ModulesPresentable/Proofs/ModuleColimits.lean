import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ModuleColimitCones
import Canon.Lemmas.InfinityCat.LeftModuleColimit

/-!
# Colimits of modules when tensoring with each object preserves colimits

Let `r : M ⟶ A` be left tensored over `p`, with a cocomplete underlying infinity-category, and
suppose that for each object `c` of the monoidal infinity-category the functor `c ⊗ •` preserves
small colimits; nothing is asked in the other variable, nor of `A`.  The left modules over an
algebra then have small colimits and forgetting the action preserves them (Lurie, *Higher
algebra*, Corollary 4.2.3.5).

## Main results

* `InfinityCat.ModulesPresentable.leftModulesOver_colimits`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat.ModulesPresentable

variable {A M L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

open relativeCones in
/-- Small colimits of left modules exist and are computed in the underlying infinity-category, as
soon as that has them and tensoring with each object preserves them. -/
theorem leftModulesOver_colimits (hr : IsLeftTensored p r)
    (hU : IsCocomplete.{w} (tensoredUnderlying p r : SSet.{u}))
    (hact : ∀ (T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
        tensoredUnderlying p r), IsActionFunctor p r T →
      ∀ c : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌, PreservesSmallColimits.{w}
        (lift (SSet.const c) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T))
    (hL : ∀ n, Small.{w} (L.obj n)) (a : (algebraObjects p) _⦋0⦌) :
    HasColimitsOfShape L (leftModulesOver p r a) ∧
      PreservesColimitsOfShape L (leftModulesForget p r a) := by
  have := hr.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  refine hr.leftModulesOver_colimits (fun z z' e he hz => ?_) (fun w => ?_) a
  · intro m' F' hF' h' x' hh' hx'
    obtain ⟨m, F, h, x, hF, hh, hx, T, hT, c, hTc⟩ :=
      hr.exists_action_of_isTransportEdge z z' e he hF' hh' hx'
    simpa using hTc _ (𝟙 _) (by
      simpa using (preservesSmallColimits_iff _).1 (hact T hT c) L hL _ _
        (hz m F hF h x hh hx))
  · exact hr.exists_isUnderlyingColimit_of_exists w fun m F _ d' _ =>
      hasColimitsOfShape_of_isCocomplete hU hL (d' ≫ F)

end InfinityCat.ModulesPresentable
