import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.FurtherTheory.AnimatedColimits.SolutionSet
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations

/-!
# Small colimits of spaces

A cocone on a small diagram of spaces factors through one whose vertex is of bounded size.  With
small limits this gives small colimits (Lurie, *Higher topos theory*, Corollary 4.2.4.8).

## Main results

* `SatakeTheory.IndCompletion.hasColimitsOfShape_spaces`: small colimits of spaces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat DerivedGeometry CoherentNerve.Subdiagram FurtherTheory.AnimatedColimits
  FoundationalLemmas.SigmaInfinity

namespace SatakeTheory.IndCompletion

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- **Spaces have small colimits.** -/
theorem hasColimitsOfShape_spaces {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K infinityCategoryOfSpaces.{u} := fun q => by
  let I : SSet.{u + 1} := opIndex.{u} (SingleObj PUnit.{u + 1})
  let pt : I _⦋0⦌ := opVertex (SingleObj.star _)
  obtain ⟨V, hV, hb⟩ := exists_bounded_transformations (SSet.const pt : K ⟶ I)
    (T := PEmpty.{u + 1}) (Z := PEmpty.{u + 1}) (fun t => t.elim) (fun t => t.elim) hK q
  let M : Set (infinityCategoryOfSpaces.{u} _⦋0⦌) := {t | ∀ a, objAt (SSet.const t : I ⟶ _) a ∈ V}
  have : Small.{u} M := by
    have := small_diagrams (small_opIndex (SingleObj PUnit.{u + 1})) V
    refine small_of_injective (f := fun t : M => (⟨SSet.const t.1, t.2⟩ :
      {p : I ⟶ SimplicialNerve InfinityCat.Kan.{u} // ∀ a, objAt p a ∈ V}))
      fun t t' h => Subtype.ext ?_
    have h' := congrArg (fun p => p.1.app _ pt) h
    simpa only [SSet.const_app_vertex] using h'
  refine exists_isColimitCocone_of_solutionSet hK hasSmallFillers_spaces
    (hasSmallLimits_of_isFinalCone fun L hL q => exists_isFinalCone_spaces hL q) q M
      fun c d h₀ h₁ => ?_
  obtain ⟨p', -, Q, R, hV', -, -, -, -, Q₀, Q₁, -, R₁, R₀', R₁'⟩ := hb (SSet.const d) c h₀
    (h₁.trans (comp_const _ _).symm) (fun t => t.elim) (fun t => t.elim)
  let v : Δ[1] ⟶ infinityCategoryOfSpaces.{u} := lift (SSet.const pt) (𝟙 _) ≫ Q
  refine ⟨p'.app _ pt, fun a => ?_, SSet.Edge.mk (SSet.yonedaEquiv v) ?_ ?_, R, R₁, R₀',
    R₁'.trans ?_⟩
  · have h := SSet.const_app_vertex (p'.app _ pt) a
    exact h ▸ hV' pt
  · exact (δ_yonedaEquiv_eq_app v 1).trans ((app_lift_const_comm Q pt _).symm.trans
      (congrArg (fun p => p.app _ pt) Q₀))
  · exact (δ_yonedaEquiv_eq_app v 0).trans ((app_lift_const_comm Q pt _).symm.trans
      ((congrArg (fun p => p.app _ pt) Q₁).trans (SSet.const_app_vertex _ _)))
  · exact (congrArg (snd K Δ[1] ≫ ·) (Equiv.symm_apply_apply SSet.yonedaEquiv v)).symm

end SatakeTheory.IndCompletion
