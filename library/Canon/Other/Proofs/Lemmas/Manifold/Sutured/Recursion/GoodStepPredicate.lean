import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetSutures
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetSwap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetTaut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.StepPredicate
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ConnectedEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.Taut
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Good sheets serve the recursion

At the stages of a taut piece in the three-sphere with connected edge good sheets have the
properties that the recursion asks.

## Main results

* `Canon.Sutured.isStepPredicate_isGoodSheet`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- Good sheets, with the excepted pieces, are a step predicate at a taut piece in the sphere with
connected edge. -/
theorem isStepPredicate_isGoodSheet {P₀ : Piece SphereThree} (h₀ : P₀.IsTaut)
    (hE₀ : IsConnected P₀.edge) :
    IsStepPredicate IsExcepted IsGoodSheet P₀ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  refine ⟨fun P _ ht hE hf hc hs => exists_isGoodSheet
      (isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)) ht hE hf hc
      fun h => hs (.inl h),
    fun P φ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun P φ _ _ hns h => ?_,
    fun P φ hP h P' hc => h.isTaut_child (ManifoldOrientation.sphere 3) (hP.isTaut h₀)
      (hP.isConnected_edge hE₀) hc,
    fun P φ hP h P' hc => h.sutures_nonempty_child (ManifoldOrientation.sphere 3) (hP.isTaut h₀)
      (hP.isConnected_edge hE₀) hc,
    fun P φ _ _ _ h hb => ⟨h.isSheet, h.meetsEdge, h.1, hb, .inr h⟩,
    fun P φ φ' hP h hφ' hm hedge hclass hfree hle => ?_⟩
  · exact fun hpar => hns (.inr ⟨φ, h, hpar⟩)
  · exact h.swap (isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3))
      (hP.isConnected_edge hE₀).isPreconnected hφ' hm hedge hclass hfree hle

end Canon.Sutured

end
