import Canon.Surface.MappingClassGroup
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The exchange of two points as a diffeomorphism of a closed manifold of dimension zero

Two points with the sign `+`, and their exchange.

## Main results

* `Surface.TwoPointModel.swap_mem_diffeoGroup`: the exchange preserves the signs.
* `Surface.TwoPointModel.eq_swap_of_mk_eq`: it is alone in its mapping class.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface.TwoPointModel

/-- Two points as a manifold of dimension zero. -/
abbrev chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Bool :=
  ChartedSpace.ofDiscreteTopology

attribute [local instance] chartedSpace

/-- Two points are a smooth manifold of dimension zero. -/
theorem isManifold : IsManifold (𝓡 0) ∞ Bool :=
  IsManifold.of_discreteTopology _

attribute [local instance] isManifold

/-- The orientation in which both points have the sign `+`. -/
def orientation : Manifold.Orientation (𝓡 0) Bool where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation
  locally_const _ := Filter.Eventually.of_forall fun _ =>
    ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)),
      fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) _) _⟩

/-- The exchange of the two points. -/
def swap : Bool ≃ₜ Bool := Homeomorph.mk (Equiv.swap false true)

/-- The exchange preserves the signs. -/
theorem swap_mem_diffeoGroup : swap ∈ diffeoGroup orientation (∅ : Set Bool) := by
  have hss : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  refine ⟨⟨⟨contMDiff_of_discreteTopology, contMDiff_of_discreteTopology, fun n =>
    ⟨LinearEquiv.refl ℝ _, fun v => hss.elim _ _, ?_⟩⟩, fun n hn => ?_⟩, Set.image_empty _⟩
  · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) _) _
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hn
    exact hn.elim

/-- Every representative of the class of the exchange is the exchange. -/
theorem eq_swap_of_mk_eq {f : diffeoGroup orientation (∅ : Set Bool)}
    (h : (QuotientGroup.mk f : Mod orientation (∅ : Set Bool)) =
      QuotientGroup.mk ⟨swap, swap_mem_diffeoGroup⟩) (b : Bool) :
    (f : Bool ≃ₜ Bool) b = !b := by
  obtain ⟨F, -, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  have hc : Continuous fun t : ℝ => F t b :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have e := PreconnectedSpace.constant (α := ℝ) inferInstance hc (x := 0) (y := 1)
  rw [h0, h1] at e
  rw [e]
  cases b <;> rfl

end Surface.TwoPointModel

end
