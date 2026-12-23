import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Surface.MappingClassGroup

/-!
# The translation of the integers as a diffeomorphism of a manifold of dimension zero

The integers, every point with the sign `+`, and their translation by one.

## Main results

* `Surface.integerShift_mem_diffeoGroup`: the translation preserves the signs.
* `Surface.eq_add_one_of_mk_eq_integerShift`: it is alone in its mapping class.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

open Manifold3

attribute [local instance] IntegerModel.chartedSpace IntegerModel.isManifold

/-- The translation of the integers by one preserves the orientation by signs `+`. -/
theorem integerShift_mem_diffeoGroup :
    IntegerModel.shift.toHomeomorph ∈ diffeoGroup IntegerModel.orientation (∅ : Set ℤ) := by
  have hss : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  refine ⟨⟨⟨IntegerModel.shift.contMDiff, IntegerModel.shift.symm.contMDiff, fun n =>
    ⟨LinearEquiv.refl ℝ _, fun v => hss.elim _ _, ?_⟩⟩, fun n hn => ?_⟩, Set.image_empty _⟩
  · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) _) _
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hn
    exact hn.elim

/-- Every representative of the class of the translation is the translation. -/
theorem eq_add_one_of_mk_eq_integerShift {f : diffeoGroup IntegerModel.orientation (∅ : Set ℤ)}
    (h : (QuotientGroup.mk f : Mod IntegerModel.orientation (∅ : Set ℤ)) =
      QuotientGroup.mk ⟨IntegerModel.shift.toHomeomorph, integerShift_mem_diffeoGroup⟩) (n : ℤ) :
    (f : ℤ ≃ₜ ℤ) n = n + 1 := by
  obtain ⟨F, -, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  have hc : Continuous fun t : ℝ => F t n :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have e := PreconnectedSpace.constant (α := ℝ) inferInstance hc (x := 0) (y := 1)
  rw [h0, h1] at e
  exact e

end Surface

end
