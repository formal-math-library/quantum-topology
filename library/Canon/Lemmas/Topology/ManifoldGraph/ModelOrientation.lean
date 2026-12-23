import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Constant orientations of a vector space

A finite-dimensional real normed space, as a manifold modelled on itself, is oriented by the
choice of one orientation of the vector space at every point.  The identity respects two such
orientations only if they are equal.
-/

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace ManifoldOrientation

/-- The orientation of the space `E`, as a manifold modelled on itself, that is `o` at every
point. -/
def const (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) : ManifoldOrientation 𝓘(ℝ, E) E where
  toFun _ := o
  eventually_det_pos x := Filter.Eventually.of_forall fun y b b' hb hb' => by
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y = ContinuousLinearMap.id ℝ E := by
      rw [extChartAt_model_space_eq_id]
      exact mfderiv_id
    rw [hd]
    exact (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)

end ManifoldOrientation

namespace ManifoldGraph.Embedding

variable {Γ₁ Γ₂ : ManifoldGraph 𝓘(ℝ, E) E}

/-- An embedding of graphs whose map is the identity of `E` does not carry a constant orientation
of `E` to the opposite one. -/
theorem not_isOrientationPreserving_const_neg (e : Γ₁.Embedding Γ₂)
    (he : e.toFun = id) (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    ¬ e.IsOrientationPreserving (ManifoldOrientation.const o) (ManifoldOrientation.const (-o)) := by
  intro h
  obtain ⟨A, hA, hmap⟩ := h 0
  have hA1 : A = LinearEquiv.refl ℝ E := LinearEquiv.ext fun v ↦ by
    rw [hA, he, mfderiv_id]
    rfl
  rw [hA1, Orientation.map_refl] at hmap
  exact Module.Ray.ne_neg_self o hmap

end ManifoldGraph.Embedding
