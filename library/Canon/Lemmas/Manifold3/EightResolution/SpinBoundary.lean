/-
The filling of the link is spin, and the link is its spin boundary.
-/
import Canon.Lemmas.Manifold3.EightResolution.Framing
import Canon.Lemmas.Manifold3.EightResolution.Bordism
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Manifold.SpinBoundary
import Canon.Bordism.Ends

/-!
# The spin boundary of the filling

A framing of the resolution pulls back to a framing of the sublevel `ρ ≤ 1`, which is therefore
spin, and the restriction of a spin structure along the frame map of the outgoing end is a spin
structure of the link.

## Main results

* `Manifold3.EightResolution.Resolution.exists_isBoundaryOf`: the link is the spin boundary of
  the filling.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The coordinates carry the complex orientation to the standard orientation of `ℝ⁴`. -/
theorem map_coordinates_standard :
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
      (finCongr coordinates.toLinearEquiv.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (ℂ × ℂ))) coordinates.toLinearEquiv Plane.standard) =
      Manifold.euclideanVectorOrientation 4 := by
  rw [Plane.standard, ← Basis.orientation_map, ← Basis.orientation_reindex]
  change _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  rw [← Basis.orientation_reindex]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun k => ?_)
  simp

namespace Resolution

variable (T : Resolution)

/-- **The link is the spin boundary of the filling.**  A connected bordism from the empty
manifold to the link with a smooth orientation preserving map to a framed resolution has a spin
structure `τ`, and the link has a spin structure that is the boundary of `τ`. -/
theorem exists_isBoundaryOf (hF : T.stage.IsFramed)
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) T.boundaryLink) [ConnectedSpace W.carrier]
    (j : W.carrier → T.stage.carrier) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt T.stage.orientation j w) :
    ∃ (p₀ : Manifold.OrientedFrameBundle T.linkOrientation)
      (σ : Manifold.SpinStructureB T.linkOrientation p₀)
      (F : C(Manifold.OrientedFrameBundle T.linkOrientation,
        Manifold.OrientedFrameBundle W.orientation))
      (τ : Manifold.SpinStructureB W.orientation (F p₀)), σ.IsBoundaryOf W.outEnd F τ := by
  obtain ⟨A, hA, hAc⟩ := hF
  let A' : W.carrier → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun w =>
    (coordinates : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      ((A (j w)).comp (show EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (𝓡∂ 4) (𝓡∂ 4) j w))
  have hA' : Manifold.IsPositiveFraming W.orientation (Manifold.euclideanVectorOrientation 4) A' := by
    refine ⟨fun w => ((hA (j w)).comp_mfderiv (ho w)).postcomp coordinates.toLinearEquiv
      (fun v => rfl) map_coordinates_standard, ?_⟩
    exact coordinates.continuous.comp
      (hAc.comp ((hj.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_tangentMap le_rfl))
  have : ConnectedSpace T.boundaryLink.carrier := inferInstanceAs (ConnectedSpace T.Link)
  obtain ⟨F, hF'⟩ := BordismB.exists_isBoundaryOf_outEnd W
  obtain ⟨p₀, -⟩ := Manifold.OrientedFrameBundle.exists_proj_eq T.linkOrientation
    (by rw [finrank_euclideanSpace_fin]; norm_num) (Classical.arbitrary T.Link)
  obtain ⟨τ⟩ := Manifold.nonempty_spinStructure_of_framing hA' (F p₀)
  obtain ⟨σ, hσ⟩ := hF' p₀ τ
  exact ⟨p₀, σ, F, τ, hσ⟩

end Resolution

end EightResolution

end Manifold3
