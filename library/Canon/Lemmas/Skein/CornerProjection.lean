/-
The projection of a stated corner arc.
-/
import Canon.Lemmas.Skein.TwoPunctures

/-!
# The projection of the standard corner arc

The standard corner arc of the thickened half-plane is a vertical ribbon over the arc of
parabola `4 x₀ = 1 - x₁²`.  A stated corner arc of a surface is its image under `ψ × f`, for a
chart `ψ` at a boundary puncture and a change of heights `f`.  Its projection to the surface is
the image of the arc of parabola under `ψ`: a connected set, which contains the images of the
boundary points `(0, -1)` and `(0, 1)`, the points under the two ends of the corner arc.

## Main statements

* `Skein.CornerProjection.isPreconnected_cornerCurve`: the arc of parabola is connected.
* `Skein.CornerProjection.fst_image_map_cornerArc`: the projection of the image of the standard
  corner arc under `ψ × f` is the image of the arc of parabola under `ψ`.
* `Skein.CornerProjection.isPreconnected_image_cornerCurve`: this image is connected when `ψ` is
  continuous away from the origin.
* `Skein.CornerProjection.map_mem_image_cornerStart`,
  `Skein.CornerProjection.map_mem_image_cornerEnd`: the points of the two ends.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.CornerProjection

open Skein.PuncturedHalfPlane Skein.PuncturedBoundary

/-- The arc of parabola `4 x₀ = 1 - x₁²` of the half-plane is connected. -/
theorem isPreconnected_cornerCurve : IsPreconnected cornerCurve := by
  rw [TwoPunctures.cornerCurve_eq_image_arch]
  exact isPreconnected_Icc.image _ (contMDiffOn_arch (by fun_prop)).continuousOn

/-- The boundary point `(0, b)` with `b² = 1` lies on the arc of parabola `4 x₀ = 1 - x₁²`. -/
theorem bd_mem_cornerCurve {b : ℝ} (hb : b ^ 2 = 1) : bd b ∈ cornerCurve := by
  change 4 * (bd b).val 0 = 1 - (bd b).val 1 ^ 2
  simp only [bd, pt_val_zero, pt_val_one, hb]
  norm_num

variable {S : Type*}

/-- The projection of the image of the standard corner arc under a map `ψ × f` is the image of
the arc of parabola `4 x₀ = 1 - x₁²` under `ψ`. -/
theorem fst_image_map_cornerArc (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    Prod.fst '' (Prod.map ψ f '' cornerArc) = ψ '' cornerCurve := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.1, hp.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨(x, (1 + x.1 1) / 2), ⟨hx, by norm_num⟩, rfl⟩, rfl⟩

/-- The image of the arc of parabola `4 x₀ = 1 - x₁²` under a map that is continuous away from
the origin is connected. -/
theorem isPreconnected_image_cornerCurve [TopologicalSpace S] {ψ : EuclideanHalfSpace 2 → S}
    (hψ : ContinuousOn ψ {0}ᶜ) : IsPreconnected (ψ '' cornerCurve) :=
  isPreconnected_cornerCurve.image _ (hψ.mono fun _ hx => ne_zero_of_mem_cornerCurve hx)

/-- The point over `ψ (0, -1)` at the height `f 0` lies in the image under `ψ × f` of the lower
end of the standard corner arc. -/
theorem map_mem_image_cornerStart (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    (ψ (bd (-1)), f 0) ∈ Prod.map ψ f '' cornerStart := by
  refine ⟨(bd (-1), 0), ⟨?_, ?_, by norm_num⟩, rfl⟩
  · simp only [bd, pt_val_zero]
  · simp only [bd, pt_val_one]

/-- The point over `ψ (0, 1)` at the height `f 1` lies in the image under `ψ × f` of the higher
end of the standard corner arc. -/
theorem map_mem_image_cornerEnd (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    (ψ (bd 1), f 1) ∈ Prod.map ψ f '' cornerEnd := by
  refine ⟨(bd 1, 1), ⟨?_, ?_, by norm_num⟩, rfl⟩
  · simp only [bd, pt_val_zero]
  · simp only [bd, pt_val_one]

end Skein.CornerProjection
