/-
Flat four-space in the charts of two half lines of times that meet.
-/
import Canon.Lemmas.Supplements.Cobordisms.CoordinateBifold
import Canon.Lemmas.Supplements.Cobordisms.ProductConnection

/-!
# Flat four-space in two charts that meet

The half spaces of the times before `-1` and of those after `-3` cover flat four-space and meet.
With the times of the second counted from `4` further back, it is the half line after `1` times
space, so four-space has one chart over each of the half lines of a pair of cylindrical ends.

## Main definitions

* `FarTopology.Excision.MeetingCharts.atlas`, `FarTopology.Excision.MeetingCharts.metric`: this
  bifold and its flat metric.
* `FarTopology.Excision.steadyPath`: a path of pairs that does not depend on the time.
-/

noncomputable section

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel

namespace FarTopology.Excision

/-- The path that is the generator in the section part at all times. -/
def steadyPath : ℝ → FramePair (smoothAtlas 3) := fun _ => (fun _ _ => generator, fun _ _ _ => 0)

namespace MeetingCharts

/-- The half spaces before the time `-1` and after the time `1`. -/
def half : Bool → Set (Coord 4)
  | false => {z | z 0 < -1}
  | true => {z | 1 < z 0}

/-- The second is moved back by the time `4`. -/
def shift : Bool → Coord 4
  | false => 0
  | true => EuclideanSpace.single 0 (-4)

theorem jacobian_add_shift (b : Bool) (z : Coord 4) : jacobian (fun y => y + shift b) z = 1 := by
  ext μ ν
  simp [jacobian, Matrix.one_apply]

/-- The two half spaces cover four-space. -/
theorem isCoordinateSystem :
    Supplements.IsCoordinateSystem (Diffeomorph.refl 𝓘(ℝ, Coord 4) (Coord 4) ∞) univ half
      fun b z => z + shift b where
  isOpen
    | false => isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
    | true => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  contDiffOn _ := (contDiff_id.add contDiff_const).contDiffOn
  mapsTo _ _ _ := mem_univ _
  injOn _ := (add_left_injective _).injOn
  det_pos b z _ := by simp [jacobian_add_shift]
  exists_eq p := by
    rcases lt_or_ge (p 0) (-1) with h | h
    · exact ⟨false, p, h, add_zero p⟩
    · refine ⟨true, p - shift true, ?_, sub_add_cancel _ _⟩
      show 1 < p 0 - (-4 : ℝ)
      linarith

/-- Four-space in these two charts. -/
def atlas : BifoldAtlas 4 (𝓡 4) (Coord 4) ∅ :=
  isCoordinateSystem.atlas (Supplements.isTranslationCover_diffeomorph _)

theorem isOriented_atlas : atlas.IsOriented :=
  isCoordinateSystem.isOriented (Supplements.isTranslationCover_diffeomorph _)

/-- Changes of charts are translations. -/
theorem jacobian_lift {i j : atlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : atlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) : jacobian ψ r = 1 := by
  have h' := (isCoordinateSystem.jacobian_lift
    (Supplements.isTranslationCover_diffeomorph _) h hr).2.trans (jacobian_add_shift i r)
  rwa [show jacobian _ (ψ r) = 1 from jacobian_add_shift j _, one_mul] at h'

/-- The flat metric. -/
def metric : BifoldMetric atlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ h r hr := by simp [jacobian_lift h hr]

/-- The trivial bundle. -/
abbrev bundle : BifoldBundle atlas := Supplements.trivialBifoldBundle atlas

open Classical in
/-- The section that is the generator everywhere. -/
def steadySection : FrameZeroForm atlas := fun i z => if z ∈ atlas.domain i then generator else 0

theorem isZeroForm_steadySection : bundle.IsZeroForm steadySection := by
  refine ⟨fun i => contDiffOn_const.congr fun z hz => if_pos hz, fun i z hz => if_neg hz,
    fun i z => ?_, fun i j U ψ h r hr _ => ?_⟩
  · unfold steadySection
    split
    · exact star_generator
    · rw [star_zero_end, neg_zero]
  · rw [show steadySection j (ψ r) = generator from if_pos (h.2.2.1 hr),
      show steadySection i r = generator from if_pos (h.2.1 hr)]
    exact (mul_one _).trans (one_mul _).symm

end MeetingCharts

end FarTopology.Excision

end
