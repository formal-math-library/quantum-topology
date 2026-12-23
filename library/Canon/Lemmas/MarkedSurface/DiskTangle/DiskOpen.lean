/-
The interior of an embedded closed disc of a surface is open.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The interior of an embedded disc is open

On a surface, possibly with boundary, the image of the open unit disc under an embedding of the
closed unit disc is an open set: in a chart at a point of this image the embedding is a
continuous injective map from an open set of the plane to a real vector space of dimension two,
and by the invariance of domain in dimension two its image is open.

## Main results

* `MarkedSurface.IsDisk.isOpen_diff_of_isMarkedSurface`: the interior `B \ C` of a closed disc
  `B` with boundary circle `C` in a surface is open.
-/

open Topology Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The interior of an embedded disc is open** (invariance of domain). On a surface, the
interior `B \ C` of an embedded closed disc `B` with boundary circle `C` is open. -/
theorem IsDisk.isOpen_diff_of_isMarkedSurface (hSM : IsMarkedSurface I S M) {B C : Set S}
    (hB : IsDisk B C) : IsOpen (B \ C) := by
  classical
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨z₀, rfl⟩, hxC⟩
  have hz₀ : ‖(z₀ : ℂ)‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp z₀.2) fun h => hxC ⟨z₀, h, rfl⟩
  -- the embedding, extended to the plane
  let F : ℂ → S := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f z₀
  have hFf : ∀ z : closedBall (0 : ℂ) 1, F z = f z := fun z => dif_pos z.2
  have hFcont : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun z => (hFf z).symm
  have hFinj : InjOn F (closedBall (0 : ℂ) 1) := by
    intro z hz w hw h
    have h' : f ⟨z, hz⟩ = f ⟨w, hw⟩ := by rw [← hFf ⟨z, hz⟩, ← hFf ⟨w, hw⟩]; exact h
    exact congrArg Subtype.val (hf.injective h')
  -- the part of the open disc that the embedding maps into the domain of a chart
  have hU : IsOpen (ball (0 : ℂ) 1 ∩ F ⁻¹' (extChartAt I (f z₀)).source) :=
    (hFcont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      (isOpen_extChartAt_source (I := I) (f z₀))
  have hg : ContinuousOn (fun z => extChartAt I (f z₀) (F z))
      (ball (0 : ℂ) 1 ∩ F ⁻¹' (extChartAt I (f z₀)).source) :=
    (continuousOn_extChartAt (I := I) (f z₀)).comp
      (hFcont.mono (inter_subset_left.trans ball_subset_closedBall)) fun z hz => hz.2
  have hginj : InjOn (fun z => extChartAt I (f z₀) (F z))
      (ball (0 : ℂ) 1 ∩ F ⁻¹' (extChartAt I (f z₀)).source) := by
    intro z hz w hw h
    exact hFinj (ball_subset_closedBall hz.1) (ball_subset_closedBall hw.1)
      ((extChartAt I (f z₀)).injOn hz.2 hw.2 h)
  -- by the invariance of domain its image in the chart is open
  have hW := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    Complex.finrank_real_complex hSM.finrank_eq_two hU hg hginj
  have hN := (continuousOn_extChartAt (I := I) (f z₀)).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := I) (f z₀)) hW
  have hz₀U : (z₀ : ℂ) ∈ ball (0 : ℂ) 1 ∩ F ⁻¹' (extChartAt I (f z₀)).source := by
    have h : F z₀ ∈ (extChartAt I (f z₀)).source := by
      rw [hFf z₀]
      exact mem_extChartAt_source (I := I) (f z₀)
    exact ⟨mem_ball_zero_iff.mpr hz₀, h⟩
  have hxN : f z₀ ∈ (extChartAt I (f z₀)).source ∩ extChartAt I (f z₀) ⁻¹'
      ((fun z => extChartAt I (f z₀) (F z)) ''
        (ball (0 : ℂ) 1 ∩ F ⁻¹' (extChartAt I (f z₀)).source)) :=
    ⟨mem_extChartAt_source (I := I) (f z₀),
      ⟨z₀, hz₀U, congrArg (extChartAt I (f z₀)) (hFf z₀)⟩⟩
  refine Filter.mem_of_superset (hN.mem_nhds hxN) ?_
  rintro y ⟨hy, z, hz, hzy⟩
  have hyz : F z = y := (extChartAt I (f z₀)).injOn hz.2 hy hzy
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
  have hyf : f ⟨z, hzc⟩ = y := by rw [← hFf ⟨z, hzc⟩]; exact hyz
  refine ⟨⟨⟨z, hzc⟩, hyf⟩, ?_⟩
  rintro ⟨w, hw, hwy⟩
  have hzw : (⟨z, hzc⟩ : closedBall (0 : ℂ) 1) = w := hf.injective (hyf.trans hwy.symm)
  have h1 : ‖z‖ = 1 := by
    have := hw
    rw [← hzw] at this
    exact this
  exact absurd (mem_ball_zero_iff.mp hz.1) (by rw [h1]; exact lt_irrefl 1)

end MarkedSurface
