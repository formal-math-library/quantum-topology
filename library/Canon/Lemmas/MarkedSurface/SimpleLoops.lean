/-
Simple loops on the torus and in the punctured plane: the properties that make a loop simple,
and two simple loops of the torus that are not ambient isotopic.
-/
import Canon.Lemmas.MarkedSurface.TorusAxes
import Canon.Lemmas.MarkedSurface.StarRigidity

/-!
# Simple loops on the torus and in the punctured plane

A simple loop of a marked surface `(S, M)` is a curve diagram which is connected, contains no
marked point, has no crossing and is not the boundary circle of a closed disc without marked
points.  This file proves these properties for the loops on which the bangles of a loop are
tested.

* `MarkedSurface.not_isCrossing_of_planarAt_line`: a point at which a subset is a line in a
  planar chart is not a crossing.
* `MarkedSurface.simple_torus_loop`, `MarkedSurface.simple_torus_loop_swap`: the two loops
  `Circle × {1}` and `{1} × Circle` of the torus without marked points.
* `MarkedSurface.not_ambientIsotopic_torus_axes`: these two loops are not ambient isotopic.
* `MarkedSurface.simple_plane_circle_punctured`: the unit circle of the plane with the marked
  point `0`.
-/

open Set

namespace MarkedSurface

/-- A point at which a subset is a line in a planar chart is not a crossing of it. -/
theorem not_isCrossing_of_planarAt_line {S : Type*} [TopologicalSpace S] {M K : Set S} {p : S}
    (h : PlanarAt K p {z : ℂ | z.im = 0}) : ¬ IsCrossing M K p := by
  rintro ⟨-, -, e₂, h₂, h₂0, h₂K⟩
  obtain ⟨e₁, h₁, h₁0, h₁K⟩ := h
  exact not_line_and_cross e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K

/-- The loop `Circle × {1}` of the torus without marked points is a curve diagram, connected,
without marked points and without crossings, and bounds no disc. -/
theorem simple_torus_loop :
    IsCurveDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ∧
      IsConnected {q : Circle × Circle | q.2 = 1} ∧
      {q : Circle × Circle | q.2 = 1} ∩ (∅ : Set (Circle × Circle)) = ∅ ∧
      (∀ p, ¬ IsCrossing (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} p) ∧
      ¬ ∃ B : Set (Circle × Circle), IsDisk B {q : Circle × Circle | q.2 = 1} ∧
        B ∩ (∅ : Set (Circle × Circle)) = ∅ := by
  refine ⟨isIrreducible_torus_loop.1, ?_, inter_empty _, fun p hp => ?_, ?_⟩
  · have h := isConnected_torus_loop
    rwa [sdiff_empty] at h
  · exact not_isCrossing_of_planarAt_line (planarAt_torus_loop hp.1) hp
  · rintro ⟨B, hB, -⟩
    exact not_isDisk_of_subset_torus_loop hB subset_rfl

/-- The loop `{1} × Circle` of the torus without marked points is a curve diagram, connected,
without marked points and without crossings, and bounds no disc. -/
theorem simple_torus_loop_swap :
    IsCurveDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} ∧
      IsConnected {q : Circle × Circle | q.1 = 1} ∧
      {q : Circle × Circle | q.1 = 1} ∩ (∅ : Set (Circle × Circle)) = ∅ ∧
      (∀ p, ¬ IsCrossing (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} p) ∧
      ¬ ∃ B : Set (Circle × Circle), IsDisk B {q : Circle × Circle | q.1 = 1} ∧
        B ∩ (∅ : Set (Circle × Circle)) = ∅ := by
  refine ⟨isCurveDiagram_torus_loop_swap, ?_, inter_empty _, fun p hp => ?_, ?_⟩
  · rw [← image_prodComm_torus_loop]
    exact simple_torus_loop.2.1.image _ (Homeomorph.prodComm Circle Circle).continuous.continuousOn
  · exact not_isCrossing_of_planarAt_line (planarAt_torus_loop_swap hp.1) hp
  · rintro ⟨B, ⟨f, hf, rfl, hfC⟩, -⟩
    refine not_isDisk_of_subset_torus_loop (B := Homeomorph.prodComm Circle Circle '' range f)
      (C := {q : Circle × Circle | q.2 = 1})
      ⟨fun z => Homeomorph.prodComm Circle Circle (f z),
        (Homeomorph.prodComm Circle Circle).isEmbedding.comp hf, range_comp _ _, ?_⟩ subset_rfl
    rw [← image_image (Homeomorph.prodComm Circle Circle) f, hfC]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hq
      exact ⟨(q.2, q.1), hq, rfl⟩

/-- The loops `Circle × {1}` and `{1} × Circle` of the torus are not ambient isotopic: along an
isotopy the second coordinate of the image of the first loop would be a map of the circle
homotopic to a constant, and at the end a homeomorphism of the circle. -/
theorem not_ambientIsotopic_torus_axes :
    ¬ AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      {q : Circle × Circle | q.1 = 1} := by
  rintro ⟨h, hc, h0, -, h1⟩
  have hcont : Continuous fun x : unitInterval × Circle => (h x.1 (x.2, 1)).2 :=
    continuous_snd.comp (hc.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)))
  let f : C(Circle, Circle) :=
    ⟨fun z => (h 1 (z, 1)).2, hcont.comp (continuous_const.prodMk continuous_id)⟩
  have hmem : ∀ z : Circle, (h 1 (z, 1)).1 = 1 := fun z => by
    have : h 1 (z, 1) ∈ h 1 '' {q : Circle × Circle | q.2 = 1} := ⟨(z, 1), rfl, rfl⟩
    rw [h1] at this
    exact this
  have hinj : Function.Injective f := by
    intro z w hzw
    have h2 : h 1 (z, 1) = h 1 (w, 1) := Prod.ext ((hmem z).trans (hmem w).symm) hzw
    exact congrArg Prod.fst ((h 1).injective h2)
  have hsurj : Function.Surjective f :=
    Circle.surjective_of_continuous_of_injective f.continuous hinj
  let s : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) f.continuous
  have hs : (s : C(Circle, Circle)) = f := by
    ext z
    rfl
  have hhom : f.Homotopic (ContinuousMap.const Circle 1) := by
    refine ⟨ContinuousMap.Homotopy.symm
      ⟨⟨fun x : unitInterval × Circle => (h x.1 (x.2, 1)).2, hcont⟩, fun z => ?_, fun z => rfl⟩⟩
    change (h 0 (z, 1)).2 = 1
    rw [h0]
    rfl
  have hdeg : Circle.degree f = 0 := by
    rw [Circle.degree_eq_of_homotopic hhom, Circle.degree_const]
  rcases Circle.degree_homeomorph s with h2 | h2 <;> rw [hs, hdeg] at h2 <;> norm_num at h2

/-- The unit circle of the plane with the marked point `0` is a curve diagram, connected,
without marked points and without crossings, and bounds no disc without marked point. -/
theorem simple_plane_circle_punctured :
    IsCurveDiagram ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∧
      IsConnected (Metric.sphere (0 : ℂ) 1) ∧
      Metric.sphere (0 : ℂ) 1 ∩ ({0} : Set ℂ) = ∅ ∧
      (∀ p, ¬ IsCrossing ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) p) ∧
      ¬ ∃ B : Set ℂ, IsDisk B (Metric.sphere (0 : ℂ) 1) ∧ B ∩ ({0} : Set ℂ) = ∅ := by
  have hM : ({0} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, mem_sphere_iff_norm, sub_zero,
      mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    simp
  have hKM : Metric.sphere (0 : ℂ) 1 ∩ ({0} : Set ℂ) = ∅ := by rw [inter_comm, hM]
  refine ⟨isCurveDiagram_unit_circle hM, ?_, hKM, fun p hp => ?_, ?_⟩
  · have h := isConnected_unit_circle_diff hM
    rwa [show Metric.sphere (0 : ℂ) 1 \ ({0} : Set ℂ) = Metric.sphere (0 : ℂ) 1 from ?_] at h
    ext z
    simp only [mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp, mem_sphere_iff_norm, sub_zero]
    rintro h rfl
    simp at h
  · exact not_isCrossing_of_planarAt_line (planarAt_unit_circle hp.1) hp
  · rintro ⟨B, hB, hBM⟩
    have h1 := (isLoopRemoval_unit_circle_iff (M := ({0} : Set ℂ)) (K' := ∅) (P := ∅) hM).1
      ⟨B, _, hB, (empty_union _).symm, inter_empty _, hBM, empty_inter _⟩
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 ∩ ({0} : Set ℂ) :=
      ⟨Metric.mem_closedBall_self zero_le_one, rfl⟩
    rw [← h1.2] at h0
    exact h0

end MarkedSurface
