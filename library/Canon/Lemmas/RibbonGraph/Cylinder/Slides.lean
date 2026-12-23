/-
The slides of the fibres of a cylinder: their ends, their range, and the points of the figures
of sliding vertical ribbons.
-/
import Canon.RibbonGraph.Cylinder
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Slides of the fibres of a cylinder

A slide `RibbonGraphB.fibreSlide a b a' b'` moves the fibres of a cylinder by the affine map
`s ↦ a + b * s` at low heights and by `s ↦ a' + b' * s` at large heights. This file computes it
at these heights, bounds it in between, and reads off the points of the image of a figure of
vertical ribbons under a map of space and under a slide.
-/

open CategoryTheory Set Bundle TopologicalSpace
open scoped ContDiff Manifold

universe v u

namespace RibbonGraphB

variable {N : Type*}

/-- A slide is its first move up to the height `1 / 3`. -/
theorem fibreSlide_of_le (a b a' b' : ℝ) {q : (N × ℝ) × ℝ} (h : q.2 ≤ 1 / 3) :
    fibreSlide a b a' b' q = fibreSpace a b q := by
  unfold fibreSlide fibreSpace
  rw [smoothStep_of_le (by norm_num) h]
  simp

/-- A slide is its second move from the height `2 / 3` on. -/
theorem fibreSlide_of_ge (a b a' b' : ℝ) {q : (N × ℝ) × ℝ} (h : 2 / 3 ≤ q.2) :
    fibreSlide a b a' b' q = fibreSpace a' b' q := by
  unfold fibreSlide fibreSpace
  rw [smoothStep_of_ge (by norm_num) h]
  simp

/-- A slide keeps the position in the 1-manifold and the height, and it moves the coordinate
of `[0, 1]` to a point between its images under the two moves. -/
theorem fibreSlide_between (a b a' b' : ℝ) (q : (N × ℝ) × ℝ) :
    (fibreSlide a b a' b' q).1.1 = q.1.1 ∧ (fibreSlide a b a' b' q).2 = q.2 ∧
      min (a + b * q.1.2) (a' + b' * q.1.2) ≤ (fibreSlide a b a' b' q).1.2 ∧
      (fibreSlide a b a' b' q).1.2 ≤ max (a + b * q.1.2) (a' + b' * q.1.2) := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) q.2
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) q.2
  have e : (fibreSlide a b a' b' q).1.2 = (1 - smoothStep (1 / 3) (2 / 3) q.2) * (a + b * q.1.2) +
      smoothStep (1 / 3) (2 / 3) q.2 * (a' + b' * q.1.2) := rfl
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [e]
    rcases le_total (a + b * q.1.2) (a' + b' * q.1.2) with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  · rw [e]
    rcases le_total (a + b * q.1.2) (a' + b' * q.1.2) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith

variable [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)] {U : Opens (N × ℝ)} {C : Type u}
  [Category.{v} C]

/-- The points of the image of the figure of vertical ribbons over an object under a map of
space are the images of the points of the vertical segments over the points of the object. -/
theorem SurfaceBoundary.exists_mem_cylinder_mapSpace_iff (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (G : (N × ℝ) × ℝ → (N × ℝ) × ℝ) (p : (N × ℝ) × ℝ) :
    (∃ z ∈ (A.cylinder.mapSpace G).1, z.1 = p) ↔
      ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1, G (a.1.proj, t) = p := by
  constructor
  · rintro ⟨_, ⟨z', ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact ⟨_, ⟨_, ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl⟩

/-- If a set contains the points of the vertical ribbons over an object moved by a slide from
`s ↦ a + b * s` to `s ↦ a' + b' * s`, then over each point of the object, at the level `s`, it
has a point at the level `a + b * s` at the height `0` and a point at the level `a' + b' * s`
at the height `1`. -/
theorem SurfaceBoundary.exists_mem_of_cylinder_mapSpace_fibreSlide_subset
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (a b a' b' : ℝ)
    {S : Set (((N × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    (hsub : (A.cylinder.mapSpace (fibreSlide a b a' b')).1 ⊆ S)
    (x : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) × C × Bool) (hx : x ∈ A.pts) :
    (∃ z ∈ S, z.1 = ((x.1.proj.1, a + b * x.1.proj.2), 0)) ∧
      ∃ z ∈ S, z.1 = ((x.1.proj.1, a' + b' * x.1.proj.2), 1) := by
  constructor
  · obtain ⟨z, hz, e⟩ := (A.exists_mem_cylinder_mapSpace_iff (fibreSlide a b a' b') _).2
      ⟨x, hx, 0, ⟨le_rfl, zero_le_one⟩,
        fibreSlide_of_le a b a' b' (q := (x.1.proj, (0 : ℝ))) (by norm_num)⟩
    exact ⟨z, hsub hz, e⟩
  · obtain ⟨z, hz, e⟩ := (A.exists_mem_cylinder_mapSpace_iff (fibreSlide a b a' b') _).2
      ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩,
        fibreSlide_of_ge a b a' b' (q := (x.1.proj, (1 : ℝ))) (by norm_num)⟩
    exact ⟨z, hsub hz, e⟩

end RibbonGraphB
