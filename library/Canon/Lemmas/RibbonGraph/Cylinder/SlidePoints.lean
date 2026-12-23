/-
The points of the figure of vertical ribbons over an object of a cylinder that slide along
their fibres.
-/
import Canon.Lemmas.RibbonGraph.Cylinder.Slides

/-!
# The points of sliding vertical ribbons

The associator and the unitors of the category of ribbon diagrams over a cylinder are drawn by
vertical ribbons that slide along their fibres (`RibbonGraphB.fibreSlide`). Each point of such
a figure lies over a point of the object, at a level between the images of the level of that
point under the two moves of the slide, at the first image at the height `0` and at the second
at the height `1`.
-/

open CategoryTheory Set Bundle TopologicalSpace
open scoped ContDiff Manifold

universe v u

namespace RibbonGraphB

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)] {U : Opens (N × ℝ)}
  {C : Type u} [Category.{v} C]

/-- Every point of the figure of the vertical ribbons over an object, moved by a slide from
`s ↦ a + b * s` to `s ↦ a' + b' * s`, lies over a point of the object, at the level `s`: its
level lies between `a + b * s` and `a' + b' * s`, it is `a + b * s` at the height `0` and
`a' + b' * s` at the height `1`. -/
theorem SurfaceBoundary.exists_mem_of_mem_cylinder_mapSpace_fibreSlide
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (a b a' b' : ℝ)
    {z : ((N × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (A.cylinder.mapSpace (fibreSlide a b a' b')).1) :
    ∃ x ∈ A.pts, z.1.1.1 = x.1.proj.1 ∧
      min (a + b * x.1.proj.2) (a' + b' * x.1.proj.2) ≤ z.1.1.2 ∧
      z.1.1.2 ≤ max (a + b * x.1.proj.2) (a' + b' * x.1.proj.2) ∧
      (z.1.2 = 0 → z.1.1.2 = a + b * x.1.proj.2) ∧
      (z.1.2 = 1 → z.1.1.2 = a' + b' * x.1.proj.2) := by
  obtain ⟨x, hx, t, -, e⟩ :=
    (A.exists_mem_cylinder_mapSpace_iff (fibreSlide a b a' b') z.1).1 ⟨z, hz, rfl⟩
  have hb := fibreSlide_between a b a' b' (x.1.proj, t)
  have he0 := fibreSlide_of_le a b a' b' (q := (x.1.proj, t))
  have he1 := fibreSlide_of_ge a b a' b' (q := (x.1.proj, t))
  rw [e] at hb he0 he1
  refine ⟨x, hx, hb.1, hb.2.2.1, hb.2.2.2, fun h0 => ?_, fun h1 => ?_⟩
  · have ht0 : t = 0 := hb.2.1.symm.trans h0
    rw [he0 (by rw [ht0]; norm_num)]
    rfl
  · have ht1 : t = 1 := hb.2.1.symm.trans h1
    rw [he1 (by rw [ht1]; norm_num)]
    rfl

end RibbonGraphB
