/-
Images and restrictions of surface figures.
-/
import Canon.Lemmas.RibbonGraph.Surface.Diagram

/-!
# Images and restrictions of surface figures

The image of the image of a figure is its image under the composite; a diagram whose points lie over
an open subset is a diagram over this subset.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace

open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the image of a figure is its image under the composite, for differentiable
maps of surfaces. -/
theorem SurfaceFigure.map_map (T : SurfaceFigure M C) {f : M → N} {g : N → P}
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    (hg : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p) :
    (T.map f).map g = T.map (g ∘ f) := by
  have key : ∀ (p : M) (v : ℝ × ℝ × ℝ),
      mapDeriv g (f p) (mapDeriv f p v) = mapDeriv (g ∘ f) p v := by
    intro p v
    unfold mapDeriv
    rw [mfderiv_comp p (hg (f p)) (hf p)]
    rfl
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' T.1) = _ '' T.1
    rw [image_image]
    refine image_congr fun z _ => ?_
    simp only [key, Function.comp_apply]
  · show _ '' (_ '' T.2) = _ '' T.2
    rw [image_image]
    rfl

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U V : Opens M}

/-- A diagram over the surface `V` whose points lie over the open subset `U` is a diagram over
`U`, between any two boundaries over `U` that have the points of its bottom and of its top: a
diagram over `U` with the same figure. -/
theorem exists_figure_eq_of_pts {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    (S : SurfaceDiagram V A' B') (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (hA : A.pts = A'.pts) (hB : B.pts = B'.pts) (hU : ∀ p ∈ S.support, p.1 ∈ U) :
    ∃ S' : SurfaceDiagram U A B, S'.figure = S.figure := by
  have key : ∀ {A₁ B₁ : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U A₁ B₁),
      A₁ = A → B₁ = B → ∃ S' : SurfaceDiagram U A B, S'.figure = T.figure := by
    rintro A₁ B₁ T rfl rfl
    exact ⟨T, rfl⟩
  exact key (S.restrict U hU) (SurfaceBoundary.ext_pts hA.symm) (SurfaceBoundary.ext_pts hB.symm)

end SurfaceDiagram

end RibbonGraphB
