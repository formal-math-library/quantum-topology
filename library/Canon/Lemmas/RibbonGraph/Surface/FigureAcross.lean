/-
Images of figures as images in space.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack

/-!
# Images of figures as images in space

The image of a figure under a map `f` of surfaces is its image under `f × id`, and images respect
unions.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace FurtherNotions.CouponTurn

open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] {f : M → N}

/-- The image of a figure under `f × id` is its image under this map of space. -/
theorem SurfaceFigure.map_eq_across_prod (T : SurfaceFigure M C)
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) :
    T.map f = T.across fun y : M × ℝ => (f y.1, y.2) :=
  T.map_eq_across (f := fun _ => f) (t := 0) hf

/-- The image of a union of figures under an embedding is the union of the images. -/
theorem SurfaceFigure.map_sup (f : M → N) (T T' : SurfaceFigure M C) :
    (T ⊔ T').map f = T.map f ⊔ T'.map f :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

end RibbonGraphB

end
