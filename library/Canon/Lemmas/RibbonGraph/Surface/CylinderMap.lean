/-
Vertical ribbons under embeddings of surfaces.
-/
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.RibbonGraph.Skein

/-!
# Vertical ribbons under embeddings of surfaces
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-! ### Stacks and vertical ribbons -/

omit [ChartedSpace (ℝ × ℝ) N] in
/-- The map `(ξ₁, ξ₂, τ) ↦ (L (ξ₁, ξ₂), τ)` keeps the vertical vectors. -/
theorem liftPlane_vertical (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ) :
    liftPlane L (0, 0, c) = (0, 0, c) := by
  rw [liftPlane_apply]
  have h : L ((0 : ℝ), (0 : ℝ)) = 0 := map_zero L
  rw [h]
  rfl

omit [ChartedSpace (ℝ × ℝ) N] in
/-- The map `(ξ₁, ξ₂, τ) ↦ (L (ξ₁, ξ₂), τ)` on a multiple of a horizontal vector with a vertical
part. -/
theorem liftPlane_smul_horizontal (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (y : ℝ) (u : ℝ × ℝ) (w : ℝ) :
    liftPlane L (y * u.1, y * u.2, w) = (y * (L u).1, y * (L u).2, w) := by
  rw [liftPlane_apply]
  have h : L (y * u.1, y * u.2) = y • L u := by
    rw [← map_smul]
    rfl
  rw [h]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over the image of a boundary under an embedding of surfaces are the
image of the vertical ribbons over the boundary. -/
theorem SurfaceBoundary.cylinder_map {U : Opens M} (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (f : M → N) (V : Opens N) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (A.map f V hV hinj hd).cylinder = A.cylinder.map f := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceBoundary.cylinder, SurfaceBoundary.map, SurfaceFigure.map, mem_image,
      mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, ?_⟩
      exact Prod.ext rfl (Prod.ext (liftPlane_vertical _ _)
        (Prod.ext (liftPlane_smul_horizontal _ y _ w) rfl))
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      refine ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, ?_⟩
      exact Prod.ext rfl (Prod.ext (liftPlane_vertical _ _)
        (Prod.ext (liftPlane_smul_horizontal _ y _ w) rfl))
  · simp [SurfaceBoundary.cylinder, SurfaceFigure.map]

/-! ### Conjugation of maps of space by an embedding -/

/-- The differential of `f × id`, for a map `f` of surfaces differentiable at `q.1`. -/
theorem hasMFDerivAt_map_prod {f : M → N} {q : M × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f q.1) :
    HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun y : M × ℝ => (f y.1, y.2)) q
      (((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f q.1).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) :=
  (hf.hasMFDerivAt.comp q (hasMFDerivAt_fst q)).prodMk (hasMFDerivAt_snd q)

end RibbonGraphB
