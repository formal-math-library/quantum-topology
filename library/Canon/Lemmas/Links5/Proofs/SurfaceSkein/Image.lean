/-
Figures and pictures of ribbon graphs over a surface under diffeomorphisms.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap

/-!
# Images of figures and pictures over a surface

A smooth map of a thickened surface that preserves the orientation carries a figure that belongs to
a picture to a figure that belongs to the image of the picture.

## Main results

* `Links5.SurfaceSkein.IsFigureOf.map`: images of figures belong to images of pictures.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set Bundle
open scoped Manifold ContDiff

universe v u w

noncomputable section

namespace Links5.SurfaceSkein

open Canon (CouponColour)
open Canon.Skein (RibbonPicture RibbonPoint)
open RibbonGraphB (SurfaceFigure det3 spaceMapDeriv)

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {V : Type u}
  {d : RibbonPoint V (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
  {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} {Θ : M × ℝ → M × ℝ}

/-- A point with a band vector and the point with a normal have corresponding images. -/
theorem IsSamePoint.map (h : IsSamePoint d z) (hd : d.direction.proj = d.framed.proj)
    (hΘ : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Θ)
    (hpos : ∀ x, 0 < det3 (spaceMapDeriv Θ x (1, 0, 0)) (spaceMapDeriv Θ x (0, 1, 0))
      (spaceMapDeriv Θ x (0, 0, 1))) :
    IsSamePoint (tangentMap _ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Θ d.framed,
        tangentMap _ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Θ d.direction, d.colour)
      (Θ z.1, spaceMapDeriv Θ z.1 z.2.1, spaceMapDeriv Θ z.1 z.2.2.1, z.2.2.2) := by
  obtain ⟨⟨q, b⟩, ⟨q', v⟩, c⟩ := d
  obtain ⟨p, v', n, c'⟩ := z
  obtain rfl : q' = q := hd
  obtain ⟨rfl, rfl, rfl, h₄⟩ := h
  have e : ∀ v : (ℝ × ℝ) × ℝ, triple (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Θ q'
      v : (ℝ × ℝ) × ℝ) = spaceMapDeriv Θ q' (triple v) := fun v =>
    (RibbonGraphB.spaceMapDeriv_eq_mfderiv (hΘ q') (triple v)).symm
  refine ⟨rfl, e v, rfl, ?_⟩
  have h := mul_pos (hpos q') h₄
  simp only [← RibbonGraphB.spaceMapCLM_apply Θ] at h
  rw [← RibbonGraphB.det3_map] at h
  exact h.trans_eq (congrArg (fun w => det3 _ w _) (e b).symm)

/-- **The image of a figure that belongs to a picture** belongs to the image of the picture under a
map that preserves the orientation. -/
theorem IsFigureOf.map [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
    {P : RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)} {F : SurfaceFigure M V}
    (h : IsFigureOf P F) (hP : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    (hΘ : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Θ)
    (hpos : ∀ x, 0 < det3 (spaceMapDeriv Θ x (1, 0, 0)) (spaceMapDeriv Θ x (0, 1, 0))
      (spaceMapDeriv Θ x (0, 0, 1))) : IsFigureOf (P.map Θ) (F.mapSpace Θ) where
  exists_ribbon := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨d, hd, hdz⟩ := h.exists_ribbon z hz
    exact ⟨_, ⟨d, hd, rfl⟩, hdz.map (hP d hd) hΘ hpos⟩
  exists_normal := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨z, hz, hdz⟩ := h.exists_normal d hd
    exact ⟨_, ⟨z, hz, rfl⟩, hdz.map (hP d hd) hΘ hpos⟩
  coupons_eq := by
    have e : ((F.mapSpace Θ).1, couponsOf (P.map Θ)) =
        SurfaceFigure.mapSpace Θ (F.1, couponsOf P) := Prod.ext rfl (image_comm fun _ => rfl)
    rw [e, FurtherNotions.CouponTurn.forgetParameters_mapSpace, h.coupons_eq,
      ← FurtherNotions.CouponTurn.forgetParameters_mapSpace]

end Links5.SurfaceSkein

end
