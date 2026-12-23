/-
Maps of space that slide every level along the second coordinate and change the heights, and
their images of planar ribbons.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# Planar maps

A planar map slides the points of every level of space along the second coordinate and changes
the heights: `(x, y, h) ↦ (x, G h y, υ h)`. It keeps the plane of first coordinate `1 / 2` and
its front, so it carries ribbons in this plane to ribbons in this plane.

## Main definitions

* `RibbonGraphB.planarMap`: planar maps.

## Main results

* `RibbonGraphB.curveFigureOn_planar_reparam`: a ribbon in the plane is parametrised by heights.
* `RibbonGraphB.curveFigureOn_map_planarMap`: its image under a planar map.
-/

open CategoryTheory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The map of space `(x, y, h) ↦ (x, G h y, υ h)`. -/
def planarMap (G : ℝ → ℝ → ℝ) (υ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, G p.2.2 p.2.1, υ p.2.2)

variable {G : ℝ → ℝ → ℝ} {υ : ℝ → ℝ}

/-- The derivative of a planar map. -/
theorem fderiv_planarMap (hG : Differentiable ℝ fun q : ℝ × ℝ => G q.1 q.2)
    (hυ : Differentiable ℝ υ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (planarMap G υ) p v =
      (v.1, fderiv ℝ (fun q : ℝ × ℝ => G q.1 q.2) (p.2.2, p.2.1) (v.2.2, v.2.1),
        deriv υ p.2.2 * v.2.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => ((p.2.2, p.2.1) : ℝ × ℝ))
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    (hasFDerivAt_snd.snd).prodMk hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (planarMap G υ) _ p :=
    hasFDerivAt_fst.prodMk (((hG _).hasFDerivAt.comp p h1).prodMk
      ((hυ p.2.2).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd.snd))
  rw [h2.fderiv]
  simp [mul_comm]

/-- A planar map keeps the first coordinate direction. -/
theorem fderiv_planarMap_fst (hG : Differentiable ℝ fun q : ℝ × ℝ => G q.1 q.2)
    (hυ : Differentiable ℝ υ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (planarMap G υ) p (1, 0, 0) = (1, 0, 0) := by
  rw [fderiv_planarMap hG hυ]
  simp only [mul_zero]
  rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
  rfl

variable {C : Type u} [Category.{v} C]

/-- A ribbon in the plane of first coordinate `1 / 2`, faced by the first coordinate direction,
along which the height increases, is the ribbon over its heights. -/
theorem curveFigureOn_planar_reparam {J : Set ℝ} {F H f : ℝ → ℝ} (σ : ℝ) (X : C)
    (hH : Differentiable ℝ H) (hpos : ∀ s ∈ J, 0 < deriv H s)
    (hf : ∀ s ∈ J, DifferentiableAt ℝ f (H s) ∧ (f ∘ H) =ᶠ[𝓝 s] F) :
    curveFigureOn J (fun s => (1 / 2, F s, H s)) (fun _ => (1, 0, 0)) σ X =
      curveFigureOn (H '' J) (fun h => (1 / 2, f h, h)) (fun _ => (1, 0, 0)) σ X := by
  have hd : ∀ s ∈ J, deriv (fun s => (((1 : ℝ) / 2, F s, H s) : ℝ × ℝ × ℝ)) s =
      deriv H s • deriv (fun h => (((1 : ℝ) / 2, f h, h) : ℝ × ℝ × ℝ)) (H s) := by
    intro s hs
    obtain ⟨hfd, hfe⟩ := hf s hs
    have h1 : HasDerivAt (fun h => (((1 : ℝ) / 2, f h, h) : ℝ × ℝ × ℝ))
        ((0 : ℝ), deriv f (H s), (1 : ℝ)) (H s) :=
      (hasDerivAt_const _ _).prodMk (hfd.hasDerivAt.prodMk (hasDerivAt_id _))
    have h2 := (hfd.hasDerivAt.comp s (hH s).hasDerivAt).congr_of_eventuallyEq hfe.symm
    have h3 : HasDerivAt (fun s => (((1 : ℝ) / 2, F s, H s) : ℝ × ℝ × ℝ))
        ((0 : ℝ), deriv f (H s) * deriv H s, deriv H s) s :=
      (hasDerivAt_const _ _).prodMk (h2.prodMk (hH s).hasDerivAt)
    rw [h1.deriv, h3.deriv]
    simp [mul_comm]
  have he : ∀ s ∈ J, F s = f (H s) := fun s hs => ((hf s hs).2.self_of_nhds).symm
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    refine ⟨H s, mem_image_of_mem H hs, a * deriv H s, mul_pos ha (hpos s hs), b, hb,
      e * deriv H s, ?_⟩
    simp only [hd s hs, smul_smul, he s hs, mul_right_comm a σ]
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, ha, b, hb, e, rfl⟩
    refine ⟨s, hs, a / deriv H s, div_pos ha (hpos s hs), b, hb, e / deriv H s, ?_⟩
    have hne := (hpos s hs).ne'
    simp only [hd s hs, smul_smul, he s hs, div_mul_cancel₀ e hne]
    rw [mul_right_comm (a / _) σ, div_mul_cancel₀ a hne]

/-- The image of a ribbon in the plane under a planar map that keeps its heights increasing. -/
theorem curveFigureOn_map_planarMap (hG : Differentiable ℝ fun q : ℝ × ℝ => G q.1 q.2)
    (hυ : Differentiable ℝ υ) {J : Set ℝ} {F H f : ℝ → ℝ} (σ : ℝ) (X : C)
    (hF : Differentiable ℝ F) (hH : Differentiable ℝ H)
    (hpos : ∀ s ∈ J, 0 < deriv υ (H s) * deriv H s)
    (hf : ∀ s ∈ J, DifferentiableAt ℝ f (υ (H s)) ∧
      (f ∘ υ ∘ H) =ᶠ[𝓝 s] fun u => G (H u) (F u)) :
    (curveFigureOn J (fun s => (1 / 2, F s, H s)) (fun _ => (1, 0, 0)) σ X).map (planarMap G υ) =
      curveFigureOn ((υ ∘ H) '' J) (fun h => (1 / 2, f h, h)) (fun _ => (1, 0, 0)) σ X := by
  have hΘ : Differentiable ℝ (planarMap G υ) :=
    differentiable_fst.prodMk
      ((hG.comp (differentiable_snd.snd.prodMk differentiable_snd.fst)).prodMk
        (hυ.comp differentiable_snd.snd))
  have hγ : Differentiable ℝ fun s => (((1 : ℝ) / 2, F s, H s) : ℝ × ℝ × ℝ) :=
    (differentiable_const _).prodMk (hF.prodMk hH)
  rw [curveFigureOn_map hΘ hγ]
  simp only [fderiv_planarMap_fst hG hυ]
  refine curveFigureOn_planar_reparam (H := υ ∘ H) σ X (hυ.comp hH)
    (fun s hs => ?_) hf
  rw [deriv_comp s (hυ _) (hH s)]
  exact hpos s hs

end RibbonGraphB

end
