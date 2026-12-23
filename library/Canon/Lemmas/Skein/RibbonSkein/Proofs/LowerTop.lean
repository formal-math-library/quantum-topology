/-
Oriented cubes with a lower top.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph
import Canon.Lemmas.Skein.RibbonSkein.Proofs.CubeCut

/-!
# Cubes with a lower top

An oriented coordinate cube contains, for every height, the oriented cube below this height, and
more generally the image of every embedding of the closed cube into itself.

## Main definitions

* `RibbonSkein.lowerTop`: the cube below a height.

## Main results

* `RibbonGraphB.IsOrientedCube.comp_isPositiveMap`: oriented cubes in an oriented cube.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u

noncomputable section

/-- A positive map that carries the closed cube into itself gives an oriented cube in every
oriented cube. -/
theorem RibbonGraphB.IsOrientedCube.comp_isPositiveMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hσ : IsPositiveMap σ univ) (hσc : MapsTo σ (Icc 0 1) (Icc 0 1)) :
    IsOrientedCube o (β ∘ σ) := by
  have hc : ContDiff ℝ ∞ σ := contDiffOn_univ.1 hσ.contDiffOn
  exact ⟨hβ.1.comp hc.contMDiff, fun p => (hβ.2.1 (σ p)).comp
    (preservesAt_space_of_det3_pos (hσ.det_pos p trivial)) ((hβ.1 _).mdifferentiableAt (by simp))
    (hc.differentiable (by simp) p).mdifferentiableAt,
    hβ.2.2.comp (hσ.injOn.mono (subset_univ _)) hσc⟩

namespace RibbonSkein

/-- The cube with its top lowered to the height `h`. -/
def lowerTop (h : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  heightMap fun t => h * t

variable {h : ℝ}

/-- The change of heights of a lowered cube has a positive derivative. -/
theorem deriv_lowerTop_pos (h0 : 0 < h) (t : ℝ) : 0 < deriv (fun t => h * t) t := by
  simpa using h0

/-- A lowered cube is embedded with positive Jacobian. -/
theorem isPositiveMap_lowerTop (h0 : 0 < h) : IsPositiveMap (lowerTop h) univ where
  contDiffOn := (contDiff_heightMap (by fun_prop)).contDiffOn
  injOn := (injective_heightMap (deriv_lowerTop_pos h0)).injOn
  det_pos x _ := by
    have hd : DifferentiableAt ℝ (fun t => h * t) x.2.2 := by fun_prop
    simp only [lowerTop, fderiv_heightMap hd, heightLin_apply]
    simpa [det3] using h0

/-- A lowered cube lies in the cube. -/
theorem mapsTo_lowerTop (h0 : 0 < h) (h1 : h ≤ 1) : MapsTo (lowerTop h) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  obtain ⟨hx1, hx2, hx3⟩ := mem_Icc_space_iff.1 hx
  exact mem_Icc_space_iff.2 ⟨hx1, hx2, mul_nonneg h0.le hx3.1, mul_le_one₀ h1 hx3.1 hx3.2⟩

/-- The points of the cube whose heights lie in an interval, in a lowered cube. -/
theorem image_lowerTop (h0 : 0 < h) (J : Set ℝ) :
    lowerTop h '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ {t | h * t ∈ J})) =
      Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ J) := by
  refine Set.Subset.antisymm ?_ fun x ⟨h1, h2, h3⟩ => ?_
  · rintro _ ⟨x, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨h1, h2, h3⟩
  · have h4 : h * (x.2.2 / h) = x.2.2 := mul_div_cancel₀ _ h0.ne'
    exact ⟨(x.1, x.2.1, x.2.2 / h), ⟨h1, h2, show h * (x.2.2 / h) ∈ J by rwa [h4]⟩,
      Prod.ext rfl (Prod.ext rfl h4)⟩

end RibbonSkein
