/-
A uniform bound of the curvature of non-collapsed standard solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LongFlowVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatioZero
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.LowerBound
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Rescaled
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.UniformControl

/-!
# Non-collapsed standard solutions are uniformly bounded before time one

For a standard solution that is non-collapsed below a scale and has the derivative bounds at high
curvature, a point of bounded curvature has balls of volume bounded below. After a definite time
the flow before it is long enough at that scale for large volume to bound the curvature at bounded
distance. So all such solutions have one bound of the curvature up to each `θ < 1`.

* `Riemannian.IsStandardSolution.exists_scal_le_of_noncollapsed`: the bound.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Bundle

set_option maxSynthPendingDepth 3

namespace Riemannian.IsStandardSolution

open Coord (Space)

/-- A standard solution that is `κ`-noncollapsed below the scale `ρ` and has
`|∇R|² ≤ C R³` and `|∂R/∂t| ≤ C R²` where `R > Q₀`. -/
private def IsControlled (κ ρ C Q₀ : ℝ)
    (p : (ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) × ℝ) : Prop :=
  IsStandardSolution p.1 p.2 ∧
    (∀ t ∈ Ico 0 p.2, ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = p.1 t x) →
      ∀ x r, 0 < r → r ≤ ρ → (∀ z ∈ ball g x r, curvatureNorm g z ≤ (r ^ 2)⁻¹) →
        ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure g (ball g x r)) ∧
    (∀ t ∈ Ico 0 p.2, ∀ y, Q₀ < Coord.scal (p.1 t) y →
      Coord.gradInner (p.1 t) (Coord.scal (p.1 t)) (Coord.scal (p.1 t)) y ≤
        C * Coord.scal (p.1 t) y ^ 3) ∧
    ∀ t ∈ Ioo 0 p.2, ∀ y, Q₀ < Coord.scal (p.1 t) y → ∀ d,
      HasDerivAt (fun s => Coord.scal (p.1 s) y) d t → |d| ≤ C * Coord.scal (p.1 t) y ^ 2

/-- **The uniform bound.** For standard solutions that are `κ`-noncollapsed below the scale `ρ`
and have `|∇R|² ≤ C R³` and `|∂R/∂t| ≤ C R²` where `R > Q₀`, the scalar curvature up to a time
`θ < 1` is bounded by a constant of `κ`, `ρ`, `C`, `Q₀` and `θ` alone. -/
theorem exists_scal_le_of_noncollapsed {κ ρ C Q₀ θ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hC : 0 < C)
    (hθ : θ < 1) :
    ∃ K : ℝ, ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T →
      (∀ t ∈ Ico 0 T, ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G t x) →
        ∀ x r, 0 < r → r ≤ ρ → (∀ z ∈ ball g x r, curvatureNorm g z ≤ (r ^ 2)⁻¹) →
          ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure g (ball g x r)) →
      (∀ t ∈ Ico 0 T, ∀ y, Q₀ < Coord.scal (G t) y →
        Coord.gradInner (G t) (Coord.scal (G t)) (Coord.scal (G t)) y ≤
          C * Coord.scal (G t) y ^ 3) →
      (∀ t ∈ Ioo 0 T, ∀ y, Q₀ < Coord.scal (G t) y → ∀ d,
        HasDerivAt (fun s => Coord.scal (G s) y) d t → |d| ≤ C * Coord.scal (G t) y ^ 2) →
      ∀ t ∈ Ico 0 T, t ≤ θ → ∀ y, Coord.scal (G t) y ≤ K := by
  set Q := max (max Q₀ (1 / (1 - θ) + 1)) 1 with hQdef
  have hQ : 0 < Q := one_pos.trans_le (le_max_right _ _)
  obtain ⟨s₀, hs₀, -, hsmall⟩ := exists_curvatureNorm_le_inv_sq C
  obtain ⟨B, t₀, -, ht₀, hB⟩ := exists_pos_scal_le_of_le
  have hdist : ∀ L, ∃ Φ, ∀ i : Subtype (IsControlled κ ρ C Q₀), ∀ t ∈ Ico 0 i.1.2, t ≤ θ →
      ∀ x y : Space 3, Coord.scal (i.1.1 t) x ≤ 2 * Q →
      (∀ s ∈ Icc (0 : ℝ) 1, i.1.1 t (x + s • (y - x)) (y - x) (y - x) ≤ L) →
      Coord.scal (i.1.1 t) y ≤ Φ := by
    intro L
    set r := min ρ (s₀ / √(2 * Q))
    have hr : 0 < r := lt_min hρ (by positivity)
    obtain ⟨C', hlong⟩ := KappaSolutions.exists_scal_mul_sq_le_of_longFlow_of_mem_ball
      (fun _ _ => KappaSolutions.hasZeroVolumeRatio_three) hκ (D := (√L + 1) / r) (by positivity)
      (b₀ := t₀ / r ^ 2) (by positivity)
    refine ⟨max B (C' / r ^ 2), fun ⟨⟨G, T⟩, hG, hnc, hgrad, _⟩ t ht _ x y hx hL => ?_⟩
    rcases le_or_gt t t₀ with htle | htlt
    · exact (hB G T hG t ht htle y).trans (le_max_left _ _)
    obtain ⟨g, hflow, hslice, hharn⟩ := hG.exists_rescaled (ht₀.trans htlt) ht.2 one_pos
    simp only [one_mul] at hflow hslice hharn
    have h0 : (0 : ℝ) ∈ Icc (-t) 0 := ⟨neg_nonpos.2 ht.1, le_rfl⟩
    obtain ⟨hc, -, g₀, hg₀, heq, hscal⟩ := hslice 0 h0
    simp only [add_zero, div_one] at hg₀ hscal
    have hg : ∀ z, (g 0).inner z = G t z := fun z => by
      ext u v
      rw [heq, scaleMetric_inner one_pos, one_mul, hg₀]
    have hQ2 : 0 < √(2 * Q) := by positivity
    have hQ0 : Q₀ ≤ 2 * Q := by
      linarith [((le_max_left Q₀ _).trans (le_max_left _ 1)).trans_eq hQdef.symm]
    have hvol := hnc t ht (g 0) hg x r hr (min_le_left _ _)
      (hsmall G T hG t ht (g 0) hg (2 * Q) (by positivity)
        (fun z hz => hgrad t ht z (hQ0.trans_lt hz)) x hx r hr
        ((le_div_iff₀ hQ2).1 (min_le_right _ _)))
    have hy : y ∈ ball (g 0) x ((√L + 1) / r * r) := by
      rw [div_mul_cancel₀ _ hr.ne']
      have hseg := riemannianEDist_chart_symm_le (g 0)
        (e := OpenPartialHomeomorph.refl (Space 3)) (by simp) (convex_segment x y) (subset_univ _)
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) (a := √L) fun w hw => by
          refine Real.sqrt_le_sqrt ?_
          rw [segment_eq_image'] at hw
          obtain ⟨s, hs, rfl⟩ := hw
          rw [Coord.chartMetric_of_inner_eq hg (by simp)]
          exact hL s hs
      exact lt_of_le_of_lt hseg ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _))
    have hbd := hlong (Space 3) g t hflow hc (fun s hs => (hslice s hs).2.1) hharn x r hr
      (by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]; exact htlt.le) hvol y hy
    rw [hscal] at hbd
    exact ((le_div_iff₀ (pow_pos hr 2)).2 hbd).trans (le_max_right _ _)
  obtain ⟨K, hK⟩ := exists_uniform_derivSq_zero_le
    (G := fun i : Subtype (IsControlled κ ρ C Q₀) => i.1.1) (T := fun i => i.1.2) hθ hC
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    (fun i => i.2.1) (fun i => i.2.2.2.2) hdist
  exact ⟨9 * √K, fun G T h h₁ h₂ h₃ t ht htθ y => (le_abs_self _).trans
    (abs_scal_le_of_derivSq_le (h.isFlowOn.isMetricOn t) (hK ⟨(G, T), h, h₁, h₂, h₃⟩ t ht htθ y))⟩

end Riemannian.IsStandardSolution
