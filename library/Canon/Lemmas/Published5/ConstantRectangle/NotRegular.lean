/-
Constant rectangles that are not regular.
-/
import Canon.Lemmas.Published5.ConstantRectangle.DualForm
import Canon.Lemmas.Published5.ConstantRectangle.Frame

/-!
# Constant rectangles that are not regular

At a common point of four totally real submanifolds the constant maps are holomorphic rectangles.
In complex dimension one the linearised equation along them has constant coefficients and values in
four fixed lines on the edges, and in some orders of the four lines it is not onto.

## Main result

* `Published5.not_isRegularRectangle_const`: such a constant rectangle is not regular.
-/

open scoped Manifold ContDiff Topology Real
open Set Complex HeegaardFloer
open FloerAnalysis hiding triangleStrip

noncomputable section

namespace Published5

variable {h a b l : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X}
  {Tα Tβ Tγ Tδ : Set X} {x : X}

/-- The case in which the bisector of the second and the fourth line is the real axis. -/
theorem not_isRegularRectangle_const_aux (φ : RectangleClass Tα Tβ Tγ Tδ x x x x)
    {Λ : (Fin 1 → ℂ) →L[ℝ] ℂ} (hΛ : Function.Surjective Λ)
    (hJ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v : Fin 1 → ℂ,
      Λ ((show (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) from J h (stripPoint p) x) v) = I * Λ v)
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (hl : |l| < (a + b) * (π / 2))
    (hα : ∀ v ∈ tangentVectors (d := 1) Tα x, (cexp (I * l) * Λ v).im = 0)
    (hβ : ∀ v ∈ tangentVectors (d := 1) Tβ x,
      (cexp (a * (π / 2) * I) * cexp (b * (π / 2) * I) * Λ v).im = 0)
    (hγ : ∀ v ∈ tangentVectors (d := 1) Tγ x,
      (cexp (-(a * (π / 2) * I)) * cexp (b * (π / 2) * I) * Λ v).im = 0)
    (hδ : ∀ v ∈ tangentVectors (d := 1) Tδ x,
      (cexp (-(a * (π / 2) * I)) * cexp (-(b * (π / 2) * I)) * Λ v).im = 0) :
    ¬ IsRegularRectangle J φ h (ContinuousMap.const _ x) := by
  intro hreg
  have hh : 0 < h := hreg.1.1.1
  obtain ⟨g, hg, hgc, hgs, hne⟩ := exists_im_integral_dualForm_ne_zero a b l h
  obtain ⟨ε, hε, R, hK⟩ := exists_rectangle_of_isCompact hgc hgs
  obtain ⟨Γ, hΓ⟩ := (Λ : (Fin 1 → ℂ) →ₗ[ℝ] ℂ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hΛ)
  have hΓ' : ∀ w, Λ (Γ w) = w := fun w => LinearMap.congr_fun hΓ w
  have hpt : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ) :=
    (ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  obtain ⟨η, hη, ⟨M, hM⟩, heq, hedge⟩ := exists_solution_of_isRegularRectangle_const hreg
    (g := fun p => Γ (g (p.1 + p.2 * I)))
    (Γ.toContinuousLinearMap.contDiff.comp (hg.comp hpt)) (a := ε) (b := 1 - ε) (R := R) hε
    (by linarith) fun p hp => by
      have h1 : (p.1 + p.2 * I : ℂ) ∉ tsupport g := fun h => by
        obtain ⟨h1, h2, h3⟩ := hK _ h
        simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im] at h1 h2 h3
        ring_nf at h1 h2 h3
        rcases hp with hp | hp | hp <;> linarith
      rw [image_eq_zero_of_notMem_tsupport h1, map_zero]
  have hmem : ∀ z ∈ puncturedStrip h, (z.re, z.im) ∈ rectangleStrip h := fun z hz => by
    refine ⟨⟨hz.1, mem_univ _⟩, ?_⟩
    rintro (e | e)
    · exact hz.2.1 (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
    · exact hz.2.2 (Complex.ext (by simpa using congrArg Prod.fst e)
        (by simpa using congrArg Prod.snd e))
  have hint : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 →
      HasFDerivAt η (fderiv ℝ η (z.re, z.im)) (z.re, z.im) := fun z hz => by
    have h1 : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 (z.re, z.im) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
    exact ((hη.contDiffAt (Filter.mem_of_superset h1 fun q hq =>
      mem_rectangleStrip_of_mem_interior hq)).differentiableAt (by simp)).hasFDerivAt
  refine hne (im_integral_dualForm (η := fun z => Λ (η (z.re, z.im))) (η' := fun z =>
    Λ.comp ((fderiv ℝ η (z.re, z.im)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))) (M := ‖Λ‖ * M)
    hh ha hb hl ?_ ?_ ?_ hg.continuous hgc hgs ?_ ?_)
  · exact Λ.continuous.comp_continuousOn (hη.continuousOn.comp (by fun_prop) hmem)
  · intro z hz
    exact (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _ (hmem z hz)) (norm_nonneg _))
  · intro z hz
    refine ⟨Λ.hasFDerivAt.comp z
      ((hint z hz).comp z (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt), ?_⟩
    have h1 := congrArg Λ (heq (z.re, z.im) ⟨hz, mem_univ _⟩)
    rw [map_add, hJ _ ⟨hz, mem_univ _⟩, hΓ', re_add_im] at h1
    simpa using h1
  · intro t
    obtain ⟨r, hr⟩ := dualForm_one (a := a) (b := b) (l := l) (h := h) t
    have h1 := hα _ (hedge t).1
    have e : ((1 + t * I : ℂ).re, (1 + t * I : ℂ).im) = ((1 : ℝ), t) := by simp
    simp only [hr, e, mul_assoc, im_ofReal_mul]
    rw [h1, mul_zero]
  · intro t h0 h1
    obtain ⟨r, hr⟩ := dualForm_zero (a := a) (b := b) (l := l) h0 h1
    have e : ((t * I : ℂ).re, (t * I : ℂ).im) = ((0 : ℝ), t) := by simp
    simp only [hr, e]
    rw [mul_assoc (r : ℂ), im_ofReal_mul, mul_eq_zero]
    right
    rcases h0.lt_or_gt with h2 | h2
    · rw [if_neg h2.not_gt, if_neg (h2.trans hh).not_gt]
      exact hβ _ ((hedge t).2.1 h2)
    rcases h1.lt_or_gt with h3 | h3
    · rw [if_pos h2, if_neg h3.not_gt]
      exact hγ _ ((hedge t).2.2.1 h2 h3)
    · rw [if_pos h2, if_pos h3]
      exact hδ _ ((hedge t).2.2.2 h3)

/-- **Constant rectangles between four lines.**  Let the four subsets meet in a point of a complex
curve, with tangent lines at the angles `α`, `β`, `γ`, `δ` in a linear coordinate `Λ`.  When the
line turns counterclockwise from `β` to `γ` and from `γ` to `δ` and `α` lies between `β` and `δ`,
the constant rectangle at the point is not regular. -/
theorem not_isRegularRectangle_const {α β γ δ : ℝ} (φ : RectangleClass Tα Tβ Tγ Tδ x x x x)
    {Λ : (Fin 1 → ℂ) →L[ℝ] ℂ} (hΛ : Function.Surjective Λ)
    (hJ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v : Fin 1 → ℂ,
      Λ ((show (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) from J h (stripPoint p) x) v) = I * Λ v)
    (hγ : γ ∈ Ioo β (β + π)) (hδ : δ ∈ Ioo γ (γ + π)) (hα : α ∈ Ioo β δ)
    (hTα : ∀ v ∈ tangentVectors (d := 1) Tα x, (cexp (-(α * I)) * Λ v).im = 0)
    (hTβ : ∀ v ∈ tangentVectors (d := 1) Tβ x, (cexp (-(β * I)) * Λ v).im = 0)
    (hTγ : ∀ v ∈ tangentVectors (d := 1) Tγ x, (cexp (-(γ * I)) * Λ v).im = 0)
    (hTδ : ∀ v ∈ tangentVectors (d := 1) Tδ x, (cexp (-(δ * I)) * Λ v).im = 0) :
    ¬ IsRegularRectangle J φ h (ContinuousMap.const _ x) := by
  have hπ := Real.pi_pos
  have e1 : (γ - β) / π * (π / 2) = (γ - β) / 2 := by field_simp
  have e2 : (δ - γ) / π * (π / 2) = (δ - γ) / 2 := by field_simp
  have c1 : (((γ - β) / π : ℝ) : ℂ) * (π / 2) = ((γ - β) / 2 : ℝ) := by rw [← e1]; push_cast; ring
  have c2 : (((δ - γ) / π : ℝ) : ℂ) * (π / 2) = ((δ - γ) / 2 : ℝ) := by rw [← e2]; push_cast; ring
  set κ : ℂ := cexp (-(((β + δ) / 2 : ℝ) * I)) with hκ
  have hκ0 : κ ≠ 0 := Complex.exp_ne_zero _
  have key : ∀ {θ : ℝ} {c w : ℂ}, c = ((β + δ) / 2 - θ : ℝ) * I →
      cexp c * (κ * w) = cexp (-(θ * I)) * w := by
    rintro θ c w rfl
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine not_isRegularRectangle_const_aux (a := (γ - β) / π) (b := (δ - γ) / π)
    (l := (β + δ) / 2 - α) φ (Λ := κ • Λ) (fun w => ?_) (fun p hp v => ?_)
    ⟨div_nonneg (sub_nonneg.2 hγ.1.le) hπ.le, (div_lt_one hπ).2 (by linarith [hγ.2])⟩
    ⟨div_nonneg (sub_nonneg.2 hδ.1.le) hπ.le, (div_lt_one hπ).2 (by linarith [hδ.2])⟩ ?_
    (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨v, hv⟩ := hΛ (κ⁻¹ * w)
    exact ⟨v, by simp [hv, hκ0]⟩
  · simp only [smul_apply, smul_eq_mul]
    rw [hJ p hp v, mul_left_comm]
  · rw [add_mul, e1, e2, abs_lt]
    constructor <;> linarith [hα.1, hα.2]
  · simp only [smul_apply, smul_eq_mul]
    rw [key (θ := α) (by push_cast; ring)]
    exact hTα v hv
  · simp only [smul_apply, smul_eq_mul]
    rw [← Complex.exp_add, key (θ := β) (by rw [c1, c2]; push_cast; ring)]
    exact hTβ v hv
  · simp only [smul_apply, smul_eq_mul]
    rw [← Complex.exp_add, key (θ := γ) (by rw [c1, c2]; push_cast; ring)]
    exact hTγ v hv
  · simp only [smul_apply, smul_eq_mul]
    rw [← Complex.exp_add, key (θ := δ) (by rw [c1, c2]; push_cast; ring)]
    exact hTδ v hv

end Published5

end
