import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeCollar
import Mathlib.Analysis.Complex.Norm

/-!
# A model disc inside the rounded rectangle

Inside a thin slab about the middle slice of the strip between two walls, the points of level at
least `0` form a solid cylinder. Along the rays from the middle of each slice there is a map of
this cylinder into the product of the closed unit disc and `[-1, 1]` which, for levels in
`[0, μ]`, has radius `1 - η r / μ` at level `r` and keeps the direction, and which takes the levels
above `μ` inside radius `1 - η`.

## Main results

* `Canon.Smoothing.exists_edgeDiscModel`: the map exists.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Canon.Smoothing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The slice vector as a complex number. -/
private def sliceComplex (x : E3) : ℂ := ⟨sliceVector x 0, sliceVector x 1⟩

private theorem norm_sliceComplex (x : E3) : ‖sliceComplex x‖ = ‖sliceVector x‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
  simp [sliceComplex, Fin.sum_univ_two]

private theorem continuous_sliceComplex : Continuous sliceComplex := by
  have h (i : Fin 2) : Continuous fun x : E3 => sliceVector x i :=
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp contDiff_sliceVector.continuous
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))

/-- The radius at a level above `μ`, divided by `1 - η`. -/
private def innerRadius (μ L r : ℝ) : ℝ := (1 - L) / (1 - μ) * (1 - r / 8) + r / 8

/-- There is a model disc inside the rounded rectangle in every slice near the middle one. -/
theorem exists_edgeDiscModel {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b)
    (hb' : b ≤ 1 / 2) {η μ d : ℝ} (hη : 0 < η ∧ η < 1 / 2) (hμ : 0 < μ ∧ μ < 1)
    (hd : 0 < d ∧ d < 1) :
    let S := {x : E3 | 0 < x 1 ∧ x 1 < 5 ∧ |x 2| ≤ d / 4 ∧ 0 ≤ edgeLevel a b x}
    ∃ Φ : E3 → ℂ × ℝ, ContinuousOn Φ S ∧ InjOn Φ S ∧
      MapsTo Φ S (closedBall 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ x ∈ S, edgeLevel a b x ≤ μ → Φ x = ((1 - η * edgeLevel a b x / μ) •
        (‖sliceVector x‖⁻¹ • (⟨sliceVector x 0, sliceVector x 1⟩ : ℂ)), 4 * x 2 / d)) ∧
      (∀ x ∈ S, μ < edgeLevel a b x → ‖(Φ x).1‖ < 1 - η) := by
  intro S
  set L := edgeLevel a b
  set f₁ : E3 → ℂ := fun x => (1 - η * L x / μ) • (‖sliceVector x‖⁻¹ • sliceComplex x) with hf₁
  set f₂ : E3 → ℂ := fun x => ((1 - η) *
    ((1 - L x) / (1 - μ) * (‖sliceVector x‖⁻¹ - 1 / 8) + 1 / 8)) • sliceComplex x with hf₂
  set f : E3 → ℂ := fun x => if L x ≤ μ then f₁ x else f₂ x with hf
  have h1μ : 0 < 1 - μ := by linarith
  have hdom : ∀ x ∈ S, x ∈ edgeDomain a b := fun x hx =>
    ⟨hx.1, hx.2.1, lt_of_le_of_lt hx.2.2.1 (by linarith), lt_of_lt_of_le (by norm_num) hx.2.2.2⟩
  have hbound : ∀ x ∈ S, ‖sliceVector x‖ < 8 := fun x hx => by
    have h0 : |x 0| < 5 := not_le.1 fun h => by
      have := edgeLevel_le_neg_one ha ha' hb hb' (hdom x hx).2.2.1 (Or.inr (Or.inr h))
      have := hx.2.2.2
      linarith
    have hsq : ‖sliceVector x‖ ^ 2 = x 0 ^ 2 + (x 1 - 5 / 2) ^ 2 := by
      simp [sliceVector_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    obtain ⟨h0l, h0r⟩ := abs_lt.1 h0
    nlinarith [norm_nonneg (sliceVector x), hx.1, hx.2.1]
  -- the radius in the two ranges
  have hne : ∀ x, L x < 1 → sliceVector x ≠ 0 := fun x hx h => by
    have h0 : x 0 = 0 := by simpa [sliceVector_apply] using congrArg (fun v : E2 => v 0) h
    have h1 : x 1 - 5 / 2 = 0 := by simpa [sliceVector_apply] using congrArg (fun v : E2 => v 1) h
    exact hx.ne (edgeLevel_eq_one ha ha' hb hb' (by rw [h0, abs_zero]; norm_num)
      ⟨by linarith, by linarith⟩)
  have hlo : ∀ x ∈ S, L x ≤ μ → ‖f x‖ = 1 - η * L x / μ ∧ 1 - η ≤ ‖f x‖ := fun x hx h => by
    have h' : η * L x / μ ≤ η := by
      rw [div_le_iff₀ hμ.1]
      exact mul_le_mul_of_nonneg_left h hη.1.le
    have : ‖f x‖ = 1 - η * L x / μ := by
      rw [hf]
      simp only [if_pos h, hf₁, norm_smul, norm_inv, norm_norm, norm_sliceComplex]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x (by linarith))), mul_one,
        Real.norm_of_nonneg (by linarith)]
    exact ⟨this, by linarith⟩
  have hA : ∀ x, μ < L x → (1 - L x) / (1 - μ) ∈ Ico (0 : ℝ) 1 := fun x h =>
    ⟨div_nonneg (sub_nonneg.2 (edgeLevel_le_one a b x)) h1μ.le, (div_lt_one h1μ).2 (by linarith)⟩
  have hhi : ∀ x ∈ S, μ < L x →
      ‖f x‖ = (1 - η) * innerRadius μ (L x) ‖sliceVector x‖ := fun x hx h => by
    obtain ⟨hA0, hA1⟩ := hA x h
    rw [hf]
    simp only [if_neg h.not_ge, hf₂, norm_smul, norm_sliceComplex, Real.norm_eq_abs]
    rcases eq_or_ne (sliceVector x) 0 with h0 | h0
    · have h1 : L x = 1 := le_antisymm (edgeLevel_le_one a b x)
        (not_lt.1 fun hl => hne x hl h0)
      simp [h0, h1, innerRadius]
    · have hr : 0 < ‖sliceVector x‖ := norm_pos_iff.2 h0
      have h8 : 0 ≤ ‖sliceVector x‖⁻¹ - 1 / 8 := by
        rw [sub_nonneg, ← one_div]
        exact one_div_le_one_div_of_le hr (hbound x hx).le
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
      rw [innerRadius]
      field_simp
  have hlt : ∀ x ∈ S, μ < L x → ‖f x‖ < 1 - η := fun x hx h => by
    rw [hhi x hx h, innerRadius]
    obtain ⟨hA0, hA1⟩ := hA x h
    nlinarith [mul_pos (sub_pos.2 hA1) (sub_pos.2 (hbound x hx))]
  -- the direction
  have hdir : ∀ x ∈ S, f x = ‖f x‖ • (‖sliceVector x‖⁻¹ • sliceComplex x) := fun x hx => by
    rcases le_or_gt (L x) μ with h | h
    · rw [(hlo x hx h).1, hf]
      simp [h, hf₁]
    · rw [hhi x hx h, hf]
      simp only [if_neg h.not_ge, hf₂, innerRadius, smul_smul]
      rcases eq_or_ne (sliceComplex x) 0 with h0 | h0
      · simp [h0]
      · have hr : ‖sliceVector x‖ ≠ 0 := norm_sliceComplex x ▸ norm_ne_zero_iff.2 h0
        congr 1
        field_simp
  refine ⟨fun x => (f x, 4 * x 2 / d), ?_, ?_, ?_, ?_, fun x hx h => hlt x hx h⟩
  · -- continuity
    have hLc : Continuous L := (contDiff_edgeLevel ha ha' hb hb').continuous
    have hvc := contDiff_sliceVector.continuous.norm
    refine ContinuousOn.prodMk ?_ (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.if ?_ ?_ ?_
    · intro x hx
      have he : L x = μ := frontier_le_subset_eq hLc continuous_const hx.2
      simp only [hf₁, hf₂, he, smul_smul, div_self h1μ.ne', mul_div_assoc, div_self hμ.1.ne']
      congr 1
      ring
    · refine ((continuous_const.sub ((continuous_const.mul hLc).div_const μ)).continuousOn).smul
        ((hvc.continuousOn.inv₀ fun x hx => ?_).smul continuous_sliceComplex.continuousOn)
      rw [(isClosed_le hLc continuous_const).closure_eq] at hx
      exact norm_ne_zero_iff.2 (hne x (by linarith [show L x ≤ μ from hx.2]))
    · refine ContinuousOn.mono ?_ inter_subset_left
      intro x hx
      rcases eq_or_ne (sliceVector x) 0 with h0 | h0
      · have hU : ∀ᶠ y in 𝓝 x, L y = 1 := by
          have hx0 : x 0 = 0 := by
            simpa [sliceVector_apply] using congrArg (fun v : E2 => v 0) h0
          have hx1 : x 1 - 5 / 2 = 0 := by
            simpa [sliceVector_apply] using congrArg (fun v : E2 => v 1) h0
          have h₀ : ∀ᶠ y in 𝓝 x, |y 0| < 3 :=
            ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs.tendsto x).eventually
              (eventually_lt_nhds (by simp [hx0]))
          have h₁ : ∀ᶠ y in 𝓝 x, y 1 ∈ Ioo (2 : ℝ) 3 :=
            ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous.tendsto x).eventually
              (Ioo_mem_nhds (show (2 : ℝ) < x 1 by linarith) (show x 1 < 3 by linarith))
          filter_upwards [h₀, h₁] with y hy₀ hy₁
          exact edgeLevel_eq_one ha ha' hb hb' hy₀.le (Ioo_subset_Icc_self hy₁)
        refine ((continuous_sliceComplex.const_smul ((1 - η) * (1 / 8))).continuousAt.congr
          ?_).continuousWithinAt
        filter_upwards [hU] with y hy
        simp [hf₂, hy]
      · exact ((continuousAt_const.mul (((continuousAt_const.sub hLc.continuousAt).div_const
          (1 - μ)).mul ((hvc.continuousAt.inv₀ (norm_ne_zero_iff.2 h0)).sub continuousAt_const)
            |>.add continuousAt_const)).smul
          continuous_sliceComplex.continuousAt).continuousWithinAt
  · -- injectivity
    intro x hx y hy h
    wlog hle : ‖sliceVector x‖ ≤ ‖sliceVector y‖ generalizing x y
    · exact (this hy hx h.symm (le_of_not_ge hle)).symm
    obtain ⟨hfe, h2⟩ := Prod.ext_iff.1 h
    simp only at hfe h2
    have h2 : x 2 = y 2 := by
      field_simp [hd.1.ne'] at h2
      linarith
    -- it is enough that the slice vectors agree
    suffices hv : sliceVector x = sliceVector y by
      have e0 : x 0 = y 0 := by
        simpa [sliceVector_apply] using congrArg (fun v : E2 => v 0) hv
      have e1 : x 1 = y 1 := by
        simpa [sliceVector_apply] using congrArg (fun v : E2 => v 1) hv
      ext i
      fin_cases i <;> assumption
    rcases eq_or_ne (sliceVector y) 0 with hy0 | hy0
    · rw [hy0, norm_zero] at hle
      rw [hy0, norm_le_zero_iff.1 hle]
    have hry := norm_pos_iff.2 hy0
    have hfy : 0 < ‖f y‖ := by
      rcases le_or_gt (L y) μ with h' | h'
      · linarith [(hlo y hy h').2]
      · rw [hhi y hy h', innerRadius]
        obtain ⟨hA0, hA1⟩ := hA y h'
        have : 0 < (1 - (1 - L y) / (1 - μ)) * (‖sliceVector y‖ / 8) :=
          mul_pos (by linarith) (by linarith)
        exact mul_pos (by linarith) (by nlinarith)
    set s := ‖sliceVector x‖ / ‖sliceVector y‖ with hs
    have hvc : sliceComplex x = s • sliceComplex y := by
      have e := hdir x hx
      rw [hfe, hdir y hy] at e
      simp only [norm_smul, norm_norm, norm_inv, norm_sliceComplex,
        inv_mul_cancel₀ hry.ne', mul_one] at e
      have hxy := smul_right_injective ℂ hfy.ne' e
      rcases eq_or_ne (sliceVector x) 0 with hx0 | hx0
      · have : sliceComplex x = 0 := norm_eq_zero.1 (by rw [norm_sliceComplex, hx0, norm_zero])
        rw [this, hs, hx0, norm_zero, zero_div, zero_smul]
      · rw [hs, div_eq_mul_inv, mul_smul, hxy, smul_inv_smul₀ (norm_ne_zero_iff.2 hx0)]
    have hv : sliceVector x = s • sliceVector y := by
      ext i
      fin_cases i
      · simpa [sliceComplex] using congrArg Complex.re hvc
      · simpa [sliceComplex] using congrArg Complex.im hvc
    have hpt : edgeMiddle (y 2) + s • edgeRadial y = x := by
      have e0 : x 0 = s * y 0 := by
        simpa [sliceVector_apply] using congrArg (fun v : E2 => v 0) hv
      have e1 : x 1 - 5 / 2 = s * (y 1 - 5 / 2) := by
        simpa [sliceVector_apply] using congrArg (fun v : E2 => v 1) hv
      obtain ⟨g0, g1, g2⟩ := segment_edgeMiddle_apply y s
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, g0, g1, g2] <;>
        linarith
    have hs01 : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (norm_nonneg _) hry.le, (div_le_one hry).2 hle⟩
    have hL : L y ≤ L x := by
      have := antitoneOn_edgeLevel ha ha' hb hb' (hdom y hy) hs01
        (right_mem_Icc.2 zero_le_one) hs01.2
      simp only [hpt] at this
      rw [one_smul, edgeRadial, add_sub_cancel] at this
      exact this
    rw [hv]
    rcases eq_or_lt_of_le hL with hLeq | hLlt
    · rcases (edgeLevel_le_one a b y).lt_or_eq with h1 | h1
      · rw [eq_of_edgeLevel_eq ha ha' hb hb' (hdom y hy) hs01 (by rw [hpt]; exact hLeq.symm) h1,
          one_smul]
      · have hμy : μ < L y := hμ.2.trans_eq h1.symm
        have e := congrArg norm hfe
        rw [hhi x hx (hμy.trans_le hL), hhi y hy hμy, ← hLeq] at e
        have e' := mul_left_cancel₀ (by linarith : (1 - η) ≠ 0) e
        simp only [innerRadius, show L y = 1 from h1, sub_self, zero_div, zero_mul, zero_add] at e'
        rw [hs, show ‖sliceVector x‖ = ‖sliceVector y‖ by linarith, div_self hry.ne', one_smul]
    · exfalso
      have e := congrArg norm hfe
      rcases le_or_gt (L x) μ with hxμ | hxμ
      · rw [(hlo x hx hxμ).1, (hlo y hy (hL.trans hxμ)).1] at e
        field_simp [hμ.1.ne'] at e
        nlinarith
      rcases le_or_gt (L y) μ with hyμ | hyμ
      · linarith [hlt x hx hxμ, (hlo y hy hyμ).2]
      rw [hhi x hx hxμ, hhi y hy hyμ] at e
      have e' := mul_left_cancel₀ (by linarith : (1 - η) ≠ 0) e
      simp only [innerRadius] at e'
      have hAlt : (1 - L x) / (1 - μ) < (1 - L y) / (1 - μ) :=
        (div_lt_div_iff_of_pos_right h1μ).2 (by linarith)
      nlinarith [mul_pos (sub_pos.2 hAlt) (sub_pos.2 (hbound x hx)),
        mul_nonneg (sub_nonneg.2 (hA y hyμ).2.le) (sub_nonneg.2 hle)]
  · intro x hx
    refine ⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 ?_⟩
    · rcases le_or_gt (L x) μ with h | h
      · rw [(hlo x hx h).1]
        have : 0 ≤ η * L x / μ := div_nonneg (mul_nonneg hη.1.le hx.2.2.2) hμ.1.le
        linarith
      · linarith [hlt x hx h]
    · rw [abs_div, abs_mul, abs_of_pos hd.1, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_le_one hd.1]
      linarith [hx.2.2.1]
  · intro x hx h
    simp only [hf, hf₁, if_pos h]
    rfl

end Canon.Smoothing

end
