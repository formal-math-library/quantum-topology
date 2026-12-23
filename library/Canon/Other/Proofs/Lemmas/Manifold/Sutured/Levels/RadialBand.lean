import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.RadialIn
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# The band of a radial sheet at a middle level

Where the edge of a piece is radial in a window it meets each ray from the knot once, so along an
arc of it in a normal disc the angle is monotone, and the sheet and the sign of the sutures turn
one way. A middle level of the window holds such a disc with each of its points: from a rim circle
parallel to a filled suture it runs in the edge on the coherent side to the next rim circle, which
is parallel again, or to the filled suture.

Original argument: the band clause of the level position of the genus bound argument.

## Main results

* `Canon.Sutured.IsRadialIn.exists_band`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- Near a common zero of two functions, the first rising radially, the second has along the zeros
of the first the sign of the angle times that of the turn. -/
private theorem eventually_pos_mul_im {H f : ℂ → ℝ} {w₀ : ℂ} {e : ℝ}
    (hH : 0 < fderiv ℝ H w₀ w₀) (hH0 : H w₀ = 0) (hf0 : f w₀ = 0)
    (hdet : 0 < e * (fderiv ℝ H w₀ w₀ * fderiv ℝ f w₀ (Complex.I * w₀) -
      fderiv ℝ H w₀ (Complex.I * w₀) * fderiv ℝ f w₀ w₀)) :
    ∀ᶠ w in 𝓝 w₀, H w = 0 → w ≠ w₀ → 0 < e * f w * (w / w₀).im := by
  set A := fderiv ℝ H w₀
  set B := fderiv ℝ f w₀
  set h := A w₀
  set k := A (Complex.I * w₀)
  set D := h * B (Complex.I * w₀) - k * B w₀
  have hw₀ : w₀ ≠ 0 := fun h0 => by simp [h, h0] at hH
  have hdH : DifferentiableAt ℝ H w₀ := by
    by_contra hd
    simp [h, A, fderiv_zero_of_not_differentiableAt hd] at hH
  have hdf : DifferentiableAt ℝ f w₀ := by
    by_contra hd
    simp [D, B, fderiv_zero_of_not_differentiableAt hd] at hdet
  set C : ℝ := 2 * ‖w₀‖ * (|k| / h + 1)
  set M : ℝ := (|B w₀| + h) * C * |e|
  have hC : 0 ≤ C := by positivity
  have hM : 0 ≤ M := by positivity
  obtain ⟨ε, hε, hεh, hεM⟩ : ∃ ε > 0, ε * ‖w₀‖ / h ≤ 1 / 2 ∧ ε * M < e * D := by
    refine ⟨min (h / (2 * ‖w₀‖)) (e * D / (M + 1)),
      lt_min (by positivity) (div_pos hdet (by linarith)), ?_, ?_⟩
    · calc _ ≤ h / (2 * ‖w₀‖) * ‖w₀‖ / h := by gcongr; exact min_le_left _ _
        _ = 1 / 2 := by field_simp [norm_ne_zero_iff.2 hw₀]
    · calc _ ≤ e * D / (M + 1) * M := by gcongr; exact min_le_right _ _
        _ < e * D := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  filter_upwards [(Asymptotics.isLittleO_iff.1 hdH.hasFDerivAt.isLittleO) hε,
    (Asymptotics.isLittleO_iff.1 hdf.hasFDerivAt.isLittleO) hε] with w h1 h2 hw0 hne
  rw [hw0, hH0, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at h1
  rw [hf0, sub_zero, Real.norm_eq_abs] at h2
  set v := w - w₀
  set x := (v / w₀).re
  set y := (v / w₀).im
  have hv : v = x • w₀ + y • (Complex.I * w₀) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ hw₀]
  have hy : (w / w₀).im = y := by
    simp [y, v, sub_div, div_self hw₀]
  have hA : A v = x * h + y * k := by
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hB : B v = x * B w₀ + y * B (Complex.I * w₀) := by
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hvC : ‖v‖ ≤ C * |y| := by
    have hx : |x| * h ≤ ε * ‖v‖ + |k| * |y| := by
      rw [← abs_of_pos hH, ← abs_mul, show x * h = A v - y * k by rw [hA]; ring]
      exact (abs_sub _ _).trans (by rw [abs_mul, mul_comm |y|]; linarith)
    have hvn : ‖v‖ ≤ (|x| + |y|) * ‖w₀‖ := by
      rw [hv]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      ring
    have : |x| ≤ ε / h * ‖v‖ + |k| / h * |y| := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hH]
      exact hx
    have h3 : ε / h * ‖w₀‖ * ‖v‖ ≤ 1 / 2 * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
      rwa [div_mul_eq_mul_div]
    nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg w₀)]
  have hy0 : 0 < |y| := by
    refine lt_of_not_ge fun hle => hne ?_
    have : ‖v‖ ≤ 0 := hvC.trans (mul_nonpos_of_nonneg_of_nonpos hC hle)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  rw [hy]
  have key : h * f w = D * y + (B w₀ * A v + h * (f w - B v)) := by
    rw [hA, hB]; ring
  have hR : |B w₀ * A v + h * (f w - B v)| ≤ (|B w₀| + h) * (ε * ‖v‖) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hH, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 hH.le)
  have hR' : |e * y * (B w₀ * A v + h * (f w - B v))| ≤ ε * M * |y| ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |e| * |y| * |B w₀ * A v + h * (f w - B v)|
        ≤ |e| * |y| * ((|B w₀| + h) * (ε * (C * |y|))) := by
          gcongr
          exact hR.trans (by gcongr)
      _ = ε * M * |y| ^ 2 := by simp only [M]; ring
  refine pos_of_mul_pos_right (a := h) ?_ hH.le
  rw [show h * (e * f w * y) = e * D * |y| ^ 2 + e * y * (B w₀ * A v + h * (f w - B v)) by
    rw [sq_abs]; linear_combination e * y * key]
  nlinarith [neg_le_of_abs_le hR', mul_pos (sub_pos.2 hεM) (pow_pos hy0 2)]

/-- A path that meets each ray from the origin once turns one way. -/
private theorem exists_turn {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ 0)
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      c s / (‖c s‖ : ℂ) = c t / (‖c t‖ : ℂ) → s = t) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝[Icc 0 1] t₀,
      t ≠ t₀ → 0 < σ * (t - t₀) * (c t / c t₀).im := by
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, (‖c t‖ : ℂ) ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t ht))
  let γ : C(unitInterval, Circle) := ⟨fun t => ⟨c t / (‖c t‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 (hne t t.2))])⟩, by
    refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun t : unitInterval => hn (t : ℝ) t.2) _
    · exact hc.comp_continuous continuous_subtype_val fun t => t.2
    · exact Complex.continuous_ofReal.comp
        (hc.comp_continuous continuous_subtype_val fun t => t.2).norm⟩
  have h0 : γ 0 = Circle.exp (Complex.arg (γ 0 : ℂ)) := (Circle.exp_arg (γ 0)).symm
  set Γ := Circle.isCoveringMap_exp.liftPath γ _ h0
  have hΓ : ∀ t, Circle.exp (Γ t) = γ t := fun t => by
    simpa [Γ] using congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ _ h0) t
  set α : ℝ → ℝ := IccExtend zero_le_one Γ
  have hα : ∀ t, ∀ ht : t ∈ Icc (0 : ℝ) 1, Circle.exp (α t) = γ ⟨t, ht⟩ := fun t ht => by
    rw [← hΓ]; congr 1; exact IccExtend_of_mem _ _ ht
  have hαc : Continuous α := Γ.continuous.Icc_extend'
  have hαi : InjOn α (Icc 0 1) := fun s hs t ht he => hray s hs t ht
    (congrArg Subtype.val ((hα s hs).symm.trans ((congrArg Circle.exp he).trans (hα t ht))))
  have hc' : ∀ t ∈ Icc (0 : ℝ) 1, c t = (‖c t‖ : ℂ) * Complex.exp (α t * Complex.I) := by
    intro t ht
    rw [← Circle.coe_exp, hα t ht]
    exact (mul_div_cancel₀ _ (hn t ht)).symm
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t →
      0 < σ * (t - s) * (α t - α s) := by
    rcases hαc.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hαi with h | h
    · refine ⟨1, one_ne_zero, fun s hs t ht hst => ?_⟩
      rcases lt_or_gt_of_ne hst with hl | hl
      · nlinarith [h hs ht hl]
      · nlinarith [h ht hs hl]
    · refine ⟨-1, by norm_num, fun s hs t ht hst => ?_⟩
      rcases lt_or_gt_of_ne hst with hl | hl
      · nlinarith [h hs ht hl]
      · nlinarith [h ht hs hl]
  refine ⟨σ, hσ0, fun t₀ h₀ => ?_⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] t₀, |α t - α t₀| < Real.pi :=
    nhdsWithin_le_nhds ((hαc.tendsto t₀).sub_const (α t₀) |>.abs.eventually_lt_const
      (by simpa using Real.pi_pos))
  filter_upwards [hev, self_mem_nhdsWithin] with t hlt ht hne'
  have him : (c t / c t₀).im = ‖c t‖ / ‖c t₀‖ * Real.sin (α t - α t₀) := by
    rw [hc' t ht, hc' t₀ h₀, mul_div_mul_comm, ← Complex.exp_sub, ← sub_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [him]
  have hpos : 0 < ‖c t‖ / ‖c t₀‖ :=
    div_pos (norm_pos_iff.2 (hne t ht)) (norm_pos_iff.2 (hne t₀ h₀))
  have hs := hσ t₀ h₀ t ht (Ne.symm hne')
  obtain ⟨hl, hu⟩ := abs_lt.1 hlt
  rcases lt_trichotomy (α t - α t₀) 0 with hd | hd | hd
  · have := Real.sin_neg_of_neg_of_neg_pi_lt hd hl
    have : σ * (t - t₀) < 0 := by nlinarith
    nlinarith [mul_neg_of_pos_of_neg hpos (Real.sin_neg_of_neg_of_neg_pi_lt hd hl)]
  · rw [hd, mul_zero] at hs
    exact absurd hs (lt_irrefl 0)
  · have : 0 < σ * (t - t₀) := by nlinarith
    exact mul_pos this (mul_pos hpos (Real.sin_pos_of_pos_of_lt_pi hd hu))

open ThinPosition in
/-- In a middle level, a point on a rim circle parallel to a filled suture is joined in the edge,
on the coherent side, to a filled suture or to the other side of the next such circle. -/
theorem IsRadialIn.exists_band {K : Knot} {W : Window K} {Q : Piece SphereThree}
    {φ : SphereThree → ℂ} {r : ℝ} (hr : r ∈ Icc W.bottom W.top) (hφ : Q.IsSheet φ)
    (hrad : IsRadialIn W Q φ) :
    ∀ x, Q.IsParallelToFilled φ x → levelHeight x = r → ∃ g : ℝ → SphereThree,
      ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Q.edge ∩ levelHeight ⁻¹' {r}) ∧ g 0 = x ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ Q.rim φ) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Q.sign (g t) * (φ (g t)).im < 0) ∧
      (g 1 ∈ Q.filled ∨ Q.IsParallelToFilled φ (g 1) ∧
        ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < Q.sign (g t) * (φ (g t)).im) := by
  obtain ⟨points, V, H, S, F, hV, hVtips, hpts, hfill, htube, hder, hrays, ⟨e, hS, hF⟩, hjoin⟩ :=
    hrad
  intro x hx hxr
  obtain ⟨θ, c, hcc, hci, hx0, hc1, hc⟩ := hjoin x hx
  have hemb := W.seifert.1.isOpenEmbedding
  have hedge1 : ∀ z, W.tube (z, c 1) ∈ Q.filled := fun z =>
    hfill.ge ⟨(z, c 1), ⟨mem_univ z, hc1⟩, rfl⟩
  have hH1 : H (c 1) = 0 :=
    (htube θ _ (hpts hc1)).1.symm.trans (Q.filled_subset (hedge1 θ)).1
  have hS1 : S (c 1) = 0 :=
    (htube θ _ (hpts hc1)).2.1.symm.trans (Q.filled_subset (hedge1 θ)).2
  have hcV : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ V ∧ H (c t) = 0 := fun t ht => by
    rcases ht.2.lt_or_eq with hl | rfl
    · exact ⟨(hc t ⟨ht.1, hl⟩).1, (hc t ⟨ht.1, hl⟩).2.1⟩
    · exact ⟨hpts hc1, hH1⟩
  -- the edge meets each ray once
  have honce : ∀ w ∈ V, H w = 0 → ∀ s ∈ Ico (0 : ℝ) 1, s • w ∈ V → H (s • w) ≠ 0 := by
    intro w hw hw0 s hs hsV h0
    rcases hrays θ w hw s hs with h | ⟨-, -, h⟩
    · exact h ((htube θ _ hsV).1.trans h0).ge
    · linarith
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ 0 := fun t ht =>
    (W.norm_tips _ (hVtips (hcV t ht).1)).1
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖c s‖ ≤ ‖c t‖ →
      c s / (‖c s‖ : ℂ) = c t / (‖c t‖ : ℂ) → s = t := by
    intro s hs t ht hl he
    have hnt : (0 : ℝ) < ‖c t‖ := norm_pos_iff.2 (hne t ht)
    have hst : c s = (‖c s‖ / ‖c t‖) • c t := by
      rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, mul_div_assoc, ← he,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne s hs)))]
    rcases hl.lt_or_eq with hl | hl
    · exact absurd (hst ▸ (hcV s hs).2) (honce _ (hcV t ht).1 (hcV t ht).2 _
        ⟨by positivity, (div_lt_one hnt).2 hl⟩ (hst ▸ (hcV s hs).1))
    · refine hci hs ht ?_
      rw [hst, hl, div_self hnt.ne', one_smul]
  obtain ⟨σ, hσ0, hσ⟩ := exists_turn hcc hne fun s hs t ht he =>
    (le_total ‖c s‖ ‖c t‖).elim (fun h => hle s hs t ht h he)
      fun h => (hle t ht s hs h he.symm).symm
  -- along the arc a function that turns with `e` changes sign with `e * σ`
  have hflip : ∀ (f : ℂ → ℝ), ∀ t₀ ∈ Icc (0 : ℝ) 1,
      (∀ᶠ w in 𝓝 (c t₀), H w = 0 → w ≠ c t₀ → 0 < e * f w * (w / c t₀).im) →
      ∀ᶠ t in 𝓝[Icc 0 1] t₀, t ≠ t₀ → 0 < e * σ * (t - t₀) * f (c t) := by
    intro f t₀ h₀ hev
    filter_upwards [hσ t₀ h₀, (hcc t₀ h₀).eventually hev, self_mem_nhdsWithin] with t h1 h2 ht hne'
    have h := mul_pos (h1 hne') (h2 (hcV t ht).2 fun h => hne' (hci ht h₀ h))
    refine pos_of_mul_pos_left ?_ (sq_nonneg (c t / c t₀).im)
    rw [show e * σ * (t - t₀) * f (c t) * (c t / c t₀).im ^ 2 =
      σ * (t - t₀) * (c t / c t₀).im * (e * f (c t) * (c t / c t₀).im) by ring]
    exact h
  have hzero : ∀ w ∈ V, H w = 0 → F w = 1 →
      ∀ᶠ w' in 𝓝 w, H w' = 0 → w' ≠ w → 0 < e * (F w').im * (w' / w).im := by
    intro w hw hH0 hF1
    have hd : DifferentiableAt ℝ F w := by
      by_contra hd
      simpa [fderiv_zero_of_not_differentiableAt hd] using hF w hw hH0 hF1
    have hG : fderiv ℝ (fun w => (F w).im) w = Complex.imCLM.comp (fderiv ℝ F w) :=
      (Complex.imCLM.hasFDerivAt.comp w hd.hasFDerivAt).fderiv
    refine eventually_pos_mul_im (f := fun w => (F w).im) (hder w hw).1 hH0 (by simp [hF1]) ?_
    rw [hG]
    simp only [ContinuousLinearMap.coe_comp, comp_apply, Complex.imCLM_apply, (hder w hw).2,
      Complex.zero_im, mul_zero, sub_zero]
    nlinarith [mul_pos (hF w hw hH0 hF1) (hder w hw).1]
  have hrim : ∀ z t, t ∈ Icc (0 : ℝ) 1 → (W.tube (z, c t) ∈ Q.rim φ ↔ F (c t) = 1) := fun z t ht =>
    ⟨fun h => (htube z _ (hcV t ht).1).2.2.symm.trans h.2,
      fun h => ⟨(htube z _ (hcV t ht).1).1.trans (hcV t ht).2,
        (htube z _ (hcV t ht).1).2.2.trans h⟩⟩
  have hF0 : F (c 0) = 1 := (hrim θ 0 (left_mem_Icc.2 zero_le_one)).1 (hx0 ▸ hx.1)
  have hS' : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), t ≠ 1 → 0 < e * σ * (t - 1) * S (c t) :=
    hflip S 1 (right_mem_Icc.2 zero_le_one)
      (eventually_pos_mul_im (hder _ (hpts hc1)).1 hH1 hS1 (hS _ hc1))
  -- the sign of the sutures keeps one sign before the filled suture
  have hcT : ∀ z, ContinuousOn (fun t => W.tube (z, c t)) (Icc 0 1) := fun z =>
    W.contMDiff_tube.continuous.comp_continuousOn (continuousOn_const.prodMk hcc)
  have hSc : ContinuousOn (fun t => e * σ * S (c t)) (Icc 0 1) :=
    continuousOn_const.mul ((Q.contMDiff_sign.continuous.comp_continuousOn (hcT θ)).congr
      fun t ht => (htube θ _ (hcV t ht).1).2.1.symm)
  have hSneg : ∀ t ∈ Ico (0 : ℝ) 1, e * σ * S (c t) < 0 := by
    intro t ht
    obtain ⟨u, hu, htu, hu1⟩ :
        ∃ u, e * σ * S (c u) < 0 ∧ t < u ∧ u < 1 := by
      have h := (eventually_nhdsWithin_iff.1 hS').filter_mono (nhdsWithin_le_nhds (s := Iio 1))
      obtain ⟨u, ⟨h1, hu1⟩, htu⟩ := ((h.and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (eventually_gt_nhds ht.2))).exists
      have := h1 ⟨ht.1.trans htu.le, le_of_lt hu1⟩ hu1.ne
      exact ⟨u, by nlinarith [hu1], htu, hu1⟩
    by_contra hn
    obtain ⟨v, hv, h0⟩ := intermediate_value_Icc' htu.le
      (hSc.mono (Icc_subset_Icc ht.1 hu1.le)) ⟨hu.le, not_lt.1 hn⟩
    have hes : e * σ ≠ 0 := fun h => by simp [h] at hu
    exact (hc v ⟨ht.1.trans hv.1, hv.2.trans_lt hu1⟩).2.2 ((mul_eq_zero.1 h0).resolve_left hes)
  have hside : ∀ t ∈ Ico (0 : ℝ) 1, ∀ d : ℝ, d ≠ 0 →
      0 < e * σ * d * (F (c t)).im → S (c t) * (F (c t)).im * d < 0 := by
    intro t ht d _ hd
    have h : (e * σ) ^ 2 * (S (c t) * (F (c t)).im * d) < 0 := by
      rw [show (e * σ) ^ 2 * (S (c t) * (F (c t)).im * d) =
        e * σ * S (c t) * (e * σ * d * (F (c t)).im) by ring]
      exact mul_neg_of_neg_of_pos (hSneg t ht) hd
    nlinarith [sq_nonneg (e * σ)]
  -- the first rim point after the start
  obtain ⟨δ, hδ, hδ1, hbefore⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ t ∈ Ioo (0 : ℝ) δ,
      F (c t) ≠ 1 ∧ S (c t) * (F (c t)).im < 0 := by
    have h0 := hflip (fun w => (F w).im) 0 (left_mem_Icc.2 zero_le_one)
      (hzero _ (hcV 0 (left_mem_Icc.2 zero_le_one)).1 (hcV 0 (left_mem_Icc.2 zero_le_one)).2 hF0)
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun t ht => ?_⟩
    have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
    have h := hsub (y := t) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
                                exact ht.2.trans_le (min_le_left _ _)) ⟨ht.1.le, ht1.le⟩ ht.1.ne'
    rw [sub_zero] at h
    have := hside t ⟨ht.1.le, ht1⟩ t ht.1.ne' h
    exact ⟨fun hF1 => by simp [hF1] at h, by nlinarith [ht.1]⟩
  have hclosed : IsClosed (Icc δ 1 ∩ (fun t => φ (W.tube (θ, c t))) ⁻¹' {1}) :=
    ((hφ.contMDiff.continuous.comp_continuousOn (hcT θ)).mono
      (Icc_subset_Icc hδ.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨t₁, ht₁, hmin⟩ := ((isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).union
    (isCompact_singleton (x := (1 : ℝ)))).exists_isLeast
      ⟨1, mem_union_right _ rfl⟩
  have ht₁I : t₁ ∈ Icc δ 1 := ht₁.elim And.left fun h => by rw [h]; exact ⟨hδ1, le_rfl⟩
  have ht₁0 : 0 < t₁ := hδ.trans_le ht₁I.1
  have hfree : ∀ t ∈ Ioo (0 : ℝ) t₁, F (c t) ≠ 1 := fun t ht => by
    rcases lt_or_ge t δ with h | h
    · exact (hbefore t ⟨ht.1, h⟩).1
    · exact fun hF1 => ht.2.not_ge (hmin (.inl ⟨⟨h, ht.2.le.trans ht₁I.2⟩,
        (htube θ _ (hcV t ⟨ht.1.le, ht.2.le.trans ht₁I.2⟩).1).2.2.trans hF1⟩))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t₁ * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ht₁0.le ht.1, mul_le_one₀ ht₁I.2 ht.1 ht.2⟩
  refine ⟨fun t => W.tube (θ, c (t₁ * t)), (hcT θ).comp (by fun_prop) hmem,
    fun t ht => ⟨(htube θ _ (hcV _ (hmem t ht)).1).1.trans (hcV _ (hmem t ht)).2, ?_⟩,
    by simp [← hx0], fun t ht hrimt => ?_, ?_, ?_⟩
  · have hn : ∀ u ∈ Icc (0 : ℝ) 1, ‖c u‖ ≤ 1 := fun u hu =>
      (W.norm_tips _ (hVtips (hcV u hu).1)).2.le
    have hcore : levelHeight (W.tube (θ, 0)) = r := by
      rw [← hxr, hx0]
      exact (W.straight.straight θ _ (hn 0 (left_mem_Icc.2 zero_le_one))
        (.inl (show levelHeight (W.tube (θ, c 0)) ∈ _ by rw [← hx0, hxr]; exact hr))).symm
    exact (W.straight.straight θ _ (hn _ (hmem t ht))
      (.inr (show levelHeight (W.tube (θ, 0)) ∈ _ by rw [hcore]; exact hr))).trans hcore
  · exact hfree (t₁ * t) ⟨mul_pos ht₁0 ht.1, mul_lt_of_lt_one_right ht₁0 ht.2⟩
      ((hrim θ _ (hmem t ⟨ht.1.le, ht.2.le⟩)).1 hrimt)
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hδ ht₁0), Ioo_mem_nhdsGT one_pos] with t ht ht'
    have h := hbefore (t₁ * t) ⟨mul_pos ht₁0 ht.1, by
      rw [mul_comm]; exact (lt_div_iff₀ ht₁0).1 ht.2⟩
    have hm := hcV _ (hmem t ⟨ht'.1.le, ht'.2.le⟩)
    rw [(htube θ _ hm.1).2.1, (htube θ _ hm.1).2.2]
    exact h.2
  simp only [mul_one]
  rcases ht₁I.2.lt_or_eq with hlt | heq
  swap
  · exact .inl (heq ▸ hedge1 θ)
  have hw := hcV t₁ ⟨ht₁0.le, ht₁I.2⟩
  have hF1 : F (c t₁) = 1 := by
    rcases ht₁ with h | h
    · exact (htube θ _ hw.1).2.2.symm.trans h.2
    · exact absurd h hlt.ne
  refine .inr ⟨⟨(hrim θ _ ⟨ht₁0.le, ht₁I.2⟩).2 hF1,
    fun p => W.tube (p.1, c (t₁ + (1 - t₁) * p.2)), ?_⟩, ?_⟩
  · have hseg : ∀ s ∈ Icc (0 : ℝ) 1, t₁ + (1 - t₁) * s ∈ Icc t₁ 1 := fun s hs =>
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hseg' : ∀ s ∈ Icc (0 : ℝ) 1, t₁ + (1 - t₁) * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      Icc_subset_Icc ht₁0.le le_rfl (hseg s hs)
    refine ⟨W.contMDiff_tube.continuous.comp_continuousOn (continuousOn_fst.prodMk
        (hcc.comp (by fun_prop) fun p hp => hseg' _ hp.2)), ?_, fun p hp =>
        (htube _ _ (hcV _ (hseg' _ hp.2)).1).1.trans (hcV _ (hseg' _ hp.2)).2, ?_,
      fun z => by simpa using hedge1 z, fun z s hs => ?_⟩
    · rintro ⟨z, s⟩ ⟨-, hs⟩ ⟨z', s'⟩ ⟨-, hs'⟩ he
      obtain ⟨rfl, hee⟩ := Prod.ext_iff.1 (hemb.injective he)
      have := hci (hseg' s hs) (hseg' s' hs') hee
      exact Prod.ext rfl (mul_left_cancel₀ (sub_pos.2 hlt).ne' (add_left_cancel this))
    · -- the circle is a component of the rim
      obtain ⟨U, hU, hUo, hwU⟩ := _root_.eventually_nhds_iff.1
        ((hzero _ hw.1 hw.2 hF1).and (hV.eventually_mem hw.1))
      set circ := W.tube '' (univ ×ˢ {c t₁})
      have hcirc : (fun p : Circle × ℝ => W.tube (p.1, c (t₁ + (1 - t₁) * p.2))) ''
          (univ ×ˢ {0}) = circ := by
        ext y
        simp [circ]
      rw [hcirc]
      have hcsub : circ ⊆ Q.rim φ := by
        rintro _ ⟨⟨z, w⟩, ⟨-, rfl : w = c t₁⟩, rfl⟩
        exact (hrim z t₁ ⟨ht₁0.le, ht₁I.2⟩).2 hF1
      have hconn : IsPreconnected circ :=
        (isPreconnected_univ.prod isPreconnected_singleton).image _
          W.contMDiff_tube.continuous.continuousOn
      refine (hconn.subset_connectedComponentIn (x := W.tube (θ, c t₁))
        ⟨(θ, c t₁), ⟨mem_univ θ, rfl⟩, rfl⟩ hcsub).antisymm fun y hy => ?_
      have hO : IsOpen (W.tube '' (univ ×ˢ U)) := hemb.isOpenMap _ (isOpen_univ.prod hUo)
      have hK : IsClosed circ := ((isCompact_univ.prod isCompact_singleton).image
        W.contMDiff_tube.continuous).isClosed
      have hsep : ∀ y ∈ Q.rim φ, y ∈ W.tube '' (univ ×ˢ U) → y ∈ circ := by
        rintro _ hyr ⟨⟨z, w⟩, ⟨-, hwU'⟩, rfl⟩
        obtain ⟨h1, h2⟩ := hU w hwU'
        refine ⟨(z, w), ⟨mem_univ z, by_contra fun hne' => ?_⟩, rfl⟩
        have h := h1 ((htube z w h2).1.symm.trans hyr.1) hne'
        rw [(htube z w h2).2.2.symm.trans hyr.2] at h
        simp at h
      by_contra hyc
      obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_connectedComponentIn _ _ hO hK.isOpen_compl
        (fun u _ => (em (u ∈ circ)).imp (fun h => image_mono
          (prod_mono subset_rfl (singleton_subset_iff.2 hwU)) h) id)
        ⟨_, mem_connectedComponentIn ((hrim θ _ ⟨ht₁0.le, ht₁I.2⟩).2 hF1),
          ⟨_, ⟨mem_univ θ, hwU⟩, rfl⟩⟩ ⟨y, hy, hyc⟩
      exact hu2 (hsep u (connectedComponentIn_subset _ _ hu) hu1)
    · have h1 := hseg s ⟨hs.1, hs.2.le⟩
      have h2 : t₁ + (1 - t₁) * s < 1 := by nlinarith [hs.2]
      rw [(htube z _ (hcV _ ⟨ht₁0.le.trans h1.1, h2.le⟩).1).2.1]
      exact (hc _ ⟨ht₁0.le.trans h1.1, h2⟩).2.2
  · have h := eventually_nhdsWithin_iff.1 (hflip (fun w => (F w).im) t₁ ⟨ht₁0.le, ht₁I.2⟩
      (hzero _ hw.1 hw.2 hF1))
    have hlim : Tendsto (fun t : ℝ => t₁ * t) (𝓝[<] 1) (𝓝 t₁) := by
      simpa using (tendsto_const_nhds (x := t₁)).mul
        ((tendsto_id (x := 𝓝 (1 : ℝ))).mono_left nhdsWithin_le_nhds)
    filter_upwards [hlim.eventually h, Ioo_mem_nhdsLT one_pos] with t h' ht
    have hlt' : t₁ * t < t₁ := mul_lt_of_lt_one_right ht₁0 ht.2
    have hI := hmem t ⟨ht.1.le, ht.2.le⟩
    have := hside _ ⟨hI.1, hlt'.trans hlt⟩ _ (sub_ne_zero.2 hlt'.ne) (h' hI hlt'.ne)
    rw [(htube θ _ (hcV _ hI).1).2.1, (htube θ _ (hcV _ hI).1).2.2]
    nlinarith

end Canon.Sutured

end
