/-
Nearly holomorphic functions on a part of a cylinder which continue to its ends.
-/
import Canon.Lemmas.Analysis.HalfCylinder
import Canon.Lemmas.SeibergWitten.PlaneVortex.Parity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Nearly holomorphic functions on the whole cylinder

A holomorphic function on the cylinder which turns with the fibres is a sum of exponential
functions. It vanishes if each of them grows faster than the function at one of the two ends. So
nearly holomorphic functions on a part of the cylinder are small if they can be continued to the two
ends with small growth.

## Main definitions

* `SeibergWitten.VortexEnd.Turns`: bounds for a function which turns with the fibres.

## Main results

* `SeibergWitten.VortexEnd.exists_norm_le_of_ends`: functions which can be continued are small.
-/

open Complex Filter Metric Set StableMappingClass.Moduli Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ w w' μ V W V' W' : ℝ} {c c' b : ℂ} {f : ℂ → ℂ}

/-- Absorbing half of a bounded quantity. -/
theorem le_two_mul_of_forall {ι : Type*} {F : ι → ℝ} {K : ℝ} (hF : BddAbove (range F))
    (h : ∀ N, (∀ i, F i ≤ N) → ∀ i, F i ≤ N / 2 + K) (i : ι) : F i ≤ 2 * K := by
  have : Nonempty ι := ⟨i⟩
  linarith [ciSup_le (h (⨆ i, F i) (le_ciSup hF)), le_ciSup hF i]

/-- Half of `exists_norm_le_of_weights`. -/
private theorem exists_norm_le_half (hτ : 0 < τ) (hw : 0 ≤ w) (hw' : 0 ≤ w') (hμ : 0 < μ)
    (h : ∀ ν : ℝ, exp (ν * τ * I) = exp (φ * I) → μ ≤ ν ∨ ν ≤ -(w + μ)) :
    ∃ C, 0 ≤ C ∧ ∀ L, 1 ≤ L → ∃ K, ∀ {κ N : ℝ} {f : ℂ → ℂ}, ContDiff ℝ 1 f →
      (∀ b, f (b + τ * I) = exp (-(φ * I)) * f b) →
      (∀ b, ‖wirtingerBar f b‖ ≤ κ * (Real.exp (w * b.re) + Real.exp (-(w' * b.re)))) →
      (∃ B, ∀ b, ‖f b‖ ≤ B * (Real.exp (w * b.re) + Real.exp (-(w' * b.re)))) →
      (∀ b, |b.re| ≤ L → ‖f b‖ ≤ N) → ∀ b, 0 ≤ b.re → b.re ≤ L →
        ‖f b‖ ≤ C * Real.exp (-(μ * L)) * N + K * κ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_of_weight (φ := φ) hτ hw hμ hμ h
  refine ⟨C, hC0, fun L hL => ⟨C * ((1 + Real.exp ((w + w') * L)) * Real.exp (w * L)),
    fun {κ N f} hf hper hκ ⟨B, hB⟩ hN b hb hb' => ?_⟩⟩
  have h1 {x : ℝ} (hx : -L < x) : Real.exp (w * x) + Real.exp (-(w' * x)) ≤
      (1 + Real.exp ((w + w') * L)) * Real.exp (w * x) := by
    rw [add_mul, one_mul, ← Real.exp_add]
    refine add_le_add le_rfl (Real.exp_le_exp.2 ?_)
    nlinarith
  have h0 {a x : ℝ} {z : ℂ} (h : ‖z‖ ≤ a * (Real.exp (w * x) + Real.exp (-(w' * x)))) : 0 ≤ a :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (by positivity)
  have hκ0 := h0 (hκ 0)
  have hB0 := h0 (hB 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simpa using zero_le_one.trans hL))
  have h2 := hC (S := -L) (δ := N) (η := κ * (1 + Real.exp ((w + w') * L))) hf.contDiffOn
    (fun b _ => hper b) (fun b hb => (hκ b).trans ((mul_le_mul_of_nonneg_left (h1 hb) hκ0).trans_eq
      (mul_assoc _ _ _).symm)) ⟨B * (1 + Real.exp ((w + w') * L)), fun b hb => (hB b).trans
        ((mul_le_mul_of_nonneg_left (h1 hb) hB0).trans_eq (mul_assoc _ _ _).symm)⟩
    (fun b hb hb' => hN b (abs_le.2 ⟨hb.le, by linarith⟩)) b (by linarith)
  have h3 : Real.exp (-(μ * (b.re - -L))) ≤ Real.exp (-(μ * L)) := Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp (w * b.re) ≤ Real.exp (w * L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hb' hw)
  refine h2.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h3 hN0)
    (mul_le_mul_of_nonneg_left h4 (by positivity))) hC0).trans_eq (by ring))

/-- **Nearly holomorphic functions on the cylinder** that turn are small, if no rate is possible
between their growths at the two ends. -/
private theorem exists_norm_le_of_weights (hτ : 0 < τ) (hw : 0 ≤ w) (hw' : 0 ≤ w') (hμ : 0 < μ)
    (h : ∀ ν : ℝ, exp (ν * τ * I) = exp (φ * I) → w' + μ ≤ ν ∨ ν ≤ -(w + μ)) (L : ℝ) :
    ∃ C, ∀ {κ : ℝ} {f : ℂ → ℂ}, ContDiff ℝ 1 f → (∀ b, f (b + τ * I) = exp (-(φ * I)) * f b) →
      (∀ b, ‖wirtingerBar f b‖ ≤ κ * (Real.exp (w * b.re) + Real.exp (-(w' * b.re)))) →
      (∃ B, ∀ b, ‖f b‖ ≤ B * (Real.exp (w * b.re) + Real.exp (-(w' * b.re)))) →
        ∀ b, |b.re| ≤ L → ‖f b‖ ≤ C * κ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_half (φ := φ) hτ hw hw' hμ fun ν hν =>
    (h ν hν).imp_left fun h => by linarith
  obtain ⟨C', hC0', hC'⟩ := exists_norm_le_half (φ := -φ) hτ hw' hw hμ fun ν hν => by
    have h1 := h (-ν) (by
      rw [ofReal_neg, neg_mul, neg_mul, exp_neg, hν, ← exp_neg, ofReal_neg, neg_mul, neg_neg])
    exact h1.symm.imp (fun h => by linarith) fun h => by linarith
  -- the length `M`
  have h1 : Tendsto (fun M => (C + C') * Real.exp (-(μ * M))) atTop (𝓝 ((C + C') * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)).const_mul _
  rw [mul_zero] at h1
  obtain ⟨M, hM, hM1, hML⟩ := ((h1.eventually_lt_const (half_pos one_pos)).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop L))).exists
  obtain ⟨K, hK⟩ := hC M hM1
  obtain ⟨K', hK'⟩ := hC' M hM1
  refine ⟨2 * (|K| + |K'|), fun {κ f} hf hper hκ ⟨B, hB⟩ b hb => ?_⟩
  have hκ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hκ 0)) (by positivity)
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB 0)) (by positivity)
  rw [mul_assoc]
  refine le_two_mul_of_forall (ι := {b : ℂ // |b.re| ≤ M}) (F := fun b => ‖f b‖)
    ⟨B * (Real.exp (w * M) + Real.exp (w' * M)), ?_⟩ (fun N hN b => ?_) ⟨b, hb.trans hML⟩
  · rintro _ ⟨b, rfl⟩
    have h2 := abs_le.1 b.2
    refine (hB b).trans (mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.2 ?_)
      (Real.exp_le_exp.2 ?_)) hB0) <;> nlinarith
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN b)
  have h2 : (C + C') * Real.exp (-(μ * M)) * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right hM.le hN0
  have h3 := abs_le.1 b.2
  have h4 : 0 ≤ C * Real.exp (-(μ * M)) * N := by positivity
  have h4' : 0 ≤ C' * Real.exp (-(μ * M)) * N := by positivity
  have h5 : 0 ≤ |K| * κ := by positivity
  have h5' : 0 ≤ |K'| * κ := by positivity
  rcases le_total 0 (b : ℂ).re with h6 | h6
  · refine (hK hf hper hκ ⟨B, hB⟩ (fun b hb => hN ⟨b, hb⟩) b h6 h3.2).trans ?_
    linarith [mul_le_mul_of_nonneg_right (le_abs_self K) hκ0]
  · have h7 := hK' (f := fun b => f (-b)) (κ := κ) (N := N) (hf.comp contDiff_neg) (fun b => ?_)
      (fun b => ?_) ⟨B, fun b => ?_⟩ (fun b hb => hN ⟨-b, by simpa using hb⟩) (-b)
        (by simpa using h6) (by simpa using neg_le.1 h3.1)
    · rw [neg_neg] at h7
      linarith [mul_le_mul_of_nonneg_right (le_abs_self K') hκ0]
    · have h7 := hper (-(b + τ * I))
      rw [neg_add_rev, neg_add_cancel_comm] at h7
      rw [h7, ← mul_assoc, ← exp_add, ofReal_neg, neg_mul, neg_neg, add_neg_cancel, exp_zero,
        one_mul, neg_add_rev]
    · rw [(PlaneVortex.wirtinger_comp_neg f b).2, norm_neg]
      refine (hκ (-b)).trans_eq ?_
      simp [add_comm]
    · refine (hB (-b)).trans_eq ?_
      simp [add_comm]

/-- Cut-off functions along the cylinder. -/
private theorem exists_cutoff {u v : ℝ} (huv : u < v) : ∃ (β : ℂ → ℝ) (M : ℝ), 0 ≤ M ∧
    ContDiff ℝ 1 (fun b => (β b : ℂ)) ∧ ∀ b, (0 ≤ β b ∧ β b ≤ 1) ∧ (b.re ≤ u → β b = 1) ∧
      (v ≤ b.re → β b = 0) ∧ (∀ t : ℝ, β (b + t * I) = β b) ∧
        ‖wirtingerBar (fun b => (β b : ℂ)) b‖ ≤ M := by
  have h0 : 0 < v - u := sub_pos.2 huv
  set β : ℂ → ℝ := fun b => Real.smoothTransition ((v - b.re) / (v - u)) with hβ
  have hc : ContDiff ℝ 1 fun b => (β b : ℂ) := ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub reCLM.contDiff).div_const _))
  have h1 {b : ℂ} (hb : b.re ≤ u) : β b = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (sub_le_sub_left hb _))
  have h2 {b : ℂ} (hb : v ≤ b.re) : β b = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hb) h0.le)
  have h3 (b : ℂ) (t : ℝ) : β (b + t * I) = β b := by simp [hβ]
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := u) (b := v)).image
    continuous_ofReal).exists_bound_of_continuousOn ((continuousOn_wirtinger isOpen_univ
      hc.contDiffOn).2.mono (subset_univ _))
  refine ⟨β, max M 0, le_max_right _ _, hc, fun b => ⟨⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, h1, h2, h3 b, ?_⟩⟩
  have h4 {a : ℂ} (ha : (fun b => (β b : ℂ)) =ᶠ[𝓝 b] fun _ => a) :
      ‖wirtingerBar (fun b => (β b : ℂ)) b‖ ≤ max M 0 := by
    rw [(wirtinger_congr ha).2]
    simp [wirtingerBar]
  rcases lt_or_ge b.re u with h5 | h5
  · refine h4 (a := 1) ?_
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h5] with w hw
    rw [h1 (le_of_lt hw), ofReal_one]
  rcases lt_or_ge v b.re with h6 | h6
  · refine h4 (a := 0) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h6] with w hw
    rw [h2 (le_of_lt hw), ofReal_zero]
  · have h7 : wirtingerBar (fun b => (β b : ℂ)) b = wirtingerBar (fun b => (β b : ℂ)) b.re := by
      have h8 : (fun b => (β b : ℂ)) = fun w => (β (w + b.im * I) : ℂ) := by
        ext w
        rw [h3]
      conv_rhs => rw [h8]
      simp only [wirtingerBar, fderiv_comp_add_right (f := fun b => (β b : ℂ)), re_add_im]
    rw [h7]
    exact (hM _ ⟨b.re, ⟨h5, h6⟩, rfl⟩).trans (le_max_left _ _)

/-- At `b` the function `f` turns by the factor `c` along the period `i τ`, and `V` bounds its value
and `W` its antiholomorphic derivative. -/
structure Turns (τ : ℝ) (c : ℂ) (V W : ℝ) (f : ℂ → ℂ) (b : ℂ) : Prop where
  contDiffAt : ContDiffAt ℝ 1 f b
  apply_add : f (b + τ * I) = c * f b
  norm_le : ‖f b‖ ≤ V
  norm_wirtingerBar_le : ‖wirtingerBar f b‖ ≤ W

/-- **Gluing** functions on overlapping parts of the cylinder. -/
private theorem exists_glue {u T : ℝ} (huT : u < T) : ∃ M, 0 ≤ M ∧ ∀ {D : Set ℂ} {r g : ℂ → ℂ}
    {V W : ℂ → ℝ} {τ : ℝ} {c : ℂ}, (∀ b ∈ D, b.re < T → Turns τ c (V b) (W b) r b) →
      (∀ b ∈ D, u < b.re → Turns τ c (V b) (W b) g b ∧ (b.re < T → ‖r b - g b‖ ≤ W b)) →
        ∃ f : ℂ → ℂ, ∀ b ∈ D, Turns τ c (V b) ((1 + M) * W b) f b ∧
          (b.re < T → ‖r b - f b‖ ≤ W b) := by
  obtain ⟨v₀, hu, hv₀⟩ := exists_between huT
  obtain ⟨v₁, hv, hvT⟩ := exists_between hv₀
  obtain ⟨β, M, hM, hβ, h⟩ := exists_cutoff hv
  refine ⟨M, hM, fun {D r g V W τ c} hr hg => ⟨fun b => β b * r b + (1 - β b) * g b,
    fun b hb => ?_⟩⟩
  set f : ℂ → ℂ := fun b => β b * r b + (1 - β b) * g b with hf
  have hfr {w : ℂ} (hw : w.re ≤ v₀) : f w = r w := by simp [hf, (h w).2.1 hw]
  have hfg {w : ℂ} (hw : v₁ ≤ w.re) : f w = g w := by simp [hf, (h w).2.2.1 hw]
  have hre : (b + τ * I).re = b.re := by simp
  have hW {W : ℝ} {z : ℂ} (h : ‖z‖ ≤ W) : W ≤ (1 + M) * W :=
    le_mul_of_one_le_left ((norm_nonneg _).trans h) (le_add_of_nonneg_right hM)
  rcases lt_or_ge b.re v₀ with h1 | h1
  · have h2 := hr b hb (h1.trans hv₀)
    have h3 : f =ᶠ[𝓝 b] r := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h1] with w hw
      exact hfr (le_of_lt hw)
    refine ⟨⟨h2.contDiffAt.congr_of_eventuallyEq h3, ?_, ?_, ?_⟩, fun _ => ?_⟩
    · rw [hfr (hre.trans_le h1.le), hfr h1.le, h2.apply_add]
    · exact (congrArg norm (hfr h1.le)).trans_le h2.norm_le
    · rw [(wirtinger_congr h3).2]
      exact h2.norm_wirtingerBar_le.trans (hW h2.norm_wirtingerBar_le)
    · rw [hfr h1.le, sub_self, norm_zero]
      exact (norm_nonneg _).trans h2.norm_wirtingerBar_le
  obtain ⟨h2, h2'⟩ := hg b hb (hu.trans_le h1)
  rcases lt_or_ge v₁ b.re with h3 | h3
  · have h4 : f =ᶠ[𝓝 b] g := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h3] with w hw
      exact hfg (le_of_lt hw)
    refine ⟨⟨h2.contDiffAt.congr_of_eventuallyEq h4, ?_, ?_, ?_⟩, fun h5 => ?_⟩
    · rw [hfg (h3.le.trans_eq hre.symm), hfg h3.le, h2.apply_add]
    · exact (congrArg norm (hfg h3.le)).trans_le h2.norm_le
    · rw [(wirtinger_congr h4).2]
      exact h2.norm_wirtingerBar_le.trans (hW h2.norm_wirtingerBar_le)
    · rw [hfg h3.le]
      exact h2' h5
  have h4 := hr b hb (h3.trans_lt hvT)
  have h5 := h2' (h3.trans_lt hvT)
  obtain ⟨⟨h6, h7⟩, -, -, h8, h9⟩ := h b
  have h10 : ContDiffAt ℝ 1 (fun b => (1 - β b : ℂ)) b := contDiffAt_const.sub hβ.contDiffAt
  have h11 (x y : ℂ) {a : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
      ‖(β b : ℂ) * x + (1 - β b) * y‖ ≤ a := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h6, Real.norm_of_nonneg (sub_nonneg.2 h7)]
    nlinarith [mul_le_mul_of_nonneg_left hx h6, mul_le_mul_of_nonneg_left hy (sub_nonneg.2 h7)]
  refine ⟨⟨(hβ.contDiffAt.mul h4.contDiffAt).add (h10.mul h2.contDiffAt), ?_,
    h11 _ _ h4.norm_le h2.norm_le, ?_⟩, fun _ => ?_⟩
  · simp only [hf, h8, h4.apply_add, h2.apply_add]
    ring
  · have hd {k : ℂ → ℂ} (hk : ContDiffAt ℝ 1 k b) : DifferentiableAt ℝ k b :=
      hk.differentiableAt one_ne_zero
    have h12 : wirtingerBar (fun b => (1 - β b : ℂ)) b = -wirtingerBar (fun b => (β b : ℂ)) b := by
      simp only [wirtingerBar, fderiv_const_sub, neg_apply]
      ring
    have h13 : wirtingerBar f b = β b * wirtingerBar r b + (1 - β b) * wirtingerBar g b +
        wirtingerBar (fun b => (β b : ℂ)) b * (r b - g b) := by
      rw [(wirtinger_add (hd (hβ.contDiffAt.mul h4.contDiffAt)) (hd (h10.mul h2.contDiffAt))).2,
        (wirtinger_mul (hd hβ.contDiffAt) (hd h4.contDiffAt)).2,
        (wirtinger_mul (hd h10) (hd h2.contDiffAt)).2, h12]
      ring
    rw [h13, add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add (h11 _ _ h4.norm_wirtingerBar_le
      h2.norm_wirtingerBar_le) ?_)
    rw [norm_mul]
    exact mul_le_mul h9 h5 (norm_nonneg _) hM
  · have h12 : r b - (β b * r b + (1 - β b) * g b) = β b * 0 + (1 - β b) * (r b - g b) := by ring
    rw [h12]
    exact h11 _ _ (norm_zero.trans_le ((norm_nonneg _).trans h5)) h5

theorem Turns.mono (h : Turns τ c V W f b) (hV : V ≤ V') (hW : W ≤ W') : Turns τ c V' W' f b :=
  ⟨h.contDiffAt, h.apply_add, h.norm_le.trans hV, h.norm_wirtingerBar_le.trans hW⟩

private theorem Turns.comp_neg (h : Turns τ c V W f (-b)) (h' : Turns τ c V' W' f (-(b + τ * I)))
    (hc : c' * c = 1) : Turns τ c' V W (fun b => f (-b)) b where
  contDiffAt := h.contDiffAt.comp b contDiff_neg.contDiffAt
  apply_add := by
    have h1 := h'.apply_add
    rw [neg_add_rev, neg_add_cancel_comm] at h1
    rw [h1, ← mul_assoc, hc, one_mul, neg_add_rev]
  norm_le := h.norm_le
  norm_wirtingerBar_le := by
    rw [(PlaneVortex.wirtinger_comp_neg f b).2, norm_neg]
    exact h.norm_wirtingerBar_le

/-- **Nearly holomorphic functions on a part of the cylinder** are small if they can be continued to
both ends with small growth. -/
theorem exists_norm_le_of_ends {u T : ℝ} (hτ : 0 < τ) (hw : 0 ≤ w) (hw' : 0 ≤ w') (hμ : 0 < μ)
    (h : ∀ ν : ℝ, exp (ν * τ * I) = exp (φ * I) → w' + μ ≤ ν ∨ ν ≤ -(w + μ)) (hu : -T ≤ u)
    (huT : u < T) : ∃ C, ∀ {κ B : ℝ} {r g g' : ℂ → ℂ},
      (∀ b, |b.re| < T → Turns τ (exp (-(φ * I))) B κ r b) →
      (∀ b, u < b.re → Turns τ (exp (-(φ * I))) (B * Real.exp (w * b.re)) (κ * Real.exp (w * b.re))
        g b ∧ (b.re < T → ‖r b - g b‖ ≤ κ)) →
      (∀ b, u < b.re → Turns τ (exp (φ * I)) (B * Real.exp (w' * b.re)) (κ * Real.exp (w' * b.re))
        g' b ∧ (b.re < T → ‖r (-b) - g' b‖ ≤ κ)) →
      ∀ b, |b.re| < T → ‖r b‖ ≤ C * κ := by
  obtain ⟨M, hM, hglue⟩ := exists_glue huT
  obtain ⟨C, hC⟩ := exists_norm_le_of_weights hτ hw hw' hμ h T
  refine ⟨(3 + M) * (Real.exp (w * T) + Real.exp (w' * T)) + C * ((1 + M) * (2 + M)),
    fun {κ B r g g'} hr hg hg' b hb => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hr b hb).norm_le
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (hr b hb).norm_wirtingerBar_le
  set E : ℝ → ℝ := fun x => Real.exp (w * x) + Real.exp (-(w' * x)) with hE
  have hE1 (x : ℝ) : 1 ≤ E x := by
    rcases le_total 0 x with h1 | h1
    · exact (Real.one_le_exp (mul_nonneg hw h1)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · refine (Real.one_le_exp ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hw' h1)
  have hB' {a x : ℝ} (h1 : a ≤ E x) : B * a ≤ B * E x := mul_le_mul_of_nonneg_left h1 hB
  have hκ' {a x : ℝ} (h1 : a ≤ E x) : κ * a ≤ κ * E x := mul_le_mul_of_nonneg_left h1 hκ
  have hre (b : ℂ) : (-(b + τ * I)).re = -b.re := by simp
  -- glue at the left end, and reflect
  have h1 (b : ℂ) (hb : -T < b.re) (hb' : b.re < T) :
      Turns τ (exp (φ * I)) (B * E (-b.re)) (κ * E (-b.re)) (fun b => r (-b)) b := by
    have h1 : |-b.re| < T := (abs_neg b.re).trans_lt (abs_lt.2 ⟨hb, hb'⟩)
    refine ((hr (-b) h1).comp_neg (hr _ ?_) ?_).mono ?_ ?_
    · rwa [hre]
    · rw [← exp_add, add_neg_cancel, exp_zero]
    · simpa using hB' (hE1 (-b.re))
    · simpa using hκ' (hE1 (-b.re))
  have hEw (x : ℝ) : Real.exp (w' * x) ≤ E (-x) := by
    rw [hE]
    simp only [mul_neg, neg_neg]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  obtain ⟨f₁, hf₁⟩ := hglue (D := {b | -T < b.re}) h1 fun b _ hb => ⟨(hg' b hb).1.mono
    (hB' (hEw _)) (hκ' (hEw _)), fun hb' => ((hg' b hb).2 hb').trans
      (le_mul_of_one_le_right hκ (hE1 _))⟩
  -- glue at the right end
  have h2 (b : ℂ) (_ : b ∈ univ) (hb : b.re < T) : Turns τ (exp (-(φ * I))) (B * E b.re)
      ((2 + M) * (κ * E b.re)) (fun b => f₁ (-b)) b := by
    have h2 : -T < (-b).re := neg_lt_neg hb
    refine ((hf₁ (-b) h2).1.comp_neg (hf₁ (-(b + τ * I)) ?_).1 ?_).mono ?_ ?_
    · rwa [mem_ofPred_eq, hre]
    · rw [← exp_add, neg_add_cancel, exp_zero]
    · rw [neg_re, neg_neg]
    · rw [neg_re, neg_neg]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
  have hf₁r {b : ℂ} (hb : -T < b.re) (hb' : b.re < T) : ‖r b - f₁ (-b)‖ ≤ κ * E b.re := by
    simpa only [neg_re, neg_neg] using (hf₁ (-b) (neg_lt_neg hb')).2 (neg_lt.1 hb)
  have hM2 {a : ℝ} (ha : 0 ≤ a) : a + a ≤ (2 + M) * a := by linarith [mul_nonneg hM ha]
  have h3 (b : ℂ) (_ : b ∈ univ) (hb : u < b.re) : Turns τ (exp (-(φ * I))) (B * E b.re)
      ((2 + M) * (κ * E b.re)) g b ∧ (b.re < T → ‖f₁ (-b) - g b‖ ≤ (2 + M) * (κ * E b.re)) := by
    have h3 : 0 ≤ κ * E b.re := mul_nonneg hκ (zero_le_one.trans (hE1 _))
    have h4 : Real.exp (w * b.re) ≤ E b.re := le_add_of_nonneg_right (Real.exp_pos _).le
    refine ⟨(hg b hb).1.mono (hB' h4) (((hκ' h4).trans (le_add_of_nonneg_left h3)).trans (hM2 h3)),
      fun hb' => ?_⟩
    refine (norm_sub_le_norm_sub_add_norm_sub (f₁ (-b)) (r b) (g b)).trans (le_trans (add_le_add ?_
      (((hg b hb).2 hb').trans (le_mul_of_one_le_right hκ (hE1 b.re)))) (hM2 h3))
    rw [norm_sub_rev]
    exact hf₁r (hu.trans_lt hb) hb'
  obtain ⟨f₂, hf₂⟩ := hglue (D := univ) h2 h3
  have h4 := hC (κ := (1 + M) * (2 + M) * κ) (contDiff_iff_contDiffAt.2 fun b =>
    (hf₂ b trivial).1.contDiffAt) (fun b => (hf₂ b trivial).1.apply_add)
    (fun b => (hf₂ b trivial).1.norm_wirtingerBar_le.trans_eq (by rw [hE]; ring))
    ⟨B, fun b => (hf₂ b trivial).1.norm_le⟩ b hb.le
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have h5 : E b.re ≤ Real.exp (w * T) + Real.exp (w' * T) :=
    add_le_add (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hb2.le hw))
      (Real.exp_le_exp.2 (by nlinarith))
  have h6 := hf₁r hb1 hb2
  have h7 := (hf₂ b trivial).2 hb2
  have h8 := norm_add₃_le (a := r b - f₁ (-b)) (b := f₁ (-b) - f₂ b) (c := f₂ b)
  rw [sub_add_sub_cancel, sub_add_cancel] at h8
  have h9 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by positivity : 0 ≤ 3 + M) hκ)
  linarith

end SeibergWitten.VortexEnd
