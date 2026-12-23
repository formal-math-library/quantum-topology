/-
The value of an arc between two punctures from the loop around it.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Point
import Canon.Lemmas.Skein.RogerYang.Independence.ArcLoopLift
import Canon.Lemmas.Skein.RogerYang.Independence.AxisWidth
import Canon.Lemmas.Skein.RogerYang.Span.IdealArc
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.RegionEndType
import Canon.Lemmas.Teichmuller.SimpleCurveDisc

/-!
# The square of an arc is a loop

Let an arc run between two different punctures `v`, `v'` and let `ℓ` be the loop around it.  The
element that moves a lift of `ℓ` forward is a product of the parabolic elements at the two ends of
a lift of the arc.  As the loop is simple its axis is no wider than a translation at either cusp,
which decides the directions of the two parabolics, and the trace gives
`h h' λ² = 2 cosh (l / 2) + 2`, with `λ` the lambda length of the arc, `l` the length of `ℓ` and
`h`, `h'` the lengths of the horocycles.

## Main statements

* `Skein.RogerYang.horocycle_mul_arcValue_sq`: the identity.
-/

open UpperHalfPlane Set Filter Topology Teichmuller
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang

/-- Two matrices that move every point alike are equal up to sign. -/
theorem eq_or_eq_neg_of_smul_eq {A B : SL(2, ℝ)} (h : ∀ w : ℍ, A • w = B • w) :
    A = B ∨ A = -B := by
  rcases sl2_eq_one_or_neg_one_of_eventually_fix (B⁻¹ * A) UpperHalfPlane.I
    (Eventually.of_forall fun w => by rw [mul_smul, h, inv_smul_smul]) with e | e
  · exact Or.inl (inv_mul_eq_one.1 e).symm
  · exact Or.inr (by rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e; exact e)

/-- The lower left entry and the trace of a product of a conjugated translation and a
translation. -/
theorem conj_trans_mul_trans (K : SL(2, ℝ)) (b e : ℝ) :
    (K * Teichmuller.trans b * K⁻¹ * Teichmuller.trans e) 1 0 = -(b * K 1 0 ^ 2) ∧
      (K * Teichmuller.trans b * K⁻¹ * Teichmuller.trans e) 0 0 +
        (K * Teichmuller.trans b * K⁻¹ * Teichmuller.trans e) 1 1 = 2 - b * e * K 1 0 ^ 2 := by
  have hdet := sl2_det K
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, trans_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · ring
  · linear_combination 2 * hdet

/-- The trace does not change under conjugation. -/
theorem trace_conj (g M : SL(2, ℝ)) :
    (g⁻¹ * M * g) 0 0 + (g⁻¹ * M * g) 1 1 = M 0 0 + M 1 1 := by
  rw [← Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul g, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    one_mul, Matrix.trace_fin_two]

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {genus n : ℕ} {e : ℂ → Sbar}

omit [TopologicalSpace S] in
/-- Cusp coordinates at two different punctures have different centres. -/
theorem lower_left_ne_zero [T2Space Sbar] {p : ℍ → S} {c c' : SL(2, ℝ)} {v v' : Sbar}
    (hc : Tendsto (fun z => ι (p (c • z))) atImInfty (𝓝 v))
    (hc' : Tendsto (fun z => ι (p (c' • z))) atImInfty (𝓝 v')) (hne : v ≠ v') :
    (c⁻¹ * c') 1 0 ≠ 0 := by
  intro h0
  set K := c⁻¹ * c'
  have hdet := sl2_det K
  rw [h0, mul_zero, sub_zero] at hdet
  have h00 : K 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet
  have him : ∀ w : ℍ, (K • w).im = K 0 0 ^ 2 * w.im := fun w => by
    rw [← UpperHalfPlane.coe_im, smul_coe_of_lower_left_eq_zero h0]
    simp [pow_two]
  have hK : Tendsto (fun w : ℍ => K • w) atImInfty atImInfty := by
    refine atImInfty_basis.tendsto_right_iff.2 fun A _ => (atImInfty_mem _).2
      ⟨A / K 0 0 ^ 2, fun w hw => ?_⟩
    show A ≤ (K • w).im
    rw [him]
    rw [div_le_iff₀ (by positivity)] at hw
    linarith
  refine hne (tendsto_nhds_unique ((hc.comp hK).congr fun w => ?_) hc')
  simp only [Function.comp_apply, K, mul_smul, smul_inv_smul]

/-- An element of the group that moves every point has trace of absolute value at least two. -/
theorem two_le_abs_trace_of_forall_ne {M : SL(2, ℝ)} (h : ∀ z : ℍ, M • z ≠ z) :
    2 ≤ |M 0 0 + M 1 1| := by
  obtain ⟨c, ⟨t, -, hc⟩ | ⟨t, ht, hc⟩⟩ := exists_translation_or_dilation h
  · exact (abs_trace_eq_two_of_trans hc).ge
  · exact (two_lt_abs_trace_of_dil ht hc).le

variable [T2Space Sbar]

/-- The open segment of a disc with two punctures is an ideal arc. -/
theorem isIdealArc_segment (hι : IsEmbedding ι) (he : IsOpenEmbedding e)
    (hV : ∀ z, e z ∈ range ι ↔ z ≠ -1 ∧ z ≠ 1) {a : C(ℝ, S)}
    (ha : ∀ t, ι (a t) = e (2 * Real.sigmoid t - 1 : ℝ)) :
    IsEmbedding a ∧ range a = ι ⁻¹' ((fun r : ℝ => e r) '' Ioo (-1) 1) ∧
      IsIdealArc ι (ι ⁻¹' ((fun r : ℝ => e r) '' Ioo (-1) 1)) := by
  have haf : IsEmbedding fun x : ℝ => 2 * x - 1 := by
    rw [show (fun x : ℝ => 2 * x - 1) = affineHomeomorph (2 : ℝ) (-1) two_ne_zero from
      funext fun x => by simp [sub_eq_add_neg]]
    exact (affineHomeomorph (2 : ℝ) (-1) two_ne_zero).isEmbedding
  have hae : IsEmbedding a := by
    refine hι.of_comp_iff.1 ?_
    rw [show ι ∘ ⇑a = e ∘ Complex.ofReal ∘ (fun x : ℝ => 2 * x - 1) ∘ Real.sigmoid from funext ha]
    exact he.isEmbedding.comp (Complex.isometry_ofReal.isEmbedding.comp
      (haf.comp (IsEmbedding.subtypeVal.comp Topology.isEmbedding_sigmoid)))
  have hrange : range a = ι ⁻¹' ((fun r : ℝ => e r) '' Ioo (-1) 1) := by
    ext s
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨2 * Real.sigmoid t - 1, ⟨by linarith [Real.sigmoid_pos t],
        by linarith [Real.sigmoid_lt_one t]⟩, (ha t).symm⟩
    · rintro ⟨r, hr, e'⟩
      obtain ⟨t, ht⟩ : (r + 1) / 2 ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      refine ⟨t, hι.injective ?_⟩
      rw [ha, ← e', ht]
      congr 2
      ring
  refine ⟨hae, hrange, a, hae, hrange, ⟨e (-1), fun h => ((hV _).1 h).1 rfl, ?_⟩,
    ⟨e 1, fun h => ((hV _).1 h).2 rfl, ?_⟩, ?_⟩
  · simp only [ha]
    have h := ((Complex.continuous_ofReal.tendsto _).comp
      ((Real.tendsto_sigmoid_atBot.const_mul 2).sub_const 1))
    simpa [Function.comp_def] using (he.continuous.tendsto _).comp h
  · simp only [ha]
    have h := ((Complex.continuous_ofReal.tendsto _).comp
      ((Real.tendsto_sigmoid_atTop.const_mul 2).sub_const 1))
    norm_num [Function.comp_def] at h ⊢
    simpa [Function.comp_def] using (he.continuous.tendsto _).comp h
  · rintro ⟨d, hd, he', -⟩
    have hsub : (fun r : ℝ => e r) '' Ioo (-1) 1 ⊆ range ι := by
      rintro _ ⟨r, hr, rfl⟩
      exact (hV _).2 ⟨fun h => hr.1.ne' (by exact_mod_cast h), fun h => hr.2.ne (by exact_mod_cast h)⟩
    have hg : Continuous fun t : ℝ => e (2 * t - 1 : ℝ) :=
      he.continuous.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have himg : (fun r : ℝ => e r) '' Ioo (-1) 1 =
        (fun t : ℝ => e (2 * t - 1 : ℝ)) '' Ioo 0 1 := by
      have h : Ioo (-1 : ℝ) 1 = (fun t : ℝ => 2 * t - 1) '' Ioo 0 1 := by
        ext r
        refine ⟨fun hr => ⟨(r + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by ring⟩, ?_⟩
        rintro ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h, image_image]
    rw [image_preimage_eq_of_subset hsub, himg, ← image_closure_of_isCompact (by
      rw [closure_Ioo zero_ne_one]; exact isCompact_Icc) hg.continuousOn,
      closure_Ioo zero_ne_one] at he'
    refine Span.no_embedded_circle_interval hg.continuousOn (fun s _ t _ h => ?_) d hd he'
    have h' : (2 * s - 1 : ℝ) = 2 * t - 1 := Complex.ofReal_injective (he.injective h)
    linarith

/-- **The square of an arc is a loop.**  In a disc `e` with the two punctures `e (-1)`, `e 1` only,
the product of the lengths of their horocycles and of the square of the lambda length of the
segment is the value of the loop around it plus `2`. -/
theorem horocycle_mul_arcValue_sq (hS : Surface.IsPuncturedSurface ι genus n)
    (he : IsOpenEmbedding e) (hV : ∀ z, e z ∈ range ι ↔ z ≠ -1 ∧ z ≠ 1) {k : ℝ → Sbar}
    (hk : k '' Ioo 0 1 = (fun r : ℝ => e r) '' Ioo (-1) 1) (x : DecoratedSpace ι)
    {v v' : Puncture ι} (hv : v.1 = e (-1)) (hv' : v'.1 = e 1) :
    (((x.horocycleLength v : ℝ) * (x.horocycleLength v' : ℝ) : ℝ) : ℂ) * arcValue x k ^ 2 =
      loopValue x (arcLoop e) + 2 := by
  have hι := hS.2.1
  have : T2Space S := hι.isEmbedding.t2Space
  obtain ⟨⟨p, hpA⟩, hx⟩ := Quot.exists_rep x.forget
  obtain ⟨Δ, hp⟩ := hpA.1
  obtain ⟨D, hDm, hDs, hDf⟩ := hpA.exists_measurableSet
  obtain ⟨γ₁, γ₂, Φ₁, Φ₂, l, a, L₁, L₂, hl, hper, ha, ⟨w₂, hw₂, hw₂a⟩, w₁, hw₁, hw₁a⟩ :=
    exists_lift_arcLoop hp hι he hV
  obtain ⟨c₁, hc₁, ⟨e₁, he₁, hturn₁⟩, hlim₁⟩ := L₁.exists_isCuspChart_turn_tendsto hDm hDs hDf
  obtain ⟨c₂, hc₂, ⟨e₂, he₂, hturn₂⟩, hlim₂⟩ := L₂.exists_isCuspChart_turn_tendsto hDm hDs hDf
  set M := γ₂ * γ₁
  set N := c₁⁻¹ * M * c₁ with hN
  set K := c₁⁻¹ * c₂ with hK
  set s := K 1 0
  have hs : s ≠ 0 := lower_left_ne_zero (ι := ι) (p := p) hc₁.tendsto_atImInfty
    hc₂.tendsto_atImInfty fun h => absurd (he.injective h) (by norm_num)
  -- the matrix of the loop
  have hact : ∀ w : ℍ, N • w =
      (K * Teichmuller.trans e₂ * K⁻¹ * Teichmuller.trans e₁) • w := fun w => by
    have h := hturn₂ (c₂⁻¹ • c₁ • Teichmuller.trans e₁ • w)
    simp only [smul_inv_smul] at h
    simp only [hN, hK, M, mul_inv_rev, inv_inv, mul_smul, hturn₁, h]
  obtain ⟨hR₁, hR₂⟩ := conj_trans_mul_trans K e₂ e₁
  have hee : (e₂ * e₁) ^ 2 = 1 := by rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> norm_num
  have he₁sq : e₁ ^ 2 = 1 := by rcases he₁ with rfl | rfl <;> norm_num
  have hN₁ : N 1 0 ^ 2 = s ^ 4 ∧ (M 0 0 + M 1 1) ^ 2 = (2 - e₂ * e₁ * s ^ 2) ^ 2 := by
    have he₂sq : e₂ ^ 2 = 1 := by rcases he₂ with rfl | rfl <;> norm_num
    rw [← trace_conj c₁ M, ← hN]
    rcases eq_or_eq_neg_of_smul_eq hact with h | h
    · rw [h, hR₁, hR₂]
      constructor <;> [linear_combination s ^ 4 * he₂sq; rfl]
    · simp only [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hR₁]
      constructor
      · linear_combination s ^ 4 * he₂sq
      · rw [← hR₂]; ring
  have hN10 : N 1 0 ≠ 0 := fun h => by
    rw [h] at hN₁
    exact pow_ne_zero 4 hs (by simpa using hN₁.1.symm)
  have hM : M ∈ Δ := Δ.mul_mem L₂.mem L₁.mem
  have hfix : ∀ z : ℍ, M • z ≠ z := fun z hz => hN10 (by
    rcases hp.eq_one_or_eq_neg_one hM hz with h | h <;> simp [hN, h])
  have hsimple : ∀ s t, p (l s) = p (l t) → ∃ m : ℤ, t = s + m := fun s t h => by
    have h' := congrArg ι h
    rw [hl, hl] at h'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ellipsePoint_injective (he.injective h')).symm
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩
  have hwidth := sq_trace_sub_four_le hp l.continuous hM hper hsimple L₁.mem hturn₁
    (by rcases he₁ with rfl | rfl <;> norm_num) hN10
  rw [mul_pow, he₁sq, one_mul, ← hN, hN₁.1, hN₁.2] at hwidth
  have hε : e₂ * e₁ = 1 := by
    rcases sq_eq_one_iff.1 hee with h | h
    · exact h
    · exfalso
      rw [h] at hwidth
      nlinarith [pow_pos (sq_pos_of_ne_zero hs) 1]
  have htr : |M 0 0 + M 1 1| = s ^ 2 - 2 := by
    have h2 := two_le_abs_trace_of_forall_ne hfix
    have he' : |M 0 0 + M 1 1| = |2 - s ^ 2| := by
      rw [← sq_eq_sq_iff_abs_eq_abs, hN₁.2, hε, one_mul]
    rw [he'] at h2 ⊢
    rcases le_or_gt (2 : ℝ) (s ^ 2) with h | h
    · rw [abs_of_nonpos (by linarith), neg_sub]
    · rw [abs_of_pos (by linarith)] at h2
      nlinarith [sq_pos_of_ne_zero hs]
  -- the loop
  have hloop : loopValue x (arcLoop e) = ((s ^ 2 - 2 : ℝ) : ℂ) := by
    have hmem : ∀ u : Circle, e (ellipsePoint u) ∈ range ι := fun u => (hV _).2 (ellipsePoint_ne u)
    choose γ hγ using hmem
    have hγc : Continuous γ := by
      rw [hι.isInducing.continuous_iff]
      exact (he.continuous.comp continuous_ellipsePoint).congr fun u => (hγ u).symm
    have hlc : ∀ t : ℝ, p (l t) = γ (Circle.exp (2 * Real.pi * t)) := fun t =>
      hι.injective (by rw [hl, hγ]; rfl)
    have hnd : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range (arcLoop e) ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι := by
      rintro ⟨d, hd, hdS, hdI⟩
      have hmem : ∀ z, ∃ b, ι b = d z := fun z => by
        rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
        · exact hdI ⟨z, h, rfl⟩
        · have h' : d z ∈ range (arcLoop e) := hdS ▸ mem_image_of_mem _ h
          obtain ⟨t, ht⟩ := h'
          exact ⟨p (l t), (hl t).trans ht⟩
      choose d' hd' using hmem
      have hd'c : Continuous d' :=
        hι.isEmbedding.continuous_iff.2 (d.continuous.congr fun z => (hd' z).symm)
      have hd'e : IsEmbedding d' := IsEmbedding.of_comp hd'c hι.continuous (by
        rw [show ι ∘ d' = d from funext hd']
        exact hd)
      have hr : range (fun t => p (l t)) ⊆ range d' := by
        rintro _ ⟨t, rfl⟩
        obtain ⟨z, -, hz⟩ : arcLoop e t ∈ d '' {z | ‖(z : ℂ)‖ = 1} := hdS ▸ mem_range_self t
        exact ⟨z, hι.injective ((hd' z).trans (hz.trans (hl t).symm))⟩
      have hperiod := hp.periodic_lift_of_disc (γ := fun t => p (l t))
        (hp.2.1.continuous.comp l.continuous) (fun t => by simp [hper, hp.apply_smul hM])
        (d := ⟨d', hd'c⟩) hd'e hr (l := l) fun t => rfl
      exact hfix (l 0) ((hper 0).symm.trans (hperiod 0))
    have hex : ∃ c : C(Circle, S),
        ∀ t, ι (c (Circle.exp (2 * Real.pi * t))) = arcLoop e t :=
      ⟨⟨γ, hγc⟩, fun t => hγ _⟩
    have hch : ∀ t : ℝ, p (l t) = hex.choose (Circle.exp (2 * Real.pi * t)) := fun t =>
      hι.injective (by rw [hl, hex.choose_spec])
    rw [loopValue, if_neg hnd, dif_pos hex, Classical.two_cosh_lengthFunction (M := M) hp
      (hpA := hpA) hx hch hM (by simpa using (hper 0).symm), htr]
    rw [max_eq_right (by linarith [two_le_abs_trace_of_forall_ne hfix])]
  -- the arc
  let a' : C(ℝ, S) := ⟨fun t => p (a t), hp.2.1.continuous.comp a.continuous⟩
  obtain ⟨ha', hrange, hideal⟩ := isIdealArc_segment hι.isEmbedding he hV (a := a') ha
  have hg₁ : IsCuspCoordinate ι p v' c₁ := IsCuspChart.isCuspCoordinate hp (by rw [hv']; exact hc₁)
  have hg₂ : IsCuspCoordinate ι p v c₂ := IsCuspChart.isCuspCoordinate hp (by rw [hv]; exact hc₂)
  set h := (x.horocycleLength v : ℝ)
  set h' := (x.horocycleLength v' : ℝ)
  have hh : 0 < h := (x.horocycleLength v).2
  have hh' : 0 < h' := (x.horocycleLength v').2
  have hd : vecDet (Classical.cuspVec c₂ h) (Classical.cuspVec c₁ h') = -(s * ((√h)⁻¹ * (√h')⁻¹)) := by
    rw [← mul_inv_cancel_left c₁ c₂, ← hK, Classical.cuspVec_mul, Classical.cuspVec,
      Classical.cuspVec, vecDet_mobVec]
    simp only [vecDet, mobVec, s]
    ring
  have hne : vecDet (Classical.cuspVec c₂ h) (Classical.cuspVec c₁ h') ≠ 0 := by
    rw [hd, neg_ne_zero]
    exact mul_ne_zero hs (by positivity)
  have harc : arcValue x k =
      ((|vecDet (Classical.cuspVec c₂ h) (Classical.cuspVec c₁ h')| : ℝ) : ℂ) := by
    rw [arcValue, hk, if_pos hideal, ← hrange, Classical.exp_signedLength_div_two (hpA := hpA) hS hx
      ha' (l := a) (fun t => rfl) hg₂ hg₁
      ((hlim₂.comp (tendsto_comap_iff.2 hw₂)).congr fun t => by simp [hw₂a t])
      ((hlim₁.comp (tendsto_comap_iff.2 hw₁)).congr fun t => by simp [hw₁a t]) hne]
  have hsq : h * h' * |vecDet (Classical.cuspVec c₂ h) (Classical.cuspVec c₁ h')| ^ 2 = s ^ 2 := by
    rw [sq_abs, hd, neg_sq, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hh.le,
      Real.sq_sqrt hh'.le]
    field_simp
  rw [harc, hloop, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hsq]
  push_cast
  ring

end Skein.RogerYang

end
