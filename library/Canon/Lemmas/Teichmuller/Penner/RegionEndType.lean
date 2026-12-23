/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.RegionEndAt

/-!
# Cusps and boundary lifts at the ends of a component over a piece

For a surface of finite area the turn of an end map is either a parabolic, and then the end map
holds a horoball, or the deck element of a boundary lift or its inverse, and then this lift is the
only one at the end.  The reason is that the points over the disc of radius `1 / 2` form a closed
set when no lift is at the end, which can contain neither a rectangle that reaches the real axis
nor only points of a band that is compact modulo the turn.

## Main statements

* `Teichmuller.IsEndMap.exists_translation_or_lift`: **cusp or boundary lift**; the horoball is
  over the disc of radius `1 / 2`, and along the lift the chart tends to `0`.
* `Teichmuller.IsEndMap.range_eq_of_boundary_lift`: one lift at an end.
* `Teichmuller.abs_trace_eq_two_of_trans`: a translation is parabolic.
-/

open UpperHalfPlane Topology Filter Set MeasureTheory Surface.PointPush
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- An element acting as a translation is parabolic. -/
theorem abs_trace_eq_two_of_trans {γ g : SL(2, ℝ)} {t : ℝ}
    (h : ∀ w : ℍ, γ • g • w = g • trans t • w) : |γ 0 0 + γ 1 1| = 2 := by
  obtain ⟨M, hM⟩ : ∃ M, γ = g * M * g⁻¹ := ⟨g⁻¹ * γ * g, by group⟩
  have hfix : ∀ w : ℍ, ((trans t)⁻¹ * M) • w = w := fun w => by
    have := h w
    rw [hM, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at this
    rw [mul_smul, this, inv_smul_smul]
  have htr : γ 0 0 + γ 1 1 = M 0 0 + M 1 1 := by
    rw [← Matrix.trace_fin_two (γ : Matrix (Fin 2) (Fin 2) ℝ),
      ← Matrix.trace_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ), hM,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [htr]
  rcases sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I (Eventually.of_forall hfix)
    with e | e
  · rw [inv_mul_eq_one] at e
    rw [← e]
    norm_num [trans_apply]
  · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e
    rw [e]
    norm_num [trans_apply]

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} {R : Set ℍ} {q : ℍ → ℂ} {E : C(leftHalfPlane, ℍ)} {γ : SL(2, ℝ)}

/-- The image of an end map is open. -/
theorem IsEndMap.isOpen_range (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hR : IsOpen R) : IsOpen (range E) := by
  set O := R ∩ q ⁻¹' Metric.ball 0 1
  have hO : IsOpen O := hq.continuousOn.isOpen_inter_preimage hR Metric.isOpen_ball
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, rfl⟩
  have hw : E w ∈ O := ⟨hE.mem w, mem_ball_zero_iff.2 (hE.norm_lt_one w)⟩
  refine mem_of_superset (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hw))
    (hE.subset_range hq hR isPreconnected_connectedComponentIn
      (fun z hz => (connectedComponentIn_subset _ _ hz).1)
      (fun z hz => mem_ball_zero_iff.1 (connectedComponentIn_subset _ _ hz).2)
      ⟨E w, mem_connectedComponentIn hw, mem_range_self w⟩)

/-- The half circle goes on by the turn. -/
theorem IsEndMap.halfCircle_add_intCast (hE : IsEndMap Δ R q E γ) (n : ℤ) (s : ℝ) :
    halfCircle E (s + n) = γ ^ n • halfCircle E s := by
  rw [halfCircle, halfCircle, ← turn_add, hE.turn_intCast]

/-- The points over the open disc of radius `1 / 2`. -/
theorem IsEndMap.isOpen_image_re_lt (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hR : IsOpen R) : IsOpen (E '' {w | w.1.re < -Real.log 2}) := by
  have key : ∀ w : leftHalfPlane, q (E w) ∈ Metric.ball (0 : ℂ) (1 / 2) ↔
      w.1.re < -Real.log 2 := fun w => by
    rw [mem_ball_zero_iff, hE.apply_eq, Complex.norm_exp, ← Real.lt_log_iff_exp_lt (by norm_num),
      one_div, Real.log_inv]
  have : E '' {w | w.1.re < -Real.log 2} =
      range E ∩ (R ∩ q ⁻¹' Metric.ball 0 (1 / 2)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_range_self w, hE.mem w, (key w).2 hw⟩
    · rintro ⟨⟨w, rfl⟩, -, hw⟩
      exact ⟨w, (key w).1 hw, rfl⟩
  rw [this]
  exact (hE.isOpen_range hq hR).inter
    (hq.continuousOn.isOpen_inter_preimage hR Metric.isOpen_ball)

/-- The closed half-plane is the open one and the line of the half circle. -/
theorem image_re_le_subset (E : C(leftHalfPlane, ℍ)) :
    E '' {w | w.1.re ≤ -Real.log 2} ⊆
      E '' {w | w.1.re < -Real.log 2} ∪ range (halfCircle E) := by
  rintro _ ⟨w, hw, rfl⟩
  rcases lt_or_eq_of_le (show w.1.re ≤ -Real.log 2 from hw) with h | h
  · exact Or.inl ⟨w, h, rfl⟩
  · refine Or.inr ⟨w.1.im / (2 * Real.pi), congrArg E (Subtype.ext ?_)⟩
    have h2 : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    show ((-Real.log 2 : ℝ) : ℂ) + ((2 * Real.pi * (w.1.im / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
      w.1
    rw [mul_div_cancel₀ _ h2, ← h, Complex.re_add_im]

/-- If the points over the closed disc form a closed set, a preconnected set off the half circle
is over the open disc or misses it. -/
theorem IsEndMap.subset_or_disjoint (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hR : IsOpen R) (hcl : IsClosed (E '' {w | w.1.re ≤ -Real.log 2})) {P : Set ℍ}
    (hP : IsPreconnected P) (hPm : Disjoint P (range (halfCircle E))) :
    P ⊆ E '' {w | w.1.re < -Real.log 2} ∨ Disjoint P (E '' {w | w.1.re < -Real.log 2}) := by
  have hsub : E '' {w | w.1.re < -Real.log 2} ⊆ E '' {w | w.1.re ≤ -Real.log 2} :=
    image_mono fun w hw => show w.1.re ≤ -Real.log 2 from le_of_lt hw
  rcases isPreconnected_iff_subset_of_disjoint.1 hP _ _ (hE.isOpen_image_re_lt hq hR)
    hcl.isOpen_compl (fun z hz => (em (z ∈ E '' {w | w.1.re ≤ -Real.log 2})).imp
      (fun h => (image_re_le_subset E h).resolve_right (disjoint_left.1 hPm hz)) id)
    (eq_empty_of_forall_notMem fun z hz => hz.2.2 (hsub hz.2.1)) with h | h
  · exact Or.inl h
  · exact Or.inr (disjoint_left.2 fun z hz hz' => h hz (hsub hz'))

/-- The points over the punctured disc do not all come back to a compact set. -/
theorem IsEndMap.false_of_confined (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hcl : IsClosed (E '' {w | w.1.re ≤ -Real.log 2})) {K : Set ℍ} (hK : IsCompact K)
    (h : ∀ w : leftHalfPlane, w.1.re < -Real.log 2 → ∃ n : ℤ, γ ^ n • E w ∈ K) : False := by
  set A := K ∩ E '' {w | w.1.re ≤ -Real.log 2}
  have hA : IsCompact A := hK.inter_right hcl
  have hAR : A ⊆ R := fun z hz => by
    obtain ⟨w, -, rfl⟩ := hz.2
    exact hE.mem w
  have hmem : ∀ w : leftHalfPlane, w.1.re < -Real.log 2 →
      ∃ z ∈ A, ‖q z‖ = Real.exp w.1.re := fun w hw => by
    obtain ⟨n, hn⟩ := h w hw
    have hre : (turn w n).1.re = w.1.re := by simp [turn]
    refine ⟨γ ^ n • E w, ⟨hn, turn w n, ?_, hE.turn_intCast w n⟩, ?_⟩
    · show (turn w n).1.re ≤ _
      rw [hre]
      exact hw.le
    · rw [← hE.turn_intCast, hE.apply_eq, Complex.norm_exp, hre]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨z₀, hz₀, -⟩ := hmem
    ⟨((-Real.log 2 - 1 : ℝ) : ℂ), by rw [Complex.ofReal_re]; linarith⟩
    (by show ((-Real.log 2 - 1 : ℝ) : ℂ).re < _; rw [Complex.ofReal_re]; linarith)
  obtain ⟨z₁, hz₁, hmin⟩ := hA.exists_isMinOn ⟨z₀, hz₀⟩ (hq.continuousOn.mono hAR).norm
  have hpos : 0 < ‖q z₁‖ := norm_pos_iff.2 (mem_twicePuncturedPlane.1 (hq.mem _ (hAR hz₁))).1
  set b := min (-Real.log 2 - 1) (Real.log ‖q z₁‖ - 1)
  have hb2 : b ≤ -Real.log 2 - 1 := min_le_left _ _
  obtain ⟨z, hz, hzb⟩ := hmem ⟨(b : ℂ), by rw [Complex.ofReal_re]; linarith⟩
    (by show (b : ℂ).re < _; rw [Complex.ofReal_re]; linarith)
  have hle : ‖q z₁‖ ≤ ‖q z‖ := hmin hz
  rw [hzb] at hle
  simp only [Complex.ofReal_re] at hle
  have := (Real.log_le_iff_le_exp hpos).2 hle
  linarith [min_le_right (-Real.log 2 - 1) (Real.log ‖q z₁‖ - 1)]

/-- For a surface of finite area an end map holds no rectangle that reaches the real axis and in
which the powers of the turn move no point to another. -/
theorem IsEndMap.not_rectangle_subset (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hp : IsUniformization Δ p) {D : Set ℍ} (hD : MeasurableSet D) (hDsurj : p '' D = univ)
    (hDfin : volume D < ⊤) (g : SL(2, ℝ)) {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hsep : ∀ n : ℤ, ∀ u : ℍ, u.re ∈ Ioo a b → ∀ u' : ℍ, u'.re ∈ Ioo a b →
      γ ^ n • g • u = g • u' → u' = u) :
    ¬ (fun w : ℍ => g • w) '' {u : ℍ | u.re ∈ Ioo a b ∧ u.im < δ} ⊆ range E := by
  intro hsub
  set A := (fun w : ℍ => g • w) '' {u : ℍ | u.re ∈ Ioo a b ∧ u.im < δ}
  have hA : A = (fun w : ℍ => g⁻¹ • w) ⁻¹' {u : ℍ | u.re ∈ Ioo a b ∧ u.im < δ} := by
    ext u
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hu => ⟨g⁻¹ • u, hu, smul_inv_smul g u⟩⟩
  have hinj : InjOn p A := by
    rintro x hx y hy hxy
    obtain ⟨w, hw⟩ := hsub hx
    obtain ⟨w', hw'⟩ := hsub hy
    have hqxy : q (E w) = q (E w') := (hq.apply_eq_iff _ (hE.mem w) _ (hE.mem w')).2
      ((hp.2.2.2 _ _).1 (by rw [hw, hw']; exact hxy))
    obtain ⟨n, hn⟩ := hE.exists_zpow hqxy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', rfl⟩ := hy
    rw [hw, hw'] at hn
    rw [hsep n u hu.1 u' hu'.1 hn.symm]
  have h := hp.volume_le hD hDsurj
    (hA ▸ measurable_const_smul g⁻¹ (measurableSet_rectangle a b δ)) hinj
  rw [hA, SMulInvariantMeasure.measure_preimage_smul g⁻¹ (measurableSet_rectangle a b δ),
    volume_rectangle_eq_top hab hδ] at h
  exact absurd hDfin (not_lt.2 h)

/-- A parabolic end holds a horoball. -/
theorem IsEndMap.exists_horoball_subset (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hp : IsUniformization Δ p) (hR : IsOpen R) {D : Set ℍ} (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤)
    (hcl : IsClosed (E '' {w | w.1.re ≤ -Real.log 2})) {g : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0)
    (hg : ∀ w : ℍ, γ • g • w = g • trans t • w) :
    ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → g • w ∈ E '' {w | w.1.re < -Real.log 2} := by
  have hpow : ∀ (n : ℤ) (w : ℍ), γ ^ n • g • w = g • trans (n * t) • w := fun n w => by
    rw [zpow_smul_of_smul hg, trans_zpow]
  -- the half circle stays in a band
  have hcont : Continuous fun s => (g⁻¹ • halfCircle E s).im :=
    UpperHalfPlane.continuous_im.comp ((continuous_const_smul g⁻¹).comp (continuous_halfCircle E))
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hcont.continuousOn
  obtain ⟨b, -, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) hcont.continuousOn
  set y₀ := (g⁻¹ • halfCircle E a).im
  set y₁ := (g⁻¹ • halfCircle E b).im
  have hband : ∀ s, y₀ ≤ (g⁻¹ • halfCircle E s).im ∧ (g⁻¹ • halfCircle E s).im ≤ y₁ := fun s => by
    have e : (g⁻¹ • halfCircle E s).im = (g⁻¹ • halfCircle E (Int.fract s)).im := by
      conv_lhs => rw [← Int.fract_add_floor s, hE.halfCircle_add_intCast,
        ← smul_inv_smul g (halfCircle E (Int.fract s)), hpow, inv_smul_smul, trans_smul_im]
    rw [e]
    exact ⟨ha ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      hb ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩
  have hy₀ : 0 < y₀ := UpperHalfPlane.im_pos _
  have hconv : ∀ {J : Set ℝ}, Convex ℝ J → J ⊆ Ioi 0 →
      IsPreconnected ((fun w : ℍ => g • w) '' {w : ℍ | w.im ∈ J}) := fun {J} hJ hJ0 => by
    refine IsPreconnected.image ?_ _ (continuous_const_smul g).continuousOn
    exact isPreconnected_preimage_coe (K := {w : ℂ | w.im ∈ J})
      (hJ.linear_preimage Complex.imLm) fun w hw => hJ0 hw
  have hup : (fun w : ℍ => g • w) '' {w : ℍ | w.im ∈ Ioi y₁} ⊆
        E '' {w | w.1.re < -Real.log 2} ∨
      Disjoint ((fun w : ℍ => g • w) '' {w : ℍ | w.im ∈ Ioi y₁})
        (E '' {w | w.1.re < -Real.log 2}) := by
    refine hE.subset_or_disjoint hq hR hcl
      (hconv (convex_Ioi y₁) (Ioi_subset_Ioi (le_trans hy₀.le ((hband 0).1.trans (hband 0).2)))) ?_
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨s, hs⟩
    have h := (hband s).2
    rw [hs, inv_smul_smul] at h
    exact lt_irrefl _ (h.trans_lt (mem_Ioi.1 hw))
  have hdown : Disjoint ((fun w : ℍ => g • w) '' {w : ℍ | w.im ∈ Ioo 0 y₀})
      (E '' {w | w.1.re < -Real.log 2}) := by
    refine (hE.subset_or_disjoint hq hR hcl (hconv (convex_Ioo 0 y₀) Ioo_subset_Ioi_self)
      ?_).resolve_left fun h => ?_
    · rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ ⟨s, hs⟩
      have h := (hband s).1
      rw [hs, inv_smul_smul] at h
      exact lt_irrefl _ (h.trans_lt (mem_Ioo.1 hw).2)
    · refine hE.not_rectangle_subset hq hp hD hDsurj hDfin g (abs_pos.2 ht) hy₀
        (fun n u hu u' hu' e => ?_) ?_
      · rw [hpow, smul_left_cancel_iff] at e
        have hre := congrArg UpperHalfPlane.re e
        rw [trans_smul_re] at hre
        have h1 : |(n : ℝ) * t| < 1 * |t| := by
          rw [one_mul, abs_lt]
          constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
        rw [abs_mul, mul_lt_mul_iff_of_pos_right (abs_pos.2 ht), ← Int.cast_abs, ← Int.cast_one,
          Int.cast_lt, Int.abs_lt_one_iff] at h1
        rw [← e, h1, Int.cast_zero, zero_mul, trans_zero, one_smul]
      · rintro _ ⟨u, hu, rfl⟩
        exact image_subset_range _ _ (h ⟨u, ⟨u.im_pos, hu.2⟩, rfl⟩)
  rcases hup with h | h
  · exact ⟨y₁, fun w hw => h ⟨w, hw, rfl⟩⟩
  · exfalso
    refine hE.false_of_confined hq hcl
      ((isCompact_box |t| hy₀ y₁).image (continuous_const_smul g)) fun w hw => ?_
    set v := g⁻¹ • E w
    have hv : g • v = E w := smul_inv_smul g _
    have hlo : y₀ ≤ v.im := le_of_not_gt fun hlt =>
      disjoint_left.1 hdown ⟨v, ⟨v.im_pos, hlt⟩, hv⟩ ⟨w, hw, rfl⟩
    have hhi : v.im ≤ y₁ := le_of_not_gt fun hlt =>
      disjoint_left.1 h ⟨v, hlt, hv⟩ ⟨w, hw, rfl⟩
    refine ⟨-⌊v.re / t⌋, trans (((-⌊v.re / t⌋ : ℤ) : ℝ) * t) • v,
      ⟨?_, by rwa [trans_smul_im], by rwa [trans_smul_im]⟩, by simp only; rw [← hpow, hv]⟩
    have e : (trans (((-⌊v.re / t⌋ : ℤ) : ℝ) * t) • v).re = Int.fract (v.re / t) * t := by
      rw [trans_smul_re, Int.fract, Int.cast_neg, sub_mul, div_mul_cancel₀ _ ht]
      ring
    rw [e, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg t) (Int.fract_lt_one _).le

/-- An end with a hyperbolic turn is not closed. -/
theorem IsEndMap.not_isClosed_of_dil (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hp : IsUniformization Δ p) (hR : IsOpen R) {D : Set ℍ} (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) {g : SL(2, ℝ)} {t : ℝ} (ht : 0 < t)
    (hg : ∀ w : ℍ, γ • g • w = g • dil t • w) :
    ¬ IsClosed (E '' {w | w.1.re ≤ -Real.log 2}) := by
  intro hcl
  have hpow : ∀ (n : ℤ) (w : ℍ), γ ^ n • g • w = g • dil (n * t) • w := fun n w => by
    rw [zpow_smul_of_smul hg, dil_zpow]
  -- the half circle stays in a cone
  obtain ⟨k, hk⟩ := exists_cone_of_dil (Φ := (Homeomorph.smul g⁻¹ : ℍ ≃ₜ ℍ))
    (l := ⟨halfCircle E, continuous_halfCircle E⟩) (N := γ) hE.halfCircle_add_intCast (t := t)
    fun w => by
      simp only [Homeomorph.smul_apply]
      rw [inv_smul_eq_iff, ← hg, smul_inv_smul]
  simp only [Homeomorph.smul_apply] at hk
  have hlt : ∀ u : ℍ, k * u.im < (|k| + 1) * u.im := fun u =>
    mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self k) (lt_add_one _)) u.im_pos
  have hside : ∀ {σ : ℝ}, |σ| = 1 → Disjoint
      ((fun w : ℍ => g • w) '' {w : ℍ | (|k| + 1) * w.im < σ * w.re})
      (E '' {w | w.1.re < -Real.log 2}) := by
    intro σ hσ
    refine (hE.subset_or_disjoint hq hR hcl ?_ ?_).resolve_left fun h => ?_
    · refine IsPreconnected.image ?_ _ (continuous_const_smul g).continuousOn
      have h := isPreconnected_preimage_coe
        (K := {w : ℂ | 0 < w.im} ∩ {w | (|k| + 1) * w.im < σ * w.re}) ?_ fun w hw => hw.1
      · convert h using 1
        ext w
        simp [UpperHalfPlane.im_pos]
      · refine (convex_halfSpace_im_gt 0).inter ?_
        simpa [sub_pos] using convex_halfSpace_gt (𝕜 := ℝ)
          (σ • Complex.reLm - (|k| + 1) • Complex.imLm).isLinear (0 : ℝ)
    · rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ ⟨s, hs⟩
      have h1 := hk _ ⟨s, hs⟩
      rw [inv_smul_smul] at h1
      have h2 : σ * w.re ≤ |w.re| := by
        calc σ * w.re ≤ |σ * w.re| := le_abs_self _
          _ = |w.re| := by rw [abs_mul, hσ, one_mul]
      have h3 : (|k| + 1) * w.im < σ * w.re := hw
      exact lt_irrefl _ (((hlt w).trans h3).trans_le (h2.trans h1))
    · have he : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.2 (by linarith)
      refine hE.not_rectangle_subset hq hp hD hDsurj hDfin g
        (a := min σ (σ * Real.exp (2 * t))) (b := max σ (σ * Real.exp (2 * t))) ?_
        (show 0 < 1 / (|k| + 1) by positivity) (fun n u hu u' hu' e => ?_) ?_
      · rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
        · rw [one_mul, min_eq_left he.le, max_eq_right he.le]
          exact he
        · rw [neg_one_mul, min_eq_right (neg_le_neg he.le), max_eq_left (neg_le_neg he.le)]
          linarith
      · rw [hpow, smul_left_cancel_iff] at e
        have hre := congrArg UpperHalfPlane.re e
        rw [dil_smul_re] at hre
        have hbd : ∀ x ∈ Ioo (min σ (σ * Real.exp (2 * t))) (max σ (σ * Real.exp (2 * t))),
            1 < σ * x ∧ σ * x < Real.exp (2 * t) := fun x hx => by
          rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
          · rw [one_mul, min_eq_left he.le, max_eq_right he.le] at hx
            simpa using hx
          · rw [neg_one_mul, min_eq_right (neg_le_neg he.le),
              max_eq_left (neg_le_neg he.le)] at hx
            constructor <;> linarith [hx.1, hx.2]
        obtain ⟨h1, h2⟩ := hbd _ hu
        obtain ⟨h3, h4⟩ := hbd _ hu'
        have hn : (n : ℝ) = 0 := by
          have e' : σ * u'.re = Real.exp (2 * (n * t)) * (σ * u.re) := by rw [← hre]; ring
          have hlog := congrArg Real.log e'
          rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp] at hlog
          have l1 := Real.log_pos h1
          have l3 := Real.log_pos h3
          have l2 : Real.log (σ * u.re) < 2 * t := by
            rw [Real.log_lt_iff_lt_exp (by linarith)]; exact h2
          have l4 : Real.log (σ * u'.re) < 2 * t := by
            rw [Real.log_lt_iff_lt_exp (by linarith)]; exact h4
          have h5 : |(n : ℝ)| < 1 := by
            rw [abs_lt]
            constructor <;> nlinarith
          rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h5
          exact_mod_cast h5
        rw [← e, hn, zero_mul, dil_zero, one_smul]
      · rintro _ ⟨u, hu, rfl⟩
        refine image_subset_range _ _ (h ⟨u, ?_, rfl⟩)
        have h1 : (|k| + 1) * u.im < 1 := by
          have := hu.2
          rwa [lt_div_iff₀ (by positivity), mul_comm] at this
        refine h1.trans ?_
        rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
        · have := hu.1.1
          rw [one_mul, min_eq_left he.le] at this
          rwa [one_mul]
        · have := hu.1.2
          rw [neg_one_mul, max_eq_left (neg_le_neg he.le)] at this
          linarith
  refine hE.false_of_confined hq hcl ((isCompact_box ((|k| + 1) * Real.exp (2 * t)) one_pos
    (Real.exp (2 * t))).image (continuous_const_smul g)) fun w hw => ?_
  set v := g⁻¹ • E w
  have hv : g • v = E w := smul_inv_smul g _
  have hcone : |v.re| ≤ (|k| + 1) * v.im := by
    rw [abs_le']
    constructor <;> refine le_of_not_gt fun hlt' => ?_
    · exact disjoint_left.1 (hside (σ := 1) abs_one) ⟨v, by simpa using hlt', hv⟩ ⟨w, hw, rfl⟩
    · exact disjoint_left.1 (hside (σ := -1) (by simp)) ⟨v, by simpa using hlt', hv⟩ ⟨w, hw, rfl⟩
  set x := Real.log v.im / (2 * t)
  refine ⟨-⌊x⌋, dil (((-⌊x⌋ : ℤ) : ℝ) * t) • v, ?_, by simp only; rw [← hpow, hv]⟩
  have him : (dil (((-⌊x⌋ : ℤ) : ℝ) * t) • v).im = Real.exp (2 * t * Int.fract x) := by
    conv_rhs =>
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity : (2 * t) ≠ 0), sub_eq_add_neg,
        Real.exp_add, Real.exp_log v.im_pos]
    rw [dil_smul_im, mul_comm, Int.cast_neg]
    congr 2
    ring
  have hre : |(dil (((-⌊x⌋ : ℤ) : ℝ) * t) • v).re| ≤
      (|k| + 1) * (dil (((-⌊x⌋ : ℤ) : ℝ) * t) • v).im := by
    rw [dil_smul_re, dil_smul_im, abs_mul, Real.abs_exp]
    exact (mul_le_mul_of_nonneg_left hcone (Real.exp_pos _).le).trans_eq (by ring)
  rw [him] at hre
  have hmax : Real.exp (2 * t * Int.fract x) ≤ Real.exp (2 * t) := Real.exp_le_exp.2
    (mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le)
  refine ⟨hre.trans (mul_le_mul_of_nonneg_left hmax (by positivity)), ?_, by rwa [him]⟩
  rw [him]
  exact Real.one_le_exp (mul_nonneg (by positivity) (Int.fract_nonneg _))

variable [Finite κ] [T2Space S]
  (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R) (hconn : IsPreconnected R)
  (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))

include hp hc hR hconn hfree hfr

/-- Without a lift at the end the points over a closed disc form a closed set. -/
theorem IsEndMap.isClosed_image_re_le (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hno : ∀ (i : κ) (l : C(ℝ, ℍ)), (∀ s, p (l s) = turns (c i) s) → range l ⊆ frontier R →
      (∀ u ∈ range l, Tendsto q (𝓝[R] u) (𝓝 0)) → ¬ ∀ u ∈ range l, ∀ᶠ z in 𝓝[R] u, z ∈ range E)
    {a : ℝ} (ha : a < 0) :
    IsClosed (E '' {w | w.1.re ≤ a}) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hsub : E '' {w | w.1.re ≤ a} ⊆ R := by
    rintro _ ⟨w, -, rfl⟩
    exact hE.mem w
  have hval : ∀ x ∈ E '' {w | w.1.re ≤ a}, ‖q x‖ ≤ Real.exp a := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hE.apply_eq, Complex.norm_exp, Real.exp_le_exp]
    exact hw
  have hlt : Real.exp a < 1 := Real.exp_lt_one_iff.2 ha
  have hfreq : ∃ᶠ x in 𝓝[R] z, x ∈ E '' {w | w.1.re ≤ a} :=
    frequently_nhdsWithin_iff.2
      ((mem_closure_iff_frequently.1 hz).mono fun x hx => ⟨hx, hsub hx⟩)
  by_cases hzR : z ∈ R
  · have hle : ‖q z‖ ≤ Real.exp a := isClosed_Iic.mem_of_frequently_of_tendsto (hfreq.mono hval)
      (hq.continuousOn z hzR).norm
    set O := R ∩ q ⁻¹' Metric.ball 0 1
    have hO : IsOpen O := hq.continuousOn.isOpen_inter_preimage hR Metric.isOpen_ball
    have hzO : z ∈ O := ⟨hzR, mem_ball_zero_iff.2 (hle.trans_lt hlt)⟩
    obtain ⟨x, hxC, w, hw, rfl⟩ := mem_closure_iff_nhds.1 hz _
      (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzO))
    obtain ⟨v, rfl⟩ := hE.subset_range hq hR isPreconnected_connectedComponentIn
      (fun u hu => (connectedComponentIn_subset _ _ hu).1)
      (fun u hu => mem_ball_zero_iff.1 (connectedComponentIn_subset _ _ hu).2)
      ⟨E w, hxC, mem_range_self w⟩ (mem_connectedComponentIn hzO)
    refine ⟨v, ?_, rfl⟩
    rw [hE.apply_eq, Complex.norm_exp, Real.exp_le_exp] at hle
    exact hle
  · have hzfr : z ∈ frontier R := ⟨closure_mono hsub hz, fun h => hzR (interior_subset h)⟩
    obtain ⟨i, l, hl, hzl⟩ := exists_lift_of_mem hp (hfr z hzfr)
    have hlR : range l ⊆ frontier R := (exists_side_of_mem_frontier hp hc
      (fun j m hm => isLine_range_lift hp hc hm) hR hconn hfree hfr hl ⟨z, hzl, hzfr⟩).1
    have hloc : ∀ u ∈ range l, ∀ N ∈ 𝓝 u, ∃ B ⊆ N, B ∈ 𝓝 u ∧ IsPreconnected (B ∩ R) :=
      fun u hu N hN => exists_nhds_isPreconnected_inter hp hc hR hconn hfree hfr hl hlR hu hN
    obtain ⟨k, hk⟩ := hq.exists_tendsto hR (isPreconnected_range l.continuous) hlR hloc
    have h0 : k = 0 := by
      have hevk := NormedAddGroup.tendsto_nhds_zero.1 (hk z hzl) (min 1 (1 - Real.exp a))
        (lt_min one_pos (by linarith))
      obtain ⟨x, ⟨hx, hxR⟩, hxk⟩ :=
        ((hfreq.and_eventually self_mem_nhdsWithin).and_eventually hevk).exists
      have hq0 := (mem_twicePuncturedPlane.1 (hq.mem x hxR)).1
      fin_cases k
      · rfl
      · exfalso
        have h1 : ‖1 - q x‖ < 1 - Real.exp a := hxk.trans_le (min_le_right _ _)
        have h2 : 1 ≤ ‖q x‖ + ‖1 - q x‖ := by simpa using norm_add_le (q x) (1 - q x)
        linarith [hval x hx]
      · exfalso
        have h1 : ‖(q x)⁻¹‖ < 1 := hxk.trans_le (min_le_left _ _)
        rw [norm_inv] at h1
        have h2 := (inv_lt_one₀ (norm_pos_iff.2 hq0)).1 h1
        linarith [hval x hx]
    subst h0
    have hlim : ∀ u ∈ range l, Tendsto q (𝓝[R] u) (𝓝 0) := fun u hu => by
      simpa [toZero] using hk u hu
    obtain ⟨E', γ', hE', hev⟩ := hq.exists_endMap_of_tendsto hR (isPreconnected_range l.continuous)
      ⟨z, hzl⟩ hlR hloc hlim
    obtain ⟨x, hx, hx'⟩ := (hfreq.and_eventually (hev z hzl)).exists
    have heq := hE.range_eq hE' hq hR ⟨x, image_subset_range _ _ hx, hx'⟩
    exact absurd (heq ▸ hev) (hno i l hl hlR hlim)

/-- **One lift at an end.** Two boundary lifts with the same end map on their sides are equal. -/
theorem IsEndMap.range_eq_of_boundary_lift (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    {i j : κ} {l m : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s)
    (hm : ∀ s, p (m s) = turns (c j) s) (hlR : range l ⊆ frontier R) (hmR : range m ⊆ frontier R)
    (hlE : ∀ u ∈ range l, ∀ᶠ z in 𝓝[R] u, z ∈ range E)
    (hmE : ∀ u ∈ range m, ∀ᶠ z in 𝓝[R] u, z ∈ range E) : range l = range m := by
  obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
  obtain ⟨M, hM, hMm⟩ := exists_deck_lift hp hm
  obtain ⟨n, hn⟩ := hE.exists_deck_eq_zpow hp hc hR hconn hfree hfr hl hlR hq hlE hN hNl
  obtain ⟨n', hn'⟩ := hE.exists_deck_eq_zpow hp hc hR hconn hfree hfr hm hmR hq hmE hM hMm
  obtain ⟨-, g, t, ht, hg, k, hk⟩ := exists_axis_coordinate hp hc hl hN hNl
  -- a common power is a dilation along the axis of `l`
  obtain ⟨-, g', t', ht', hg', k', hk'⟩ := exists_axis_coordinate hp hc hm hM hMm
  have hnn : ∀ z : ℍ, M ^ n • z = N ^ n' • z := fun z => by
    have e : ∀ (a : SL(2, ℝ)) (b : ℤ), (∀ z : ℍ, a • z = γ ^ b • z) → ∀ (r : ℤ) (z : ℍ),
        a ^ r • z = γ ^ (b * r) • z := fun a b hab r z => by
      have := zpow_smul_of_smul (g := a) (c := 1) (h := γ ^ b) (fun w => by simp [hab]) r z
      rwa [one_smul, one_smul, ← zpow_mul] at this
    rw [e M n' hn', e N n hn, mul_comm]
  have hn0 : (n : ℝ) ≠ 0 := fun h0 => by
    rw [Int.cast_eq_zero] at h0
    exact deck_smul_ne hp hc hl hN hNl (l 0) (by rw [hn, h0, zpow_zero, one_smul])
  have hn0' : (n' : ℝ) ≠ 0 := fun h0 => by
    rw [Int.cast_eq_zero] at h0
    exact deck_smul_ne hp hc hm hM hMm (m 0) (by rw [hn', h0, zpow_zero, one_smul])
  -- the lift `m` follows the axis of `l`
  obtain ⟨M', hM', hMm'⟩ : ∃ M' ∈ Δ, ∀ (r : ℤ) (s : ℝ), m (s + r * n) = M' ^ r • m s :=
    ⟨M ^ n, Δ.zpow_mem hM n, fun r s => by
      rw [← zpow_mul, mul_comm n r, ← hMm]
      push_cast
      rfl⟩
  have hMn : ∀ w : ℍ, M ^ n • g • w = g • dil (n' * t) • w := fun w => by
    rw [hnn, zpow_smul_of_smul hg, dil_zpow]
  let m' : C(ℝ, ℍ) := ⟨fun s => m (n * s), m.continuous.comp (continuous_const.mul continuous_id)⟩
  obtain ⟨K, hK⟩ := exists_cone_of_dil (Φ := (Homeomorph.smul g⁻¹ : ℍ ≃ₜ ℍ)) (l := m') (N := M ^ n)
    (fun r s => by
      show m ((n : ℝ) * (s + r)) = (M ^ n) ^ r • m (n * s)
      rw [← zpow_mul, ← hMm]
      push_cast
      ring_nf) (t := n' * t) fun w => by
      simp only [Homeomorph.smul_apply]
      rw [inv_smul_eq_iff, ← hMn, smul_inv_smul]
  refine range_eq_of_axis hp hc hl hm hk (k' := K) fun z hz => ?_
  obtain ⟨s, rfl⟩ := hz
  have := hK (m s) ⟨s / n, by show m ((n : ℝ) * (s / n)) = m s; rw [mul_div_cancel₀ s hn0]⟩
  simpa using this

/-- **Cusp or boundary lift.** The turn of an end map is a parabolic whose horoball the end map
holds, or it is the deck element, or the inverse deck element, of a boundary lift at the end. -/
theorem IsEndMap.exists_translation_or_lift (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    {D : Set ℍ} (hD : MeasurableSet D) (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) :
    (∃ (g : SL(2, ℝ)) (t : ℝ), t ≠ 0 ∧ (∀ w : ℍ, γ • g • w = g • trans t • w) ∧
      ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → g • w ∈ E '' {w | w.1.re < -Real.log 2}) ∨
    ∃ (i : κ) (l : C(ℝ, ℍ)) (N : SL(2, ℝ)), (∀ s, p (l s) = turns (c i) s) ∧
      range l ⊆ frontier R ∧ N ∈ Δ ∧ (∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) ∧
      (∀ u ∈ range l, Tendsto q (𝓝[R] u) (𝓝 0)) ∧
      (∀ u ∈ range l, ∀ᶠ z in 𝓝[R] u, z ∈ range E) ∧
      ((∀ z : ℍ, γ • z = N • z) ∨ ∀ z : ℍ, γ • z = N⁻¹ • z) := by
  have hlog : -Real.log 2 < 0 := neg_lt_zero.2 (Real.log_pos one_lt_two)
  obtain ⟨g, ⟨t, ht, hg⟩ | ⟨t, ht, hg⟩⟩ :=
    exists_translation_or_dilation (hE.smul_ne hq hp hc hR hfree hfr)
  · refine Or.inl ⟨g, t, ht, hg, hE.exists_horoball_subset hq hp hR hD hDsurj hDfin
      (hE.isClosed_image_re_le hp hc hR hconn hfree hfr hq (fun i l hl hlR _ hev => ?_) hlog) ht hg⟩
    obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
    obtain ⟨n, hn⟩ := hE.exists_deck_eq_zpow hp hc hR hconn hfree hfr hl hlR hq hev hN hNl
    have h2 := (exists_axis_coordinate hp hc hl hN hNl).1
    rw [abs_trace_eq_two_of_trans (g := g) (t := n * t) fun w => by
      rw [hn, zpow_smul_of_smul hg, trans_zpow]] at h2
    exact lt_irrefl 2 h2
  · obtain ⟨g, t, ht, hg⟩ : ∃ (g' : SL(2, ℝ)) (t' : ℝ), 0 < t' ∧
        ∀ w : ℍ, γ • g' • w = g' • dil t' • w := by
      rcases lt_or_gt_of_ne ht with h | h
      · refine ⟨g * axisFlip, -t, neg_pos.2 h, fun w => ?_⟩
        rw [mul_smul, hg, mul_smul, axisFlip_smul_dil (-t), neg_neg]
      · exact ⟨g, t, h, hg⟩
    obtain ⟨i, l, hl, hlR, hlim, hev⟩ : ∃ (i : κ) (l : C(ℝ, ℍ)), (∀ s, p (l s) = turns (c i) s) ∧
        range l ⊆ frontier R ∧ (∀ u ∈ range l, Tendsto q (𝓝[R] u) (𝓝 0)) ∧
        ∀ u ∈ range l, ∀ᶠ z in 𝓝[R] u, z ∈ range E := by
      by_contra hcon
      exact hE.not_isClosed_of_dil hq hp hR hD hDsurj hDfin ht hg
        (hE.isClosed_image_re_le hp hc hR hconn hfree hfr hq
          (fun i l hl hlR hlim hev => hcon ⟨i, l, hl, hlR, hlim, hev⟩) hlog)
    obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
    refine Or.inr ⟨i, l, N, hl, hlR, hN, hNl, hlim, hev, ?_⟩
    obtain ⟨n, hn⟩ := hE.exists_deck_eq_zpow hp hc hR hconn hfree hfr hl hlR hq hev hN hNl
    have hNg : ∀ w : ℍ, N • g • w = g • dil (n * t) • w := fun w => by
      rw [hn, zpow_smul_of_smul hg, dil_zpow]
    obtain ⟨k, hk⟩ := exists_cone_of_dil (Φ := (Homeomorph.smul g⁻¹ : ℍ ≃ₜ ℍ)) hNl (t := n * t)
      fun w => by
        simp only [Homeomorph.smul_apply]
        rw [inv_smul_eq_iff, ← hNg, smul_inv_smul]
    simp only [Homeomorph.smul_apply] at hk
    obtain ⟨j, hj, hjz⟩ := exists_zpow_of_dil hp hc hl hN hNl hNg hk hE.mem_group hg
    have h1 : j * n = 1 := by
      have : ((j * n : ℤ) : ℝ) * t = 1 * t := by push_cast; linarith
      exact_mod_cast mul_right_cancel₀ ht.ne' this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
    · exact Or.inl fun z => by simpa using hjz z
    · exact Or.inr fun z => by simpa using hjz z

end Teichmuller
