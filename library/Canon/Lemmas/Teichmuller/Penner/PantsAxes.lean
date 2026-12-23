/-
The axes of the curves of a pants system.
-/
import Canon.Lemmas.Teichmuller.Penner.PantsLens
import Canon.Lemmas.Topology.DiscInterlaced

/-!
# Axes of the lifts

Every lift of a curve of a pants system follows the axis of its deck element, which is
hyperbolic; no other lift follows that axis, and the ends of two different axes are neither
shared nor linked.

* `Teichmuller.exists_axis_coordinate`: **the axis of a lift**.
* `Teichmuller.exists_zpow_of_dil`: **the elements along an axis are powers**.
* `Teichmuller.range_eq_of_axis`: one lift for each axis.
* `Teichmuller.axes_unlinked`: **different axes are unlinked**.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Teichmuller

/-- The half-turn about `i`. -/
def axisFlip : SL(2, ℝ) := slMk 0 (-1) 1 0 (by ring)

/-- The half-turn sends `w` to `-1/w`. -/
theorem axisFlip_smul_coe (w : ℍ) : ((axisFlip • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
  rw [sl2_smul_coe]
  simp [axisFlip, coe_slMk]

/-- The half-turn reverses the dilations. -/
theorem axisFlip_smul_dil (t : ℝ) (w : ℍ) :
    axisFlip • dil t • w = dil (-t) • axisFlip • w := by
  apply UpperHalfPlane.ext
  rw [axisFlip_smul_coe, dil_smul_coe, dil_smul_coe, axisFlip_smul_coe, mul_neg, Real.exp_neg]
  push_cast
  field_simp

/-- The half-turn is its own inverse on the half-plane. -/
theorem axisFlip_smul_axisFlip (w : ℍ) : axisFlip • axisFlip • w = w := by
  apply UpperHalfPlane.ext
  rw [axisFlip_smul_coe, axisFlip_smul_coe]
  field_simp [w.ne_zero]

/-- The half-turn preserves the cones. -/
theorem abs_re_div_im_axisFlip (w : ℍ) :
    |(axisFlip • w).re / (axisFlip • w).im| = |w.re / w.im| := by
  rw [re_div_im_smul]
  simp [axisFlip, coe_slMk, abs_div, abs_neg]

/-- The half-turn keeps each cone. -/
theorem abs_re_axisFlip_le {w : ℍ} {k : ℝ} (h : |w.re| ≤ k * w.im) :
    |(axisFlip • w).re| ≤ k * (axisFlip • w).im := by
  have e := abs_re_div_im_axisFlip w
  rw [abs_div, abs_div, abs_of_pos (axisFlip • w).im_pos, abs_of_pos w.im_pos,
    div_eq_iff (axisFlip • w).im_ne_zero] at e
  rw [e]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ w.im_pos).2 h) (axisFlip • w).im_pos.le

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)}

/-- Conjugate powers in a coordinate. -/
theorem coord_zpow_smul (g γ : SL(2, ℝ)) (n : ℤ) (z : ℍ) :
    g⁻¹ • γ ^ n • z = (g⁻¹ * γ * g) ^ n • g⁻¹ • z := by
  have key : ∀ w : ℍ, γ • g • w = g • (g⁻¹ * γ * g) • w := fun w => by
    rw [mul_smul, mul_smul, smul_inv_smul]
  have := zpow_smul_of_smul key n (g⁻¹ • z)
  rw [smul_inv_smul] at this
  rw [this, inv_smul_smul]

/-- A Möbius coordinate is adapted to the cones. -/
theorem isConeCoordinate_smul (Δ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) :
    IsConeCoordinate Δ (Homeomorph.smul g⁻¹ : ℍ ≃ₜ ℍ) := by
  intro γ _ hfix z k h
  simp only [Homeomorph.smul_apply] at h ⊢
  have hfix' : ∀ w : ℍ, (g⁻¹ * γ * g) • w ≠ w := fun w e => hfix (g • w) (by
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at e
    exact e)
  obtain ⟨t, ht, e⟩ := exists_dil_of_orbit_cone hfix' (z := g⁻¹ • z) (k := k) fun n => by
    rw [← coord_zpow_smul]
    exact h n
  exact ⟨t, ht, fun w => by rw [← e, mul_smul, mul_smul, smul_inv_smul]⟩

/-- An element acting as a dilation by `t ≠ 0` is hyperbolic. -/
theorem two_lt_abs_trace_of_dil {γ g : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0)
    (h : ∀ w : ℍ, γ • g • w = g • dil t • w) : 2 < |γ 0 0 + γ 1 1| := by
  obtain ⟨M, hM⟩ : ∃ M, γ = g * M * g⁻¹ := ⟨g⁻¹ * γ * g, by group⟩
  have hfix : ∀ w : ℍ, ((dil t)⁻¹ * M) • w = w := fun w => by
    have := h w
    rw [hM, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at this
    rw [mul_smul, this, inv_smul_smul]
  have htr : γ 0 0 + γ 1 1 = M 0 0 + M 1 1 := by
    rw [← Matrix.trace_fin_two (γ : Matrix (Fin 2) (Fin 2) ℝ),
      ← Matrix.trace_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ), hM,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [htr]
  have hd : 2 < Real.exp t + Real.exp (-t) := by
    have := Real.add_one_lt_exp ht
    have := Real.add_one_lt_exp (neg_ne_zero.2 ht)
    linarith
  rcases sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I (Eventually.of_forall hfix)
    with e | e
  · rw [inv_mul_eq_one] at e
    rw [← e]
    simpa [dil_apply, abs_of_pos (add_pos (Real.exp_pos t) (Real.exp_pos (-t)))] using hd
  · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e
    rw [e]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, dil_apply]
    rw [← neg_add, abs_neg]
    simpa [abs_of_pos (add_pos (Real.exp_pos t) (Real.exp_pos (-t)))] using hd

variable [Finite κ] [T2Space S]

/-- **The axis of a lift.** The deck element of a lift is hyperbolic, a dilation in some
coordinate, in which the lift stays in a cone about the axis. -/
theorem exists_axis_coordinate (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ}
    {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) {N : SL(2, ℝ)} (hN : N ∈ Δ)
    (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) :
    2 < |N 0 0 + N 1 1| ∧ ∃ (g : SL(2, ℝ)) (t : ℝ), 0 < t ∧
      (∀ w : ℍ, N • g • w = g • dil t • w) ∧
      ∃ k : ℝ, ∀ z ∈ range l, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im := by
  obtain ⟨q, ⟨t, ht, hq⟩ | ⟨t, ht, hq⟩⟩ :=
    exists_translation_or_dilation (deck_smul_ne hp hc hl hN hNl)
  · exfalso
    set Φ : ℍ ≃ₜ ℍ := (Homeomorph.smul q⁻¹ : ℍ ≃ₜ ℍ).trans bandHomeomorph
    have hΦN : ∀ w : ℍ, Φ (N • w) = dil (t / 2) • Φ w := fun w => by
      have := hq (q⁻¹ • w)
      rw [smul_inv_smul] at this
      simp only [Φ, Homeomorph.trans_apply, Homeomorph.smul_apply]
      rw [this, inv_smul_smul, bandHomeomorph_trans]
    have hside : ∀ γ ∈ Δ, (∀ z : ℍ, γ • z ≠ z) → ∀ (z : ℍ) (k : ℝ),
        (∀ n : ℤ, -(k * (Φ (γ ^ n • z)).im) ≤ (Φ (γ ^ n • z)).re) →
          ∃ s : ℝ, s ≠ 0 ∧ ∀ w : ℍ, Φ (γ • w) = dil s • Φ w := by
      intro γ _ hfix z k h
      simp only [Φ, Homeomorph.trans_apply, Homeomorph.smul_apply] at h ⊢
      have hfix' : ∀ w : ℍ, (q⁻¹ * γ * q) • w ≠ w := fun w e => hfix (q • w) (by
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at e
        exact e)
      obtain ⟨s, hs, e⟩ := exists_trans_of_orbit_im hfix' (z := q⁻¹ • z) (Real.exp_pos (-k))
        fun n => by
          rw [← coord_zpow_smul, ← Real.le_log_iff_exp_le (UpperHalfPlane.im_pos _)]
          have := h n
          rw [bandHomeomorph_re, mul_comm k, ← mul_neg] at this
          exact le_of_mul_le_mul_left this (UpperHalfPlane.im_pos _)
      refine ⟨s / 2, div_ne_zero hs two_ne_zero, fun w => ?_⟩
      rw [← bandHomeomorph_trans, ← e, mul_smul, mul_smul, smul_inv_smul]
    have hcone : IsConeCoordinate Δ Φ := fun γ hγ hfix z k h => hside γ hγ hfix z k fun n =>
      neg_le_of_abs_le (h n)
    obtain ⟨k, hk⟩ := exists_cone_of_dil hNl hΦN
    exact false_of_cone_side hp hc hcone hside hl hk
  · obtain ⟨g, s, hs, hg⟩ : ∃ (g : SL(2, ℝ)) (s : ℝ), 0 < s ∧
        ∀ w : ℍ, N • g • w = g • dil s • w := by
      rcases lt_or_gt_of_ne ht with h | h
      · refine ⟨q * axisFlip, -t, neg_pos.2 h, fun w => ?_⟩
        rw [mul_smul, hq, mul_smul, axisFlip_smul_dil (-t), neg_neg]
      · exact ⟨q, t, h, hq⟩
    refine ⟨two_lt_abs_trace_of_dil ht hq, g, s, hs, hg, ?_⟩
    refine exists_cone_of_dil (Φ := (Homeomorph.smul g⁻¹ : ℍ ≃ₜ ℍ)) hNl (t := s) fun w => ?_
    have := hg (g⁻¹ • w)
    rw [smul_inv_smul] at this
    simp only [Homeomorph.smul_apply]
    rw [this, inv_smul_smul]

/-- One lift for each axis: two lifts in cones about one axis are equal. -/
theorem range_eq_of_axis (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i j : κ}
    {l m : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) (hm : ∀ s, p (m s) = turns (c j) s)
    {g : SL(2, ℝ)} {k k' : ℝ} (hk : ∀ z ∈ range l, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im)
    (hk' : ∀ z ∈ range m, |(g⁻¹ • z).re| ≤ k' * (g⁻¹ • z).im) : range l = range m :=
  range_eq_of_cone hp hc (isConeCoordinate_smul Δ g) hl hm hk hk'

/-- **The elements along an axis are powers.** An element that keeps both ends of the axis of a
lift acts as a power of its deck element. -/
theorem exists_zpow_of_dil (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ}
    {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) {N : SL(2, ℝ)} (hN : N ∈ Δ)
    (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) {g : SL(2, ℝ)} {t : ℝ}
    (hg : ∀ w : ℍ, N • g • w = g • dil t • w) {k : ℝ}
    (hk : ∀ z ∈ range l, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im) {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) {s : ℝ}
    (hs : ∀ w : ℍ, γ • g • w = g • dil s • w) :
    ∃ n : ℤ, s = n * t ∧ ∀ z : ℍ, γ • z = N ^ n • z := by
  obtain ⟨m, hm, hml⟩ := exists_lift_smul hp hl hγ
  have hk' : ∀ z ∈ range m, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im := by
    rintro _ ⟨u, rfl⟩
    have e : g⁻¹ • m u = dil s • g⁻¹ • l u := by
      rw [hml, inv_smul_eq_iff, ← hs, smul_inv_smul]
    rw [e, dil_smul_re, dil_smul_im, abs_mul, Real.abs_exp, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hk _ (mem_range_self u)) (Real.exp_pos _).le
  have heq := range_eq_of_axis hp hc hl hm hk hk'
  obtain ⟨n, hn⟩ := exists_zpow_of_smul_mem_range hp hc hl hN hNl hγ (s := 0) (by
    rw [heq, ← hml]
    exact mem_range_self 0)
  refine ⟨n, ?_, hn⟩
  have h1 := hn (g • UpperHalfPlane.I)
  rw [hs, zpow_smul_of_smul hg, dil_zpow, smul_left_cancel_iff] at h1
  have h2 := congrArg UpperHalfPlane.im h1
  rw [dil_smul_im, dil_smul_im, UpperHalfPlane.I_im, mul_one, mul_one, Real.exp_eq_exp] at h2
  linarith

/-- Two axes of lifts that share an end share both. -/
theorem upperRight_eq_zero_of_lowerLeft_eq_zero (hp : IsUniformization Δ p) {N M : SL(2, ℝ)}
    (hN : N ∈ Δ) (hM : M ∈ Δ) {g q : SL(2, ℝ)} {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0)
    (hNg : ∀ w : ℍ, N • g • w = g • dil t • w) (hMq : ∀ w : ℍ, M • q • w = q • dil s • w)
    (h : (g⁻¹ * q) 1 0 = 0) : (g⁻¹ * q) 0 1 = 0 := by
  have hd := sl2_det (g⁻¹ * q)
  rw [h, mul_zero, sub_zero] at hd
  set a := (g⁻¹ * q) 0 0
  set b := (g⁻¹ * q) 0 1
  set d := (g⁻¹ * q) 1 1
  by_contra hb
  have hd0 : d ≠ 0 := fun e => by rw [e, mul_zero] at hd; exact zero_ne_one hd
  have haff : ∀ w : ℍ, (((g⁻¹ * q) • w : ℍ) : ℂ) = (a * w + b) / d := fun w => by
    rw [sl2_smul_coe, h, Complex.ofReal_zero, zero_mul, zero_add]
  set μ := Real.exp (2 * s)
  set β := b / d * (1 - μ)
  have hμ : μ ≠ 1 := fun e => hs (by rw [Real.exp_eq_one_iff] at e; linarith)
  have hβ : β ≠ 0 := mul_ne_zero (div_ne_zero hb hd0) (sub_ne_zero.2 hμ.symm)
  have hMg : ∀ u : ℍ, ((g⁻¹ • M • g • u : ℍ) : ℂ) = μ * u + β := fun u => by
    obtain ⟨w, rfl⟩ : ∃ w, (g⁻¹ * q) • w = u := ⟨(g⁻¹ * q)⁻¹ • u, smul_inv_smul _ _⟩
    rw [show g • (g⁻¹ * q) • w = q • w by rw [mul_smul, smul_inv_smul], hMq,
      show g⁻¹ • q • dil s • w = (g⁻¹ * q) • dil s • w from (mul_smul _ _ _).symm, haff, haff,
      dil_smul_coe]
    have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd0
    simp only [β, μ]
    push_cast
    field_simp
    ring
  have hpow : ∀ (n : ℤ), ((g⁻¹ • (N ^ n * M * N ^ (-n)) • g • UpperHalfPlane.I : ℍ) : ℂ) =
      μ * Complex.I + Real.exp (2 * (n * t)) * β := fun n => by
    have hN' := zpow_smul_of_smul hNg
    rw [mul_smul, mul_smul, hN' (-n), dil_zpow]
    obtain ⟨v, hv⟩ : ∃ v, M • g • dil (((-n : ℤ) : ℝ) * t) • UpperHalfPlane.I = g • v :=
      ⟨g⁻¹ • _, (smul_inv_smul g _).symm⟩
    have hv' : g⁻¹ • M • g • dil (((-n : ℤ) : ℝ) * t) • UpperHalfPlane.I = v := by
      rw [hv, inv_smul_smul]
    rw [hv, hN' n, dil_zpow, inv_smul_smul, dil_smul_coe, ← hv', hMg, dil_smul_coe,
      UpperHalfPlane.coe_I]
    push_cast
    rw [mul_add, neg_mul, mul_neg, Complex.exp_neg]
    field_simp
  set mm : ℕ → ℤ := fun n => if t < 0 then (n : ℤ) else -(n : ℤ)
  have hmm : Function.Injective mm := fun a b e => by
    simp only [mm] at e
    split_ifs at e <;> omega
  have hle : ∀ n, Real.exp (2 * (mm n * t)) ≤ 1 := fun n => by
    rw [Real.exp_le_one_iff]
    simp only [mm]
    split_ifs with h'
    · push_cast
      nlinarith [n.cast_nonneg (α := ℝ)]
    · push_cast
      nlinarith [n.cast_nonneg (α := ℝ), not_lt.1 h']
  have hK : IsCompact {w : ℍ | |w.re| ≤ |β| ∧ μ ≤ w.im ∧ w.im ≤ μ} :=
    isCompact_box _ (Real.exp_pos _) _
  have hfib : ∀ n, (N ^ mm n * M * N ^ (-mm n)) ∈ Δ := fun n =>
    Δ.mul_mem (Δ.mul_mem (Δ.zpow_mem hN _) hM) (Δ.zpow_mem hN _)
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hfin : ((fun w => g • w) '' {w : ℍ | |w.re| ≤ |β| ∧ μ ≤ w.im ∧ w.im ≤ μ} ∩
      p ⁻¹' {p (g • UpperHalfPlane.I)}).Finite :=
    ((hK.image (continuous_const_smul g)).inter_right
      (isClosed_singleton.preimage cov.continuous)).finite
      ((IsDiscrete.mk (cov (p (g • UpperHalfPlane.I))).discreteTopology_fiber).mono
        inter_subset_right)
  have hmem : ∀ n, (N ^ mm n * M * N ^ (-mm n)) • g • UpperHalfPlane.I ∈
      (fun w => g • w) '' {w : ℍ | |w.re| ≤ |β| ∧ μ ≤ w.im ∧ w.im ≤ μ} ∩
        p ⁻¹' {p (g • UpperHalfPlane.I)} := fun n => by
    refine ⟨⟨g⁻¹ • (N ^ mm n * M * N ^ (-mm n)) • g • UpperHalfPlane.I, ?_,
      smul_inv_smul g _⟩, hp.apply_smul (hfib n) _⟩
    have hre := congrArg Complex.re (hpow (mm n))
    have him := congrArg Complex.im (hpow (mm n))
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      zero_add, Complex.ofReal_re, Complex.ofReal_im, add_zero, mul_one] at hre him
    refine ⟨?_, him.ge, him.le⟩
    rw [hre, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_left (abs_nonneg _) (hle n)
  have := hfin.to_subtype
  obtain ⟨n, n', hne, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ =>
    (⟨_, hmem n⟩ : ↥((fun w => g • w) '' {w : ℍ | |w.re| ≤ |β| ∧ μ ≤ w.im ∧ w.im ≤ μ} ∩
      p ⁻¹' {p (g • UpperHalfPlane.I)})))
  have e' : ((g⁻¹ • (N ^ mm n * M * N ^ (-mm n)) • g • UpperHalfPlane.I : ℍ) : ℂ) =
      ((g⁻¹ • (N ^ mm n' * M * N ^ (-mm n')) • g • UpperHalfPlane.I : ℍ) : ℂ) :=
    congrArg (fun w : ℍ => ((g⁻¹ • w : ℍ) : ℂ)) (congrArg Subtype.val e)
  rw [hpow, hpow, add_right_inj] at e'
  have h3 := mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hβ) e'
  rw [Complex.ofReal_inj, Real.exp_eq_exp, mul_right_inj' two_ne_zero, mul_left_inj' ht,
    Int.cast_inj] at h3
  exact hne (hmm h3)

/-- A cone about one axis is a cone about an axis with the same two ends. -/
theorem abs_re_smul_le_of_diagonal {h : SL(2, ℝ)} (h01 : h 0 1 = 0) (h10 : h 1 0 = 0) {w : ℍ}
    {k : ℝ} (hw : |w.re| ≤ k * w.im) : |(h • w).re| ≤ k * (h • w).im := by
  have e := re_div_im_smul h w
  have hd := sl2_det h
  rw [h01, h10] at e
  rw [h01, zero_mul, sub_zero] at hd
  have : (h • w).re / (h • w).im = w.re / w.im := by
    rw [e]
    congr 1
    linear_combination w.re * hd
  rw [div_eq_iff (h • w).im_ne_zero] at this
  rw [this, abs_mul, abs_of_pos (h • w).im_pos, abs_div, abs_of_pos w.im_pos]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ w.im_pos).2 hw) (h • w).im_pos.le

/-- **Different axes are unlinked.** The ends of the axis of one lift are neither the ends of the
axis of another lift nor separated by them. -/
theorem axes_unlinked (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i j : κ} {l m : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) (hm : ∀ s, p (m s) = turns (c j) s)
    (hlm : range l ≠ range m) {N M : SL(2, ℝ)} (hN : N ∈ Δ) (hM : M ∈ Δ) {g q : SL(2, ℝ)}
    {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (hNg : ∀ w : ℍ, N • g • w = g • dil t • w)
    (hMq : ∀ w : ℍ, M • q • w = q • dil s • w) {k k' : ℝ}
    (hk : ∀ z ∈ range l, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im)
    (hk' : ∀ z ∈ range m, |(q⁻¹ • z).re| ≤ k' * (q⁻¹ • z).im) :
    0 < (g⁻¹ * q) 0 0 * (g⁻¹ * q) 0 1 * (g⁻¹ * q) 1 0 * (g⁻¹ * q) 1 1 := by
  -- no end is shared
  have hlast : ∀ (g' q' : SL(2, ℝ)) (t' s' : ℝ), t' ≠ 0 → s' ≠ 0 →
      (∀ w : ℍ, N • g' • w = g' • dil t' • w) → (∀ w : ℍ, M • q' • w = q' • dil s' • w) →
      (∀ z ∈ range l, |(g'⁻¹ • z).re| ≤ k * (g'⁻¹ • z).im) →
      (∀ z ∈ range m, |(q'⁻¹ • z).re| ≤ k' * (q'⁻¹ • z).im) → (g'⁻¹ * q') 1 0 ≠ 0 := by
    intro g' q' t' s' ht' hs' hg' hq' hkl hkm h
    have h01 := upperRight_eq_zero_of_lowerLeft_eq_zero hp hN hM ht' hs' hg' hq' h
    refine hlm (range_eq_of_axis hp hc hl hm hkl (k' := k') fun z hz => ?_)
    have := abs_re_smul_le_of_diagonal h01 h (hkm z hz)
    rwa [mul_smul, smul_inv_smul] at this
  have hflip : ∀ (r : SL(2, ℝ)) (P : SL(2, ℝ)) (u : ℝ), (∀ w : ℍ, P • r • w = r • dil u • w) →
      ∀ w : ℍ, P • (r * axisFlip) • w = (r * axisFlip) • dil (-u) • w := fun r P u h w => by
    rw [mul_smul, h, mul_smul, axisFlip_smul_dil, neg_neg]
  have hflipk : ∀ (r : SL(2, ℝ)) (k₀ : ℝ) (z : ℍ), |(r⁻¹ • z).re| ≤ k₀ * (r⁻¹ • z).im →
      |((r * axisFlip)⁻¹ • z).re| ≤ k₀ * ((r * axisFlip)⁻¹ • z).im := fun r k₀ z h => by
    have e : (r * axisFlip)⁻¹ • z = axisFlip • r⁻¹ • z := by
      rw [inv_smul_eq_iff, mul_smul, axisFlip_smul_axisFlip, smul_inv_smul]
    rw [e]
    exact abs_re_axisFlip_le h
  set h := g⁻¹ * q with hh
  have h10 : h 1 0 ≠ 0 := hlast g q t s ht hs hNg hMq hk hk'
  have h11 : h 1 1 ≠ 0 := fun e => hlast g (q * axisFlip) t (-s) ht (neg_ne_zero.2 hs) hNg
    (hflip q M s hMq) hk (fun z hz => hflipk q k' z (hk' z hz)) (by
      rw [← mul_assoc, ← hh, Matrix.SpecialLinearGroup.coe_mul]
      simp [axisFlip, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two, e])
  have hfi : ((g * axisFlip)⁻¹ * q) = axisFlip⁻¹ * h := by rw [hh, mul_inv_rev, mul_assoc]
  have h00 : h 0 0 ≠ 0 := fun e => hlast (g * axisFlip) q (-t) s (neg_ne_zero.2 ht) hs
    (hflip g N t hNg) hMq (fun z hz => hflipk g k z (hk z hz)) hk' (by
      rw [hfi, Matrix.SpecialLinearGroup.coe_mul]
      simp [axisFlip, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, e])
  have h01 : h 0 1 ≠ 0 := fun e => hlast (g * axisFlip) (q * axisFlip) (-t) (-s)
    (neg_ne_zero.2 ht) (neg_ne_zero.2 hs) (hflip g N t hNg) (hflip q M s hMq)
    (fun z hz => hflipk g k z (hk z hz)) (fun z hz => hflipk q k' z (hk' z hz)) (by
      rw [← mul_assoc, hfi, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      simp [axisFlip, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct, e])
  by_contra hneg
  have hlt : h 0 0 * h 0 1 * h 1 0 * h 1 1 < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero (mul_ne_zero (mul_ne_zero h00 h01) h10) h11)
  -- linked ends would force the lifts to meet
  set a := h 0 0
  set b := h 0 1
  set c' := h 1 0
  set d := h 1 1
  have hd := sl2_det h
  let N₁ : ℂ → ℂ := fun w => (a : ℂ) * (Complex.I * (1 + w)) + (b : ℂ) * (1 - w)
  let N₂ : ℂ → ℂ := fun w => (c' : ℂ) * (Complex.I * (1 + w)) + (d : ℂ) * (1 - w)
  let T : ℂ → ℂ := fun w => (N₁ w - Complex.I * N₂ w) / (N₁ w + Complex.I * N₂ w)
  have hden : ∀ w : ℂ, ‖w‖ ≤ 1 → N₁ w + Complex.I * N₂ w ≠ 0 := by
    intro w hw e
    set A : ℂ := Complex.I * ((a : ℂ) + (c' : ℂ) * Complex.I)
    set B : ℂ := (b : ℂ) + (d : ℂ) * Complex.I
    have e' : w * (A - B) = -(A + B) := by
      simp only [A, B, N₁, N₂] at e ⊢
      linear_combination e
    have hsq : Complex.normSq (A - B) < Complex.normSq (A + B) := by
      simp [A, B, Complex.normSq_apply]
      nlinarith
    have hn := congrArg Complex.normSq e'
    rw [Complex.normSq_mul, Complex.normSq_neg] at hn
    have hw' : Complex.normSq w ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg w) hw
    nlinarith [Complex.normSq_nonneg (A - B)]
  have hT : ∀ v : ℍ, T (horoCayley v) = horoCayley (h • v) := by
    intro v
    have hv := coe_add_I_ne_zero v
    have hN1 : N₁ (horoCayley v) =
        2 * Complex.I / ((v : ℂ) + Complex.I) * ((a : ℂ) * v + b) := by
      simp only [N₁, horoCayley]
      field_simp
      ring
    have hN2 : N₂ (horoCayley v) =
        2 * Complex.I / ((v : ℂ) + Complex.I) * ((c' : ℂ) * v + d) := by
      simp only [N₂, horoCayley]
      field_simp
      ring
    have hcd : (c' : ℂ) * v + d ≠ 0 := fun e => by
      have := congrArg Complex.im e
      simp at this
      exact this.elim h10 v.im_ne_zero
    show T _ = (((h • v : ℍ) : ℂ) - Complex.I) / (((h • v : ℍ) : ℂ) + Complex.I)
    rw [sl2_smul_coe, div_sub' hcd, div_add' _ _ _ hcd, div_div_div_cancel_right₀ hcd]
    simp only [T, hN1, hN2]
    rw [mul_left_comm Complex.I, ← mul_sub, ← mul_add, mul_div_mul_left _ _
      (div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hv)]
    simp only [a, b, c', d]
    ring_nf
  have hTneg : T (-1) = ((b / d : ℝ) - Complex.I) / ((b / d : ℝ) + Complex.I) := by
    have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h11
    simp only [T, N₁, N₂]
    push_cast
    rw [div_sub' this, div_add' _ _ _ this, div_div_div_cancel_right₀ this,
      show (b : ℂ) - (d : ℂ) * Complex.I = (b : ℂ) - Complex.I * d by ring,
      show (b : ℂ) + Complex.I * (d : ℂ) = (b : ℂ) + Complex.I * d from rfl,
      ← mul_div_mul_left ((b : ℂ) - Complex.I * d) ((b : ℂ) + Complex.I * d) (two_ne_zero' ℂ)]
    congr 1 <;> ring
  have hTone : T 1 = ((a / c' : ℝ) - Complex.I) / ((a / c' : ℝ) + Complex.I) := by
    have : (c' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h10
    simp only [T, N₁, N₂]
    push_cast
    rw [div_sub' this, div_add' _ _ _ this, div_div_div_cancel_right₀ this,
      ← mul_div_mul_left ((a : ℂ) - c' * Complex.I) ((a : ℂ) + Complex.I * c')
        (mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero)]
    congr 1 <;> ring
  obtain ⟨γ₁, hγ₁, -, hγ₁A, hγ₁0, hγ₁1⟩ :=
    (exists_isArc_of_cone hp hc (isConeCoordinate_smul Δ g) hl hk).1
  obtain ⟨γ₂, hγ₂, -, hγ₂A, hγ₂0, hγ₂1⟩ :=
    (exists_isArc_of_cone hp hc (isConeCoordinate_smul Δ q) hm hk').1
  let P : unitInterval → ℂ := fun u => γ₁ u
  let Q : unitInterval → ℂ := fun u => T (γ₂ u)
  have hPmem : ∀ u, P u ∈ horoCayley '' ((fun z => g⁻¹ • z) '' range l) ∪ {-1, 1} := fun u =>
    hγ₁A ▸ mem_image_of_mem γ₁ u.2
  have hγ₂mem : ∀ u : unitInterval,
      γ₂ u ∈ horoCayley '' ((fun z => q⁻¹ • z) '' range m) ∪ {-1, 1} := fun u =>
    hγ₂A ▸ mem_image_of_mem γ₂ u.2
  have hw1 : ∀ u : unitInterval, ‖γ₂ u‖ ≤ 1 := fun u => by
    rcases hγ₂mem u with ⟨v, -, e⟩ | e | e
    · rw [← e]; exact (norm_horoCayley_lt_one v).le
    · rw [e]; simp
    · rw [mem_singleton_iff.1 e]; simp
  have hPd : ∀ u, ‖P u‖ ≤ 1 := fun u => by
    rcases hPmem u with ⟨v, -, e⟩ | e | e
    · rw [← e]; exact (norm_horoCayley_lt_one v).le
    · rw [e]; simp
    · rw [mem_singleton_iff.1 e]; simp
  have hQv : ∀ u, (∃ z ∈ range m, Q u = horoCayley (g⁻¹ • z)) ∨
      ∃ x : ℝ, x ≠ 0 ∧ Q u = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) := fun u => by
    rcases hγ₂mem u with ⟨_, ⟨z, hz, rfl⟩, e⟩ | e | e
    · refine Or.inl ⟨z, hz, ?_⟩
      show T (γ₂ u) = _
      rw [← e, hT, hh, mul_smul, smul_inv_smul]
    · exact Or.inr ⟨b / d, div_ne_zero h01 h11, by show T (γ₂ u) = _; rw [e, hTneg]⟩
    · exact Or.inr ⟨a / c', div_ne_zero h00 h10, by
        show T (γ₂ u) = _; rw [mem_singleton_iff.1 e, hTone]⟩
  have hQd : ∀ u, ‖Q u‖ ≤ 1 := fun u => by
    rcases hQv u with ⟨z, -, e⟩ | ⟨x, -, e⟩
    · rw [e]; exact (norm_horoCayley_lt_one _).le
    · rw [e, norm_div_ofReal_I]
  have hPc : Continuous P := hγ₁.comp_continuous continuous_subtype_val fun u => u.2
  have hQc : Continuous Q := by
    have hTc : ContinuousOn T {w | ‖w‖ ≤ 1} :=
      ContinuousOn.div (by fun_prop) (by fun_prop) hden
    exact hTc.comp_continuous (hγ₂.comp_continuous continuous_subtype_val fun u => u.2) hw1
  have hP0 : P 0 = -1 := hγ₁0
  have hP1 : P 1 = 1 := hγ₁1
  have hQ0 : Q 0 = ((b / d : ℝ) - Complex.I) / ((b / d : ℝ) + Complex.I) := by
    show T (γ₂ (0 : ℝ)) = _
    rw [hγ₂0, hTneg]
  have hQ1 : Q 1 = ((a / c' : ℝ) - Complex.I) / ((a / c' : ℝ) + Complex.I) := by
    show T (γ₂ (1 : ℝ)) = _
    rw [hγ₂1, hTone]
  have himc : ∀ x : ℝ, (conj (P 1 - P 0) * ((((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) -
      P 0)).im = -4 * x / (x ^ 2 + 1) := fun x => by
    rw [hP0, hP1, sub_neg_eq_add, sub_neg_eq_add, map_add, map_one]
    simp [Complex.div_im, Complex.normSq_apply, pow_two]
    ring
  obtain ⟨u, u', hu⟩ : ∃ u u', P u = Q u' := by
    have hprod : b / d * (a / c') < 0 := by
      rw [div_mul_div_comm, div_neg_iff]
      rcases lt_or_gt_of_ne (mul_ne_zero h11 h10) with h' | h'
      · exact Or.inl ⟨by nlinarith, h'⟩
      · exact Or.inr ⟨by nlinarith, h'⟩
    have hsgn : ∀ x : ℝ, (0 < x → -4 * x / (x ^ 2 + 1) < 0) ∧
        (x < 0 → 0 < -4 * x / (x ^ 2 + 1)) := fun x =>
      ⟨fun h => div_neg_of_neg_of_pos (by linarith) (by positivity),
        fun h => div_pos (by linarith) (by positivity)⟩
    rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Complex.exists_eq_of_interlaced_closedBall hPc hQc hPd hQd (by simp [hP0])
        (by simp [hP1]) (by rw [hQ0, norm_div_ofReal_I]) (by rw [hQ1, norm_div_ofReal_I])
        (by rw [hQ0, himc]; exact (hsgn _).1 h1) (by rw [hQ1, himc]; exact (hsgn _).2 h2)
    · obtain ⟨u, u', e⟩ := Complex.exists_eq_of_interlaced_closedBall hPc
        (hQc.comp unitInterval.continuous_symm) hPd (fun u => hQd _) (by simp [hP0])
        (by simp [hP1])
        (by simp only [Function.comp_apply, unitInterval.symm_zero, hQ1]; exact norm_div_ofReal_I _)
        (by simp only [Function.comp_apply, unitInterval.symm_one, hQ0]; exact norm_div_ofReal_I _)
        (by simp only [Function.comp_apply, unitInterval.symm_zero, hQ1, himc]; exact (hsgn _).1 h2)
        (by simp only [Function.comp_apply, unitInterval.symm_one, hQ0, himc]; exact (hsgn _).2 h1)
      exact ⟨u, _, e⟩
  rcases hQv u' with ⟨z, hz, e⟩ | ⟨x, hx, e⟩ <;>
    rcases hPmem u with ⟨_, ⟨z', hz', rfl⟩, e'⟩ | e'
  · obtain ⟨r₁, rfl⟩ := hz'
    obtain ⟨r₂, rfl⟩ := hz
    exact hlm (range_eq_of_lift_eq hp hc hl hm (MulAction.injective g⁻¹
      (injective_horoCayley (e'.trans (hu.trans e)))))
  · exact horoCayley_notMem_pair _ ((hu.trans e) ▸ e')
  · exact (norm_horoCayley_lt_one (g⁻¹ • z')).ne
      (by rw [e', hu, e, norm_div_ofReal_I])
  · exact horoCayley_real_notMem_pair hx ((hu.trans e) ▸ e')

end Teichmuller
