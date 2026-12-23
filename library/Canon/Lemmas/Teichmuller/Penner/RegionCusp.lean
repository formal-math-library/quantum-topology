/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.Horocycle
import Canon.Lemmas.Teichmuller.Penner.PantsCommutator
import Canon.Lemmas.Teichmuller.Penner.RegionSign
import Canon.Lemmas.Teichmuller.Penner.Rigidity

/-!
# The cusps of a component over a piece

A horoball of a cusp that lies in a component over a piece lies, high up, at one of the three
ends, whose turn is then parabolic with the same fixed point and generates the elements fixing
it.  High up the horoball avoids the points over any compact set of the piece, as a discrete group
with a translation moves no compact set arbitrarily high.

## Main statements

* `Teichmuller.exists_im_smul_le`: **the bound of heights**.
* `Teichmuller.exists_pieceTurn_of_horoball`: **the cusps of a component**.
-/

open UpperHalfPlane Topology Filter Set MeasureTheory Surface.PointPush
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- A discrete group with a translation has no small lower left entry. -/
theorem one_le_abs_lowerLeft {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] {g : SL(2, ℝ)} {s : ℝ}
    (hs0 : s ≠ 0) (hs : g * trans s * g⁻¹ ∈ Γ) {γ : SL(2, ℝ)} (hγ : γ ∈ Γ)
    (hc : (g⁻¹ * γ * g) 1 0 ≠ 0) : 1 ≤ |(g⁻¹ * γ * g) 1 0 * s| := by
  by_contra hlt
  push Not at hlt
  set M : ℕ → SL(2, ℝ) := fun n => (fun M => M * trans s * M⁻¹)^[n] (g⁻¹ * γ * g)
  have hsucc : ∀ n, M (n + 1) = M n * trans s * (M n)⁻¹ := fun n => by
    simp only [M, Function.iterate_succ_apply']
  have hmem : ∀ n, g * M n * g⁻¹ ∈ Γ := by
    intro n
    induction n with
    | zero => simpa [M, mul_assoc] using hγ
    | succ n ih =>
      rw [hsucc, show g * (M n * trans s * (M n)⁻¹) * g⁻¹ =
        g * M n * g⁻¹ * (g * trans s * g⁻¹) * (g * M n * g⁻¹)⁻¹ by group]
      exact Γ.mul_mem (Γ.mul_mem ih hs) (Γ.inv_mem ih)
  have hent : ∀ n, M (n + 1) 0 0 = 1 - M n 0 0 * M n 1 0 * s ∧
      M (n + 1) 0 1 = M n 0 0 ^ 2 * s ∧ M (n + 1) 1 0 = -(M n 1 0 ^ 2 * s) ∧
      M (n + 1) 1 1 = 1 + M n 0 0 * M n 1 0 * s := by
    intro n
    have hd := sl2_det (M n)
    rw [hsucc]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, trans_apply]
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  set r := |(g⁻¹ * γ * g) 1 0 * s|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hcs : ∀ n, |M n 1 0 * s| ≤ r ^ (n + 1) ∧ M n 1 0 ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simp [M, r], hc⟩
    | succ n ih =>
      obtain ⟨hle, hne⟩ := ih
      rw [(hent n).2.2.1]
      refine ⟨?_, neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hne) hs0)⟩
      rw [show -(M n 1 0 ^ 2 * s) * s = -((M n 1 0 * s) * (M n 1 0 * s)) by ring, abs_neg, abs_mul]
      exact (mul_le_mul hle (hle.trans (pow_le_of_le_one hr0 hlt.le n.succ_ne_zero))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hcsr : ∀ n, |M n 1 0 * s| ≤ r := fun n =>
    (hcs n).1.trans (pow_le_of_le_one hr0 hlt.le n.succ_ne_zero)
  set K := max |M 0 0 0| (1 / (1 - r))
  have ha : ∀ n, |M n 0 0| ≤ K := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [(hent n).1, mul_assoc]
      have h1 : 1 ≤ (1 - r) * K := by
        have := le_max_right |M 0 0 0| (1 / (1 - r))
        rw [div_le_iff₀ (by linarith)] at this
        linarith
      calc |1 - M n 0 0 * (M n 1 0 * s)| ≤ |(1 : ℝ)| + |M n 0 0 * (M n 1 0 * s)| := abs_sub _ _
        _ ≤ 1 + K * r := by
          rw [abs_one, abs_mul]
          exact add_le_add le_rfl
            (mul_le_mul ih (hcsr n) (abs_nonneg _) ((abs_nonneg _).trans ih))
        _ ≤ K := by linarith
  have hpow : Tendsto (fun n : ℕ => r ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hlt).comp (tendsto_add_atTop_nat 1)
  have hC : Tendsto (fun n => M n 1 0 * s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (hcs n).1) hpow
  have hAC : Tendsto (fun n => M n 0 0 * M n 1 0 * s) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hpow.const_mul K)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul (ha n) (hcs n).1 (abs_nonneg _) ((abs_nonneg _).trans (ha n))
  have hA : Tendsto (fun n => M n 0 0) atTop (𝓝 1) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simpa only [(hent _).1, sub_zero] using tendsto_const_nhds.sub hAC
  have hconv : Tendsto (fun n => M (n + 1)) atTop (𝓝 (trans s)) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
    fin_cases i <;> fin_cases j
    · simpa [(hent _).1, trans_apply] using tendsto_const_nhds.sub hAC
    · simpa [(hent _).2.1, trans_apply] using (hA.pow 2).mul_const s
    · have := ((hC.mul hC).const_mul (-s⁻¹))
      simp only [mul_zero] at this
      simpa [(hent _).2.2.1, trans_apply] using this.congr fun n => by field_simp
    · simpa [(hent _).2.2.2, trans_apply] using tendsto_const_nhds.add hAC
  have hlim : Tendsto (fun n => (⟨_, hmem (n + 1)⟩ : Γ)) atTop (𝓝 ⟨_, hs⟩) := by
    rw [tendsto_subtype_rng]
    exact (hconv.const_mul g).mul_const g⁻¹
  rw [nhds_discrete, tendsto_pure] at hlim
  obtain ⟨n, hn⟩ := hlim.exists
  have e := mul_left_cancel (mul_right_cancel (congrArg Subtype.val hn))
  refine (hcs (n + 1)).2 ?_
  rw [e]
  simp [trans_apply]

/-- **The bound of heights.** A discrete group with a translation moves a point no higher than a
bound in terms of its height. -/
theorem exists_im_smul_le {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}
    (hp : IsUniformization Δ p) {δ g : SL(2, ℝ)} (hδ : δ ∈ Δ) {t : ℝ} (ht : t ≠ 0)
    (hδg : ∀ w : ℍ, δ • g • w = g • trans t • w) {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) (z : ℍ) :
    (g⁻¹ • γ • g • z).im ≤ max z.im ((2 * t) ^ 2 / z.im) := by
  have := hp.1
  set b := g⁻¹ * γ * g with hb
  have hbz : ∀ w : ℍ, g⁻¹ • γ • g • w = b • w := fun w => by rw [hb, mul_smul, mul_smul]
  rw [hbz]
  by_cases hc : b 1 0 = 0
  · refine le_max_of_le_left (le_of_eq ?_)
    have hdet := det_commutator_of_smul hδg (B := γ) (b := b) fun w => by
      rw [← hbz, smul_inv_smul]
    rw [det_commutator_trans, hc, mul_zero, zero_pow two_ne_zero, neg_zero] at hdet
    have hcomm := Penner.mul_comm_of_det_commutator_eq_zero hδ hγ hdet
    have hbt : ∀ w : ℍ, b • trans t • w = trans t • b • w := fun w => by
      rw [← hbz, ← hbz, ← hδg, ← mul_smul γ, ← hcomm, mul_smul, ← smul_left_cancel_iff g,
        smul_inv_smul, ← hδg, smul_inv_smul]
    have e := congrArg UpperHalfPlane.coe (hbt UpperHalfPlane.I)
    rw [trans_smul_coe, smul_coe_of_lower_left_eq_zero hc, smul_coe_of_lower_left_eq_zero hc,
      trans_smul_coe] at e
    have hre := congrArg Complex.re e
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
    have ha : b 0 0 ^ 2 = 1 := mul_right_cancel₀ ht (by linarith)
    have him := congrArg Complex.im (smul_coe_of_lower_left_eq_zero hc z)
    rwa [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, ha, one_mul] at him
  · refine le_max_of_le_right ?_
    have hs : g * trans (2 * t) * g⁻¹ ∈ Δ := by
      have e2 : g * trans (2 * t) * g⁻¹ = δ * δ := by
        rw [two_mul, trans_add]
        rcases eq_or_eq_neg_of_forall_smul (A := δ) (B := g * trans t * g⁻¹) fun w => by
          rw [mul_smul, mul_smul, ← hδg, smul_inv_smul] with e | e <;> rw [e] <;>
          simp [mul_assoc]
      rw [e2]
      exact Δ.mul_mem hδ hδ
    have h1 := one_le_abs_lowerLeft (mul_ne_zero two_ne_zero ht) hs hγ hc
    have hz := z.im_pos
    have hpos : 0 < (b 1 0 * z.im) ^ 2 := pow_two_pos_of_ne_zero (mul_ne_zero hc hz.ne')
    rw [sl2_smul_im]
    calc z.im / ((b 1 0 * z.re + b 1 1) ^ 2 + (b 1 0 * z.im) ^ 2)
        ≤ z.im / (b 1 0 * z.im) ^ 2 :=
          div_le_div_of_nonneg_left hz.le hpos (le_add_of_nonneg_left (sq_nonneg _))
      _ = (b 1 0 * (2 * t)) ^ 2 * (z.im / (b 1 0 * z.im) ^ 2) / (b 1 0 * (2 * t)) ^ 2 := by
          field_simp
      _ ≤ (b 1 0 * (2 * t)) ^ 2 * (z.im / (b 1 0 * z.im) ^ 2) / 1 := by
          refine div_le_div_of_nonneg_left (by positivity) one_pos ?_
          rw [← sq_abs]
          exact one_le_pow₀ h1
      _ = (2 * t) ^ 2 / z.im := by field_simp

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} {R : Set ℍ} {q : ℍ → ℂ}

/-- The points of a component over a compact set are moved into one compact set. -/
theorem IsPieceChart.exists_isCompact_cover (hq : IsPieceChart Δ R q) (hne : R.Nonempty) {K : Set ℂ}
    (hKP : K ⊆ (twicePuncturedPlane : Set ℂ)) (hK : IsCompact K) :
    ∃ C : Set ℍ, IsCompact C ∧ ∀ z ∈ R, q z ∈ K → ∃ γ ∈ Δ, ∃ x ∈ C, γ • x = z := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hP : PathConnectedSpace ↥twicePuncturedPlane := by
    refine pathConnectedSpace_iff_univ.2 ?_
    rw [← pantsLeft_union_pantsRight]
    exact isPathConnected_pantsLeft.union isPathConnected_pantsRight
      ⟨pantsBase, pantsBase_mem_pantsLeft, pantsBase_mem_pantsRight⟩
  have key : ∀ k ∈ K, ∃ (ε : ℝ) (C : Set ℍ), 0 < ε ∧ IsCompact C ∧
      ∀ z ∈ R, q z ∈ Metric.closedBall k ε → ∃ γ ∈ Δ, ∃ x ∈ C, γ • x = z := by
    intro k hk
    obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 twicePuncturedPlane.isOpen k (hKP hk)
    obtain ⟨L, -, hy, hyq, -⟩ := hq.exists_lift_path
      (PathConnectedSpace.somePath (⟨q z₀, hq.mem z₀ hz₀⟩ : ↥twicePuncturedPlane) ⟨k, hKP hk⟩)
      hz₀ rfl
    have : ContractibleSpace (Metric.ball k ε) :=
      (convex_ball k ε).contractibleSpace ⟨k, Metric.mem_ball_self hε⟩
    have : LocallyPathConnectedSpace (Metric.ball k ε) :=
      Metric.isOpen_ball.locallyPathConnectedSpace
    obtain ⟨F, -, hF⟩ := hq.exists_lift (Metric.ball k ε) ⟨Subtype.val, continuous_subtype_val⟩
      (fun a => hεP a.2) ⟨k, Metric.mem_ball_self hε⟩ (L 1) hy hyq
    refine ⟨ε / 2, F '' (Subtype.val ⁻¹' Metric.closedBall k (ε / 2)), half_pos hε, ?_,
      fun z hz hzk => ?_⟩
    · refine IsCompact.image ?_ F.continuous
      exact Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _)
        fun w hw => ⟨⟨w, Metric.closedBall_subset_ball (half_lt_self hε) hw⟩, rfl⟩
    · let a : Metric.ball k ε := ⟨q z, Metric.closedBall_subset_ball (half_lt_self hε) hzk⟩
      obtain ⟨γ, hγ, e⟩ := (hq.apply_eq_iff _ (hF a).1 z hz).1 (hF a).2
      exact ⟨γ, hγ, F a, mem_image_of_mem _ hzk, e⟩
  choose! ε C hε hC hcov using key
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' (fun k hk => Metric.closedBall k (ε k))
    fun k hk => Metric.closedBall_mem_nhds k (hε k hk)
  refine ⟨⋃ k ∈ T, C k, T.isCompact_biUnion fun k _ => hC k k.2, fun z hz hzK => ?_⟩
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (hT hzK)
  obtain ⟨γ, hγ, x, hx, e⟩ := hcov k k.2 z hz hzk
  exact ⟨γ, hγ, x, mem_iUnion₂.2 ⟨k, hk, hx⟩, e⟩

/-- Every vector other than `0` is the first column of a matrix. -/
theorem exists_mobVec_one_zero {u : ℝ × ℝ} (hu : u ≠ 0) :
    ∃ g : SL(2, ℝ), mobVec g (1, 0) = u := by
  have hn : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := fun h => hu (Prod.ext
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg u.2]) (sq_nonneg u.1)))
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg u.1]) (sq_nonneg u.2))))
  refine ⟨slMk u.1 (-u.2 / (u.1 ^ 2 + u.2 ^ 2)) u.2 (u.1 / (u.1 ^ 2 + u.2 ^ 2)) ?_, ?_⟩
  · field_simp
    ring
  · simp [mobVec, coe_slMk]

/-- The elements fixing a vector up to sign are the translations in its coordinate. -/
theorem mobVec_eq_or_neg_iff {g M : SL(2, ℝ)} :
    (mobVec M (mobVec g (1, 0)) = mobVec g (1, 0) ∨
      mobVec M (mobVec g (1, 0)) = -mobVec g (1, 0)) ↔
      ∃ s : ℝ, ∀ w : ℍ, M • g • w = g • trans s • w := by
  constructor
  · intro h
    set b := g⁻¹ * M * g with hb
    have hb' : mobVec b (1, 0) = (1, 0) ∨ mobVec b (1, 0) = -(1, 0) := by
      rw [hb, mobVec_mul, mobVec_mul]
      rcases h with h | h <;> rw [h]
      · exact Or.inl (by rw [← mobVec_mul, inv_mul_cancel, mobVec_one])
      · exact Or.inr (by rw [mobVec_neg, ← mobVec_mul, inv_mul_cancel, mobVec_one])
    have hd := sl2_det b
    have h0 : b 1 0 = 0 ∧ b 1 1 = b 0 0 := by
      rcases hb' with e | e <;> simp [mobVec, Prod.ext_iff] at e <;>
        refine ⟨e.2, ?_⟩ <;> rw [e.1, e.2, mul_zero, sub_zero] at hd <;> linarith [e.1]
    refine ⟨b 0 1 / b 0 0, fun w => ?_⟩
    rw [← smul_eq_trans_of_triangular h0.1 h0.2, hb, mul_smul, mul_smul, smul_inv_smul]
  · rintro ⟨s, hs⟩
    have hT : mobVec (trans s) (1, 0) = (1, 0) := by simp [mobVec, trans_apply]
    rcases eq_or_eq_neg_of_forall_smul (A := M) (B := g * trans s * g⁻¹) fun w => by
      rw [mul_smul, mul_smul, ← hs, smul_inv_smul] with e | e <;> rw [e]
    · left
      rw [← mobVec_mul, inv_mul_cancel_right, mobVec_mul, hT]
    · right
      rw [← mobVec_mul, neg_mul, inv_mul_cancel_right]
      have hneg : mobVec (-(g * trans s)) (1, 0) = -mobVec (g * trans s) (1, 0) := by
        simp [mobVec]
      rw [hneg, mobVec_mul, hT]

variable [Finite κ] [T2Space S]

/-- **The cusps of a component.** At a cusp whose horoball lies in the component the turn of one
of the three ends, moved by an element that keeps the component, fixes the cusp and generates the
elements that fix it, up to their action. -/
theorem exists_pieceTurn_of_horoball (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (hR : IsOpen R) (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) {D : Set ℍ} (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) (hq : IsPieceChart Δ R q) {A B : SL(2, ℝ)}
    {E : Fin 3 → C(leftHalfPlane, ℍ)}
    (hE : ∀ k, IsEndMap Δ R (fun z => toZero k (q z)) (E k) (pieceTurn A B k)) {u : ℝ × ℝ}
    (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) (hball : {z : ℍ | horoHeight z u < ε} ⊆ R)
    (hpar : ∃ δ ∈ Δ, (mobVec δ u = u ∨ mobVec δ u = -u) ∧ ∃ z : ℍ, δ • z ≠ z) :
    ∃ (k : Fin 3) (g : SL(2, ℝ)), g ∈ Δ ∧ (∀ z ∈ R, g • z ∈ R) ∧
      (mobVec (g * pieceTurn A B k * g⁻¹) u = u ∨ mobVec (g * pieceTurn A B k * g⁻¹) u = -u) ∧
      ∀ δ ∈ Δ, (mobVec δ u = u ∨ mobVec δ u = -u) →
        ∃ n : ℤ, ∀ z : ℍ, δ • z = (g * pieceTurn A B k * g⁻¹) ^ n • z := by
  obtain ⟨g, rfl⟩ := exists_mobVec_one_zero hu
  obtain ⟨δ₀, hδ₀, hfix₀, z₁, hz₁⟩ := hpar
  obtain ⟨t, ht⟩ := mobVec_eq_or_neg_iff.1 hfix₀
  have ht0 : t ≠ 0 := fun e => hz₁ (by
    rw [← smul_inv_smul g z₁, ht, e, trans_zero, one_smul])
  -- the horoball in the coordinate
  have hball' : ∀ w : ℍ, 1 / ε < w.im → g • w ∈ R := fun w hw => hball (by
    show horoHeight (g • w) (mobVec g (1, 0)) < ε
    rw [horoHeight_smul]
    simp only [horoHeight, mul_zero, sub_zero, one_pow, zero_pow two_ne_zero, add_zero]
    exact (one_div_lt hε w.im_pos).1 hw)
  obtain ⟨K, hKP, hK, hout⟩ := exists_isCompact_middle (show (0 : ℝ) < 1 / 4 by norm_num)
  let w₁ : ℍ := ⟨⟨0, 1 / ε + 1⟩, by show 0 < 1 / ε + 1; positivity⟩
  obtain ⟨C, hC, hcov⟩ :=
    hq.exists_isCompact_cover ⟨g • w₁, hball' w₁ (lt_add_one (1 / ε))⟩ hKP hK
  obtain ⟨Y₁, hY₁⟩ := (hC.image (continuous_const_smul g⁻¹)).exists_bound_of_continuousOn
    (f := fun x : ℍ => max x.im ((2 * t) ^ 2 / x.im))
    ((UpperHalfPlane.continuous_im.max (continuous_const.div UpperHalfPlane.continuous_im
      fun x => x.im_ne_zero))).continuousOn
  set Y := max (1 / ε) Y₁
  set H := (fun w : ℍ => g • w) '' {w : ℍ | Y < w.im}
  have hY0 : 0 ≤ Y := le_max_of_le_left (by positivity)
  have hHR : H ⊆ R := by
    rintro _ ⟨w, hw, rfl⟩
    exact hball' w ((le_max_left _ _).trans_lt hw)
  have hHp : IsPreconnected H := by
    refine IsPreconnected.image ?_ _ (continuous_const_smul g).continuousOn
    exact isPreconnected_preimage_coe (K := {w : ℂ | Y < w.im}) (convex_halfSpace_im_gt Y)
      fun w hw => hY0.trans_lt hw
  obtain ⟨k, hk⟩ := hq.exists_forall_norm_lt hR hHp hHR le_rfl fun z hz => by
    refine hout _ (hq.mem z (hHR hz)) fun hzK => ?_
    obtain ⟨γ, hγ, x, hx, e⟩ := hcov z (hHR hz) hzK
    obtain ⟨w, hw, rfl⟩ := hz
    have h1 := exists_im_smul_le hp hδ₀ ht0 ht hγ (g⁻¹ • x)
    rw [smul_inv_smul, e, inv_smul_smul] at h1
    have h2 := (le_abs_self _).trans (hY₁ _ (mem_image_of_mem _ hx))
    exact lt_irrefl _ ((hw.trans_le (h1.trans h2)).trans_le (le_max_right _ _))
  -- the end map of the horoball
  let w₀ : ℍ := ⟨⟨0, Y + 1⟩, by show 0 < Y + 1; linarith⟩
  have hw₀ : g • w₀ ∈ H := mem_image_of_mem _ (lt_add_one Y)
  obtain ⟨E', γ', hE', v, hv⟩ :=
    (hq.comp k).exists_endMap (hHR hw₀) ((hk _ hw₀).trans (by norm_num))
  have hHE : H ⊆ range E' := hE'.subset_range (hq.comp k) hR hHp hHR
    (fun z hz => (hk z hz).trans (by norm_num)) ⟨g • w₀, hw₀, v, hv⟩
  obtain ⟨σ, hσ, hσE, hσγ⟩ := (hE k).exists_smul_eq hE' (hq.comp k) hp
  have hσR : ∀ z ∈ R, σ • z ∈ R := hq.smul_mem σ hσ _ ((hE k).mem v) (hσE v ▸ hE'.mem v)
  set X := σ * pieceTurn A B k * σ⁻¹
  have hEX : IsEndMap Δ R (fun z => toZero k (q z)) E' X :=
    hE'.congr (Δ.mul_mem (Δ.mul_mem hσ (hE k).mem_group) (Δ.inv_mem hσ)) fun z => by
      rw [hσγ, mul_smul, mul_smul]
  have hpowX : ∀ δ ∈ Δ, ∀ s : ℝ, (∀ w : ℍ, δ • g • w = g • trans s • w) →
      ∃ n : ℤ, ∀ z : ℍ, δ • z = X ^ n • z := by
    intro δ hδ s hs
    have hmove : δ • g • w₀ ∈ H := by
      rw [hs]
      exact mem_image_of_mem _ (by
        show Y < (trans s • w₀).im
        rw [trans_smul_im]
        exact lt_add_one Y)
    obtain ⟨a, ha⟩ := hHE hw₀
    obtain ⟨a', ha'⟩ := hHE hmove
    obtain ⟨n, hn⟩ := hEX.exists_zpow (w := a) (w' := a') (by
      rw [ha, ha', (hq.comp k).apply_smul hδ (hHR hw₀) (hHR hmove)])
    rw [ha, ha'] at hn
    exact ⟨n, hp.smul_eq_smul hδ (Δ.zpow_mem hEX.mem_group n) hn⟩
  refine ⟨k, σ, hσ, hσR, mobVec_eq_or_neg_iff.2 ?_, fun δ hδ hfix => ?_⟩
  · obtain ⟨n, hn⟩ := hpowX δ₀ hδ₀ t ht
    rcases hEX.exists_translation_or_lift hp hc hR hconn hfree hfr (hq.comp k) hD hDsurj hDfin with
      ⟨g', s, -, hg', -⟩ | ⟨i, l, N, hl, -, hN, hNl, -, -, hor⟩
    · have hM := lowerLeft_eq_zero_of_trans (M := g'⁻¹ * g) (a := t) (b := n * s) ht0 fun w => by
        rw [mul_smul, ← ht, hn, ← smul_inv_smul g' (g • w), zpow_smul_of_smul hg', trans_zpow,
          inv_smul_smul, mul_smul]
      have h00 : (g'⁻¹ * g) 0 0 ≠ 0 := fun e => by
        have := sl2_det (g'⁻¹ * g)
        rw [hM, e] at this
        simp at this
      refine ⟨s / (g'⁻¹ * g) 0 0 ^ 2, fun w => ?_⟩
      have key : trans s • (g'⁻¹ * g) • w =
          (g'⁻¹ * g) • trans (s / (g'⁻¹ * g) 0 0 ^ 2) • w := by
        apply UpperHalfPlane.ext
        rw [trans_smul_coe, smul_coe_of_lower_left_eq_zero hM, smul_coe_of_lower_left_eq_zero hM,
          trans_smul_coe, mul_add, ← Complex.ofReal_mul _ (s / _), mul_div_cancel₀ _
            (pow_ne_zero 2 h00)]
        ring
      rw [mul_smul, mul_smul] at key
      rw [← smul_inv_smul g' (g • w), hg', key, smul_inv_smul]
    · exfalso
      obtain ⟨-, g', s, hs, hg', -⟩ := exists_axis_coordinate hp hc hl hN hNl
      obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ w : ℍ, X • g' • w = g' • dil r • w := by
        rcases hor with h | h
        · exact ⟨s, fun w => (h _).trans (hg' w)⟩
        · exact ⟨((-1 : ℤ) : ℝ) * s, fun w => by
            rw [h, ← zpow_neg_one, zpow_smul_of_smul hg', dil_zpow]⟩
      have hd : ∀ w : ℍ, δ₀ • g' • w = g' • dil (n * r) • w := fun w => by
        rw [hn, zpow_smul_of_smul hr, dil_zpow]
      have hne : (n : ℝ) * r ≠ 0 := fun e => hz₁ (by
        rw [← smul_inv_smul g' z₁, hd, e, dil_zero, one_smul])
      have h2 := two_lt_abs_trace_of_dil hne hd
      rw [abs_trace_eq_two_of_trans ht] at h2
      exact lt_irrefl 2 h2
  · obtain ⟨s, hs⟩ := mobVec_eq_or_neg_iff.1 hfix
    exact hpowX δ hδ s hs

end Teichmuller
