/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsSeamPair
import Canon.Lemmas.Teichmuller.Penner.PantsSeamSides

/-!
# The closed geodesics in the coordinate of one axis

With one frame for each curve, the union of the closed geodesics is covered by the axes of the
lifts.  In the coordinate of one of the axes the others are semicircles with ends of one sign,
disjoint or nested, and no radial arc that goes to a puncture ends at one of their ends.

## Main definitions and statements

* `Teichmuller.IsFrameSystem`, `geodesicUnion`: one frame for each curve and their axes' image.
* `Teichmuller.exists_axis_of_lineIn`: a semicircle over the union is an axis.
* `Teichmuller.isSeamChart`: **the coordinate of an axis**.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- A diagonal or antidiagonal map keeps the imaginary axis. -/
theorem re_smul_eq_zero_of_diagonal_or {M : SL(2, ℝ)}
    (h : (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)) {z : ℍ} (hz : z.re = 0) :
    (M • z).re = 0 := by
  rw [re_smul_eq, hz]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- The points of the axis moved by `h` and the semicircle over its ends. -/
theorem re_inv_smul_eq (h : SL(2, ℝ)) (hc : h 1 0 ≠ 0) (hd : h 1 1 ≠ 0) (z : ℍ) :
    (h⁻¹ • z).re = -(h 1 0 * h 1 1) * lineForm (h 0 0 / h 1 0) (h 0 1 / h 1 1) z /
      ((-h 1 0 * z.re + h 0 0) ^ 2 + (-h 1 0 * z.im) ^ 2) := by
  rw [re_smul_eq]
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, lineForm]
  congr 1
  field_simp
  ring

/-- The arc at height `a / c` in the coordinate moved by `h`: a vertical ray. -/
theorem inv_smul_radialPoint_end (h : SL(2, ℝ)) (hc : h 1 0 ≠ 0) {R : {R : ℝ // 0 < R}}
    (hR : (R : ℝ) * h 1 0 = h 0 0) (s : ℝ) :
    (h⁻¹ • radialPoint R s).re = -(R * h 1 1 + h 0 1) / (2 * (R * h 1 0)) ∧
      (h⁻¹ • radialPoint R s).im = Real.exp s / (2 * (R * h 1 0 ^ 2)) := by
  have hn := radialPoint_normSq R s
  have hlt : (radialPoint R s).re < R := by
    rw [(radialPoint_coords R s).1]
    exact mul_lt_of_lt_one_right R.2 (Real.tanh_lt_one s)
  have hden : (-h 1 0 * (radialPoint R s).re + h 0 0) ^ 2 + (-h 1 0 * (radialPoint R s).im) ^ 2 =
      2 * h 1 0 ^ 2 * R * (R - (radialPoint R s).re) := by
    rw [← hR]
    linear_combination h 1 0 ^ 2 * hn
  have hpos : (R : ℝ) - (radialPoint R s).re ≠ 0 := (sub_pos.2 hlt).ne'
  have := R.2.ne'
  constructor
  · rw [re_smul_eq]
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [hden, hn, ← hR]
    field_simp
    ring
  · rw [sl2_smul_im]
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [hden]
    have hC := (Real.cosh_pos s).ne'
    have e : ((R : ℝ) - (radialPoint R s).re) * Real.exp s = (radialPoint R s).im := by
      rw [(radialPoint_coords R s).1, (radialPoint_coords R s).2, Real.tanh_eq_sinh_div_cosh,
        ← Real.cosh_add_sinh]
      field_simp
      linear_combination Real.cosh_sq s
    rw [← e]
    field_simp

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*} {c : κ → C(Circle, S)} {L M : Set ℍ}
  {g a gm : SL(2, ℝ)} {G : κ → SL(2, ℝ)}

/-- One frame for each curve, of one of its lifts. -/
def IsFrameSystem (p : ℍ → S) (c : κ → C(Circle, S)) (G : κ → SL(2, ℝ)) : Prop :=
  ∀ i, ∃ l : C(ℝ, ℍ), (∀ s, p (l s) = turns (c i) s) ∧ IsAxisFrame p c (range l) (G i)

/-- The image of the axes of a system of frames. -/
def geodesicUnion (p : ℍ → S) (G : κ → SL(2, ℝ)) : Set S :=
  ⋃ i, range fun r => p (G i • radialPoint r 0)

variable [T2Space S] [Finite κ]

/-- **The axis of every frame lies over the union.** -/
theorem IsAxisFrame.mem_geodesicUnion (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (hG : IsFrameSystem p c G) (h : IsAxisFrame p c L g) {w : ℍ} (hw : w.re = 0) :
    p (g • w) ∈ geodesicUnion p G := by
  obtain ⟨i, l, k, hl, hlL, hk⟩ : ∃ (i : κ) (l : C(ℝ, ℍ)) (k : ℝ),
      (∀ s, p (l s) = turns (c i) s) ∧ range l = L ∧
        ∀ z ∈ L, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im := by
    obtain ⟨i, l, hl, hlL, k, hk⟩ := h
    exact ⟨i, l, k, hl, hlL, hk⟩
  obtain ⟨m, hm, hmG⟩ := hG i
  obtain ⟨δ, hδ, hδm⟩ := (hp.2.2.2 (m 0) (l 0)).1 (by rw [hm, hl])
  obtain ⟨n, hn, hnδ⟩ := exists_lift_smul hp hm hδ
  have hrange : range n = range l :=
    range_eq_of_lift_eq hp hc hn hl (s := 0) (t := 0) (by rw [hnδ, hδm])
  have hframe : IsAxisFrame p c L (δ * G i) := by
    have := hmG.smul hp hδ
    rwa [show (fun z => δ • z) '' range m = L by
      rw [← range_comp, ← hlL, ← hrange]; exact congrArg range (funext fun s => (hnδ s).symm)]
      at this
  have hre := re_smul_eq_zero_of_diagonal_or (hframe.diagonal_or hp hc h) hw
  refine mem_iUnion.2
    ⟨i, _, (congrArg (fun z => p (G i • z)) (exists_eq_radialPoint hre).symm).trans ?_⟩
  show p (G i • ((δ * G i)⁻¹ * g) • w) = p (g • w)
  rw [mul_inv_rev, mul_smul, mul_smul, smul_inv_smul, hp.apply_smul (Δ.inv_mem hδ)]

omit [T2Space S] [Finite κ] in
/-- **Every point over the union lies on an axis.** -/
theorem exists_frame_of_mem_geodesicUnion (hp : IsUniformization Δ p) (hG : IsFrameSystem p c G)
    {z : ℍ} (hz : p z ∈ geodesicUnion p G) :
    ∃ (M : Set ℍ) (gm : SL(2, ℝ)), IsAxisFrame p c M gm ∧ (gm⁻¹ • z).re = 0 := by
  obtain ⟨i, r, hr⟩ := mem_iUnion.1 hz
  obtain ⟨δ, hδ, e⟩ := (hp.2.2.2 _ _).1 hr
  obtain ⟨m, -, hmG⟩ := hG i
  refine ⟨_, δ * G i, hmG.smul hp hδ, ?_⟩
  rw [← e, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_smul]
  simp [radialPoint]

/-- The frame with the ends `v` and `u`. -/
def endsFrame (u v : ℝ) (huv : u < v) : SL(2, ℝ) :=
  slMk (v / √(v - u)) (u / √(v - u)) (1 / √(v - u)) (1 / √(v - u)) (by
    have := (Real.sqrt_pos.2 (sub_pos.2 huv)).ne'
    field_simp
    rw [Real.sq_sqrt (sub_pos.2 huv).le])

/-- The entries of the frame with given ends. -/
theorem endsFrame_apply (u v : ℝ) (huv : u < v) :
    endsFrame u v huv 0 0 = v / √(v - u) ∧ endsFrame u v huv 0 1 = u / √(v - u) ∧
      endsFrame u v huv 1 0 = 1 / √(v - u) ∧ endsFrame u v huv 1 1 = 1 / √(v - u) := by
  simp [endsFrame, coe_slMk]

variable {u v : ℝ}

omit [T2Space S] in
/-- **A semicircle over the union is an axis.** -/
theorem exists_axis_of_lineIn (hp : IsUniformization Δ p) (hG : IsFrameSystem p c G) (g : SL(2, ℝ))
    (huv : u < v) (h : LineIn (fun z => p (g • z)) (geodesicUnion p G) u v) :
    ∃ M, IsAxisFrame p c M (g * endsFrame u v huv) := by
  have := hp.countable
  set a := g * endsFrame u v huv
  have hρ := (Real.sqrt_pos.2 (sub_pos.2 huv)).ne'
  obtain ⟨e00, e01, e10, e11⟩ := endsFrame_apply u v huv
  have hmem : ∀ r, p (a • radialPoint r 0) ∈ geodesicUnion p G := fun r => by
    rw [mul_smul]
    refine h _ ?_
    have e := re_inv_smul_eq (endsFrame u v huv) (by rw [e10]; simp [hρ]) (by rw [e11]; simp [hρ])
      (endsFrame u v huv • radialPoint r 0)
    rw [inv_smul_smul, show (radialPoint r 0).re = 0 by simp [radialPoint], e00, e01, e10, e11,
      eq_comm, div_eq_zero_iff, mul_eq_zero, div_div_div_cancel_right₀ hρ, div_one,
      div_div_div_cancel_right₀ hρ, div_one] at e
    rcases e with (e | e) | e
    · simp [hρ] at e
    · rw [lineForm] at e ⊢
      linarith
    · have := denom_sq_pos (endsFrame u v huv)⁻¹ (endsFrame u v huv • radialPoint r 0)
      simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, e00, e10] at this
      linarith
  let A : κ × Δ → Set {R : ℝ // 0 < R} := fun x =>
    {r | ∃ r', a • radialPoint r 0 = ((x.2 : SL(2, ℝ)) * G x.1) • radialPoint r' 0}
  obtain ⟨⟨i, δ⟩, r₁, h₁, r₂, h₂, hne⟩ : ∃ x, (A x).Nontrivial := by
    by_contra hcon
    push Not at hcon
    have hcount : (⋃ x, A x).Countable := countable_iUnion fun x => (hcon x).countable
    have huniv : (⋃ x, A x) = univ := eq_univ_of_forall fun r => by
      obtain ⟨i, r', hr'⟩ := mem_iUnion.1 (hmem r)
      obtain ⟨δ, hδ, e⟩ := (hp.2.2.2 _ _).1 hr'
      exact mem_iUnion.2 ⟨(i, ⟨δ, hδ⟩), r', e.symm.trans (mul_smul δ (G i) _).symm⟩
    rw [huniv] at hcount
    have : Countable {R : ℝ // 0 < R} := countable_univ_iff.1 hcount
    exact Cardinal.not_countable_real (countable_univ_iff.2 (Function.Injective.countable
      (f := fun x : ℝ => (⟨Real.exp x, Real.exp_pos x⟩ : {R : ℝ // 0 < R}))
      fun x y e => Real.exp_injective (congrArg Subtype.val e)))
  obtain ⟨s₁, e₁⟩ := h₁
  obtain ⟨s₂, e₂⟩ := h₂
  obtain ⟨t, ht⟩ := exists_dil_of_axis (g := ((δ : SL(2, ℝ)) * G i)⁻¹ * a) hne
    (by rw [mul_smul, e₁, inv_smul_smul]; simp [radialPoint])
    (by rw [mul_smul, e₂, inv_smul_smul]; simp [radialPoint])
  obtain ⟨m, -, hmG⟩ := hG i
  obtain ⟨j, l, hl, hlM, k, hk⟩ := hmG.smul hp δ.2
  refine ⟨_, j, l, hl, hlM, k, fun z hz => ?_⟩
  have hb := hk z hz
  obtain ⟨w, rfl⟩ : ∃ w, a • w = z := ⟨a⁻¹ • z, smul_inv_smul _ _⟩
  rw [inv_smul_smul]
  rw [← mul_smul] at hb
  rcases ht with ht | ht <;> rw [ht] at hb
  · rw [dil_smul_re, dil_smul_im, abs_mul, Real.abs_exp, mul_left_comm] at hb
    exact le_of_mul_le_mul_left hb (Real.exp_pos _)
  · have hb' := abs_re_axisFlip_le hb
    rw [axisFlip_smul_axisFlip, dil_smul_re, dil_smul_im, abs_mul, Real.abs_exp,
      mul_left_comm] at hb'
    exact le_of_mul_le_mul_left hb' (Real.exp_pos _)

/-- **No arc into a puncture ends at an end of an axis.** -/
theorem not_tendsPuncture_of_axis [T2Space Sbar] (hp : IsUniformization Δ p)
    (hc : IsPantsSystem c) (hι : Continuous ι) (hM : IsAxisFrame p c M gm) {R : {R : ℝ // 0 < R}}
    (h10 : (g⁻¹ * gm) 1 0 ≠ 0) (hR : (R : ℝ) * (g⁻¹ * gm) 1 0 = (g⁻¹ * gm) 0 0) :
    ¬ TendsPuncture ι (fun z => p (g • z)) R := by
  rintro ⟨w, hw, hlim⟩
  obtain ⟨i, m, N, s₀, k, -, -, hN, -, hs₀, hNg, -⟩ := hM.exists_dil hp hc
  set h := g⁻¹ * gm
  set x₀ := -(R * h 1 1 + h 0 1) / (2 * (R * h 1 0))
  set C := 2 * ((R : ℝ) * h 1 0 ^ 2)
  have hC : 0 < C := mul_pos two_pos (mul_pos R.2 (pow_two_pos_of_ne_zero h10))
  set σ : ℕ → ℝ := fun n => Real.log C + n * |2 * s₀|
  have hσ : Tendsto σ atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (abs_pos.2 (mul_ne_zero two_ne_zero hs₀)))
  set μ : ℕ → ℝ := fun n => Real.exp (n * |2 * s₀|)
  have key : ∀ n, p (g • radialPoint R (σ n)) =
      p (gm • UpperHalfPlane.mk ⟨x₀ / μ n, 1⟩ one_pos) := by
    intro n
    obtain ⟨hre, him⟩ := inv_smul_radialPoint_end h h10 hR (σ n)
    have e : (g : SL(2, ℝ)) • radialPoint R (σ n) = gm • h⁻¹ • radialPoint R (σ n) := by
      simp only [h, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, Real.exp (2 * (j * s₀)) = μ n := by
      rcases lt_or_gt_of_ne hs₀ with hs | hs
      · refine ⟨-(n : ℤ), ?_⟩
        simp only [μ, abs_of_neg (mul_neg_of_pos_of_neg two_pos hs)]
        push_cast
        ring_nf
      · refine ⟨(n : ℤ), ?_⟩
        simp only [μ, abs_of_pos (mul_pos two_pos hs)]
        push_cast
        ring_nf
    have hstep : h⁻¹ • radialPoint R (σ n) =
        dil (j * s₀) • UpperHalfPlane.mk ⟨x₀ / μ n, 1⟩ one_pos := by
      refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
      · show (h⁻¹ • radialPoint R (σ n)).re = (dil (j * s₀) • UpperHalfPlane.mk ⟨x₀ / μ n, 1⟩ one_pos).re
        rw [hre, dil_smul_re, hj]
        show x₀ = μ n * (x₀ / μ n)
        rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
      · show (h⁻¹ • radialPoint R (σ n)).im = (dil (j * s₀) • UpperHalfPlane.mk ⟨x₀ / μ n, 1⟩ one_pos).im
        rw [him, dil_smul_im, hj]
        show Real.exp (σ n) / C = μ n * 1
        simp only [σ, μ, Real.exp_add, Real.exp_log hC, mul_one]
        field_simp
    rw [e, hstep, ← dil_zpow, ← zpow_smul_of_smul hNg, hp.apply_smul (Δ.zpow_mem hN j)]
  have hμ : Tendsto μ atTop atTop := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 (mul_ne_zero two_ne_zero hs₀)))
  have hpts : Tendsto (fun n => UpperHalfPlane.mk ⟨x₀ / μ n, 1⟩ one_pos) atTop
      (𝓝 UpperHalfPlane.I) := by
    rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
    have h0 : Tendsto (fun n => x₀ / μ n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hμ
    have := (((Complex.continuous_ofReal.tendsto 0).comp h0).add_const Complex.I)
    simp only [Complex.ofReal_zero, zero_add] at this
    refine this.congr fun n => Complex.ext ?_ ?_ <;> simp [-Complex.ofReal_div]
  have hl1 : Tendsto (fun n => ι (p (g • radialPoint R (σ n)))) atTop (𝓝 w) := hlim.comp hσ
  have hl2 : Tendsto (fun n => ι (p (g • radialPoint R (σ n)))) atTop
      (𝓝 (ι (p (gm • UpperHalfPlane.I)))) := by
    simp only [key]
    exact ((hι.comp (hp.2.1.continuous.comp (continuous_const_smul gm))).tendsto _).comp hpts
  exact hw ⟨_, (tendsto_nhds_unique hl1 hl2).symm⟩

/-- **The coordinate of an axis.** -/
theorem isSeamChart [T2Space Sbar] (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (hι : Continuous ι) (hG : IsFrameSystem p c G) (hF : IsAxisFrame p c L g) {N : SL(2, ℝ)}
    (hN : N ∈ Δ) {t : ℝ} (ht : 0 < t) (hNg : ∀ w : ℍ, N • g • w = g • dil t • w) :
    IsSeamChart ι (fun z => p (g • z)) (geodesicUnion p G) t := by
  refine ⟨ht, (isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2).comp_homeomorph
    (Homeomorph.smul g), fun z => ?_, fun z hz => hF.mem_geodesicUnion hp hc hG hz,
    fun z hz hU => ?_, fun u v u' v' hu huv hu' huv' h h' => ?_, fun R u v hu huv h hR => ?_⟩
  · rw [← hNg, hp.apply_smul hN]
  · -- the axis through a point on the right
    obtain ⟨M, gm, hM, hre⟩ := exists_frame_of_mem_geodesicUnion hp hG hU
    have hne : L ≠ M := by
      rintro rfl
      have := re_smul_eq_zero_of_diagonal_or (hF.diagonal_or hp hc hM) hre
      rw [mul_smul, smul_inv_smul, inv_smul_smul] at this
      exact hz.ne' this
    have hun := hF.unlinked hp hc hM hne
    set h := g⁻¹ * gm with hh
    have hre' : (h⁻¹ • z).re = 0 := by
      rw [hh, mul_inv_rev, inv_inv, mul_smul]
      exact hre
    obtain ⟨⟨⟨ha, hb⟩, hc'⟩, hd⟩ : ((h 0 0 ≠ 0 ∧ h 0 1 ≠ 0) ∧ h 1 0 ≠ 0) ∧ h 1 1 ≠ 0 := by
      simpa [mul_eq_zero, not_or] using hun.ne'
    rw [re_inv_smul_eq h hc' hd, div_eq_zero_iff, mul_eq_zero] at hre'
    have h0 : lineForm (h 0 0 / h 1 0) (h 0 1 / h 1 1) z = 0 := by
      rcases hre' with (e | e) | e
      · simp [hc', hd] at e
      · exact e
      · exfalso
        have := denom_sq_pos h⁻¹ z
        simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at this
        linarith [show (h 1 0 * z.re - h 0 0) ^ 2 + (h 1 0 * z.im) ^ 2 = 0 by rw [← e]; ring]
    have hprod : 0 < h 0 0 / h 1 0 * (h 0 1 / h 1 1) := by
      rw [div_mul_div_comm, div_pos_iff]
      rcases lt_or_gt_of_ne (mul_ne_zero hc' hd) with h' | h'
      · exact Or.inr ⟨by nlinarith, h'⟩
      · exact Or.inl ⟨by nlinarith, h'⟩
    have hsum : 0 < h 0 0 / h 1 0 + h 0 1 / h 1 1 := by
      rw [lineForm] at h0
      by_contra hle
      nlinarith [z.im_pos, sq_nonneg z.re, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hz.le]
    have hne' : h 0 0 / h 1 0 ≠ h 0 1 / h 1 1 := by
      rw [Ne, div_eq_div_iff hc' hd]
      intro e
      have := sl2_det h
      linarith
    have hline : LineIn (fun w => p (g • w)) (geodesicUnion p G) (h 0 0 / h 1 0) (h 0 1 / h 1 1) :=
      fun w hw => by
        have e : (gm⁻¹ • g • w).re = 0 := by
          have := re_inv_smul_eq h hc' hd w
          rw [hw, mul_zero, zero_div, hh, mul_inv_rev, inv_inv, mul_smul] at this
          exact this
        show p (g • w) ∈ _
        rw [← smul_inv_smul gm (g • w)]
        exact hM.mem_geodesicUnion hp hc hG e
    have hpos : 0 < h 0 0 / h 1 0 ∧ 0 < h 0 1 / h 1 1 := by
      rcases mul_pos_iff.1 hprod with h' | h'
      · exact h'
      · linarith [h'.1, h'.2]
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact ⟨_, _, hpos.1, hlt, h0, hline⟩
    · exact ⟨_, _, hpos.2, hlt, by rw [← h0, lineForm, lineForm]; ring, hline.symm⟩
  · obtain ⟨M, hM⟩ := exists_axis_of_lineIn hp hG g huv h
    obtain ⟨M', hM'⟩ := exists_axis_of_lineIn hp hG g huv' h'
    have hρ := (Real.sqrt_pos.2 (sub_pos.2 huv)).ne'
    have hρ' := (Real.sqrt_pos.2 (sub_pos.2 huv')).ne'
    set K := (g * endsFrame u v huv)⁻¹ * (g * endsFrame u' v' huv')
    have hK : K 0 0 = (v' - u) / (√(v - u) * √(v' - u')) ∧
        K 0 1 = (u' - u) / (√(v - u) * √(v' - u')) ∧
        K 1 0 = (v - v') / (√(v - u) * √(v' - u')) ∧
        K 1 1 = (v - u') / (√(v - u) * √(v' - u')) := by
      have e : K = (endsFrame u v huv)⁻¹ * endsFrame u' v' huv' := by
        simp only [K, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [e]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, endsFrame, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
    obtain ⟨k00, k01, k10, k11⟩ := hK
    have hD : √(v - u) * √(v' - u') ≠ 0 := mul_ne_zero hρ hρ'
    by_cases hMM : M = M'
    · subst hMM
      have hd := hM.diagonal_or hp hc hM'
      rw [k00, k01, k10, k11] at hd
      simp only [div_eq_zero_iff, hD, or_false] at hd
      rcases hd with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exfalso; linarith
    · have hun : 0 < K 0 0 * K 0 1 * K 1 0 * K 1 1 := hM.unlinked hp hc hM' hMM
      rw [k00, k01, k10, k11] at hun
      have hsign : 0 < (v' - u) * (u' - u) * (v - v') * (v - u') := by
        have hD4 : 0 < (√(v - u) * √(v' - u')) ^ 4 := by positivity
        have e : (v' - u) * (u' - u) * (v - v') * (v - u') =
            (v' - u) / (√(v - u) * √(v' - u')) * ((u' - u) / (√(v - u) * √(v' - u'))) *
              ((v - v') / (√(v - u) * √(v' - u'))) * ((v - u') / (√(v - u) * √(v' - u'))) *
              (√(v - u) * √(v' - u')) ^ 4 := by
          field_simp
        rw [e]
        exact mul_pos hun hD4
      rcases lt_trichotomy v u' with h1 | h1 | h1
      · exact Or.inr (Or.inl h1)
      · rw [h1, sub_self, mul_zero] at hsign; exact absurd hsign (lt_irrefl 0)
      rcases lt_trichotomy v' u with h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inl h2))
      · rw [h2, sub_self, zero_mul, zero_mul, zero_mul] at hsign; exact absurd hsign (lt_irrefl 0)
      have h3 : 0 < (u' - u) * (v - v') := by
        by_contra hle
        have := mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (sub_pos.2 h2) (sub_pos.2 h1)).le (not_lt.1 hle)
        linarith
      rcases mul_pos_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))
  · obtain ⟨M, hM⟩ := exists_axis_of_lineIn hp hG g huv h
    obtain ⟨e00, e01, e10, e11⟩ := endsFrame_apply u v huv
    have hρ := (Real.sqrt_pos.2 (sub_pos.2 huv)).ne'
    constructor
    · intro e
      refine not_tendsPuncture_of_axis (g := g) hp hc hι hM.flip (R := R) ?_ ?_ hR <;>
        rw [← mul_assoc, inv_mul_cancel_left, Matrix.SpecialLinearGroup.coe_mul] <;>
        simp [axisFlip, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two, e01, e11, hρ, e,
          div_eq_mul_inv]
    · intro e
      refine not_tendsPuncture_of_axis (g := g) hp hc hι hM (R := R) ?_ ?_ hR <;>
        rw [inv_mul_cancel_left] <;> simp [e00, e10, hρ, e, div_eq_mul_inv]

end Teichmuller
