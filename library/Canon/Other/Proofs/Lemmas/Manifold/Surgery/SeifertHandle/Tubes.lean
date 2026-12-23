import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The planar tubes about the ellipses of a handle

Near the two ellipses the planar tubes are injective, open and disjoint from each other, and they
lie in a bounded part of the plane.

## Main results

* `Canon.SeifertHandle.injOn_tube`, `Canon.SeifertHandle.isOpen_image_tube`;
* `Canon.SeifertHandle.tube_zero_ne_tube_one`.
-/

noncomputable section

open Set Metric Topology

namespace Canon.SeifertHandle

theorem norm_tube_fst_le (i : Fin 2) (q : Circle × ℂ) :
    ‖(tube i q).1‖ ≤ 1 + 2 * ‖q.2‖ := by
  have h0 : ‖(firstTube q).1‖ ≤ 1 + 2 * ‖q.2‖ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [firstTube, abs_mul]
    have h1 := Complex.abs_re_le_norm (q.1 : ℂ)
    rw [Circle.norm_coe] at h1
    have h2 := Complex.abs_re_le_norm q.2
    have h3 := Complex.abs_im_le_norm q.2
    have h4 : |1 + q.2.re| ≤ 1 + ‖q.2‖ := (abs_add_le 1 _).trans (by rw [abs_one]; linarith)
    have h5 := mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
    linarith
  fin_cases i
  · exact h0
  · refine le_trans (le_of_eq ?_) h0
    show ‖(⟨(firstTube q).1.im, (firstTube q).1.re⟩ : ℂ)‖ = _
    simp only [Complex.norm_eq_sqrt_sq_add_sq, add_comm]

theorem continuous_tube (i : Fin 2) : Continuous (tube i) := by
  have h0 : Continuous firstTube :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun q : Circle × ℂ => ((1 + q.2.re) * (q.1 : ℂ).re, q.2.im)) (by fun_prop)).prodMk
        (by fun_prop)
  fin_cases i
  · exact h0
  · refine Continuous.comp (g := exchange) ?_ h0
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : ℂ × Circle => (p.1.im, p.1.re)) (by fun_prop)).prodMk (by fun_prop)

/-- The exchange of the ellipses is an involution. -/
theorem exchange_exchange (p : ℂ × Circle) : exchange (exchange p) = p := by
  refine Prod.ext (Complex.ext rfl rfl) ?_
  simp [exchange, mul_inv_rev]

theorem eq_of_angle_eq {a b : ℝ} (ha : |a| ≤ 6 / 5) (hb : |b| ≤ 6 / 5)
    (h : Circle.exp (3 * Real.pi / 4 * a) = Circle.exp (3 * Real.pi / 4 * b)) : a = b := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hk' : a - b = 8 / 3 * k :=
    mul_left_cancel₀ (show 3 * Real.pi / 4 ≠ 0 by positivity) (by linear_combination hk)
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h1 : -1 < k := by
    have : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    exact_mod_cast this
  have h2 : k < 1 := by
    have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain rfl : k = 0 := by omega
  simpa [sub_eq_zero] using hk'

/-- Near the ellipses the two tubes are injective. -/
theorem injOn_tube (i : Fin 2) : InjOn (tube i) (univ ×ˢ ball (0 : ℂ) (1 / 5)) := by
  have h0 : InjOn firstTube (univ ×ˢ ball (0 : ℂ) (1 / 5)) := by
    rintro ⟨z, w⟩ ⟨-, hw⟩ ⟨z', w'⟩ ⟨-, hw'⟩ e
    rw [mem_ball_zero_iff] at hw hw'
    dsimp only at hw hw'
    have hr := abs_le.1 (Complex.abs_re_le_norm w)
    have hr' := abs_le.1 (Complex.abs_re_le_norm w')
    simp only [firstTube, Prod.mk.injEq, Complex.mk.injEq] at e
    have hbound : ∀ (u : Circle) (v : ℂ), ‖v‖ < 1 / 5 → |(1 + v.re) * (u : ℂ).im| ≤ 6 / 5 :=
      fun u v hv => by
        have := abs_le.1 (Complex.abs_re_le_norm v)
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + v.re)]
        have h1 := Complex.abs_im_le_norm (u : ℂ)
        rw [Circle.norm_coe] at h1
        nlinarith [abs_nonneg (u : ℂ).im]
    have hi := eq_of_angle_eq (hbound z w hw) (hbound z' w' hw') e.2
    have hz : ((1 + w.re : ℝ) : ℂ) * z = ((1 + w'.re : ℝ) : ℂ) * z' := by
      apply Complex.ext <;> simp [e.1.1, hi]
    have hn := congrArg norm hz
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hn
    rw [hn] at hz
    exact Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) hz))
      (Complex.ext (by linarith) e.1.2)
  fin_cases i
  · exact h0
  · exact fun p hp q hq e =>
      h0 hp hq (by simpa [tube, exchange_exchange] using congrArg exchange e)

/-- Near the ellipses the two tubes are open. -/
theorem isOpen_image_tube (i : Fin 2) {U : Set (Circle × ℂ)} (hU : IsOpen U)
    (hsub : U ⊆ univ ×ˢ ball (0 : ℂ) (1 / 5)) : IsOpen (tube i '' U) := by
  let H : Set (Circle × ℂ) := {q | 0 < 1 + q.2.re}
  let P : Circle × ℂ → ℂ × ℝ := fun q => (((1 + q.2.re : ℝ) : ℂ) * q.1, q.2.im)
  let Q : ℂ × ℝ → Circle × ℂ := fun p => (Circle.exp p.1.arg, ⟨‖p.1‖ - 1, p.2⟩)
  have hQP : ∀ q ∈ H, Q (P q) = q := fun q hq => by
    refine Prod.ext ?_ ?_
    · simp only [Q, P]
      rw [Complex.arg_real_mul _ hq, Circle.exp_arg]
    · apply Complex.ext
      · show ‖((1 + q.2.re : ℝ) : ℂ) * q.1‖ - 1 = q.2.re
        rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (show 0 < 1 + q.2.re from hq)]
        ring
      · simp [Q, P]
  have hPQ : ∀ p : ℂ × ℝ, p.1 ≠ 0 → P (Q p) = p := fun p hp => by
    refine Prod.ext ?_ rfl
    simp only [P, Q]
    rw [add_sub_cancel, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hQc : ContinuousOn Q {p | p.1 ≠ 0} := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.prodMk ?_ (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (f := fun p : ℂ × ℝ => (‖p.1‖ - 1, p.2)) (by fun_prop))
    refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine ((continuousAt_id.fst.div (Complex.continuous_ofReal.continuousAt.comp
      continuousAt_fst.norm) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)))).congr ?_
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hp] with p' hp'
    show _ = ((Circle.exp p'.1.arg : Circle) : ℂ)
    simp only [Pi.div_apply, Function.comp_apply, id_eq]
    rw [Circle.coe_exp, div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp')), mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  let L : ℂ × ℝ → ℂ × Circle := fun p => (⟨p.1.re, p.2⟩, Circle.exp (3 * Real.pi / 4 * p.1.im))
  have hL : IsOpenMap L := by
    let A : ℂ × ℝ ≃ₜ ℂ × ℝ :=
      { toFun := fun p => (⟨p.1.re, p.2⟩, 3 * Real.pi / 4 * p.1.im)
        invFun := fun p => (⟨p.1.re, p.2 / (3 * Real.pi / 4)⟩, p.1.im)
        left_inv := fun p => by
          refine Prod.ext (Complex.ext rfl ?_) rfl
          field_simp
        right_inv := fun p => by
          refine Prod.ext (Complex.ext rfl rfl) ?_
          field_simp
        continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun p : ℂ × ℝ => (p.1.re, p.2)) (by fun_prop)).prodMk (by fun_prop)
        continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun p : ℂ × ℝ => (p.1.re, p.2 / (3 * Real.pi / 4))) (by fun_prop)).prodMk
            (by fun_prop) }
    exact (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isOpenMap).comp A.isOpenMap
  have hUH : U ⊆ H := fun q hq => by
    have := abs_le.1 (Complex.abs_re_le_norm q.2)
    have := mem_ball_zero_iff.1 (hsub hq).2
    show 0 < 1 + q.2.re
    linarith
  have hPU : IsOpen (P '' U) := by
    have : P '' U = {p | p.1 ≠ 0} ∩ Q ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt (hUH hq))) (Circle.coe_ne_zero _),
          ?_⟩
        rw [mem_preimage, hQP q (hUH hq)]
        exact hq
      · rintro ⟨hp, hq⟩
        exact ⟨Q p, hq, hPQ p hp⟩
    rw [this]
    exact hQc.isOpen_inter_preimage (isOpen_ne.preimage continuous_fst) hU
  have h0 : IsOpen (firstTube '' U) := by
    have e : firstTube = L ∘ P := funext fun q => by
      refine Prod.ext (Complex.ext ?_ rfl) ?_ <;> simp [firstTube, L, P]
    rw [e, image_comp]
    exact hL _ hPU
  fin_cases i
  · exact h0
  · let E : ℂ × Circle ≃ₜ ℂ × Circle :=
      { toFun := exchange
        invFun := exchange
        left_inv := exchange_exchange
        right_inv := exchange_exchange
        continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun p : ℂ × Circle => (p.1.im, p.1.re)) (by fun_prop)).prodMk (by fun_prop)
        continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun p : ℂ × Circle => (p.1.im, p.1.re)) (by fun_prop)).prodMk (by fun_prop) }
    show IsOpen ((exchange ∘ firstTube) '' U)
    rw [image_comp]
    exact E.isOpenMap _ h0

/-- The two tubes of radius at most a tenth are disjoint. -/
theorem tube_zero_ne_tube_one {p q : Circle × ℂ} (hp : ‖p.2‖ ≤ 1 / 10) (hq : ‖q.2‖ ≤ 1 / 10) :
    tube 0 p ≠ tube 1 q := by
  obtain ⟨z, w⟩ := p
  obtain ⟨z', w'⟩ := q
  intro e
  dsimp only at hp hq
  change firstTube (z, w) = exchange (firstTube (z', w')) at e
  simp only [exchange, firstTube, Prod.mk.injEq, Complex.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  have hb : ∀ (u : Circle) (v : ℂ), ‖v‖ ≤ 1 / 10 → |(1 + v.re) * (u : ℂ).re| ≤ 1 / 10 →
      9 / 10 * (9 / 10) ≤ |(1 + v.re) * (u : ℂ).im| ∧ |(1 + v.re) * (u : ℂ).im| ≤ 11 / 10 :=
    fun u v hv hre => by
      have hr := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
      have hz := Circle.normSq_coe u
      rw [Complex.normSq_apply] at hz
      have hre2 := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10) |>.2 hre
      rw [sq_abs] at hre2
      have hsum : ((1 + v.re) * (u : ℂ).im) ^ 2 + ((1 + v.re) * (u : ℂ).re) ^ 2 =
          (1 + v.re) ^ 2 := by linear_combination (1 + v.re) ^ 2 * hz
      have hlo : (9 / 10 : ℝ) ^ 2 ≤ (1 + v.re) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hhi : (1 + v.re) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      constructor
      · refine (sq_le_sq₀ (by norm_num) (abs_nonneg _)).1 ?_
        rw [sq_abs]
        nlinarith
      · refine (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1 ?_
        rw [sq_abs]
        nlinarith [mul_self_nonneg ((1 + v.re) * (u : ℂ).re)]
  obtain ⟨hA1, hA2⟩ := hb z w hp (e1 ▸ (Complex.abs_im_le_norm w').trans hq)
  obtain ⟨hB1, hB2⟩ := hb z' w' hq (e2 ▸ (Complex.abs_im_le_norm w).trans hp)
  generalize (1 + w.re) * (z : ℂ).im = A at hA1 hA2 e3
  generalize (1 + w'.re) * (z' : ℂ).im = B at hB1 hB2 e3
  rw [← Circle.exp_neg, ← Circle.exp_add, Circle.exp_eq_exp] at e3
  obtain ⟨k, hk⟩ := e3
  have hk' : A + B = 4 / 3 + 8 / 3 * k :=
    mul_left_cancel₀ (show 3 * Real.pi / 4 ≠ 0 by positivity) (by linear_combination hk)
  obtain ⟨a1, a2⟩ := abs_le.1 hA2
  obtain ⟨b1, b2⟩ := abs_le.1 hB2
  have k1 : -2 < k := by
    have : ((-2 : ℤ) : ℝ) < k := by push_cast; linarith
    exact_mod_cast this
  have k2 : k < 1 := by
    have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  rcases (show k = 0 ∨ k = -1 by omega) with rfl | rfl <;>
    rcases le_abs.1 hA1 with ha | ha <;> rcases le_abs.1 hB1 with hb' | hb' <;>
      push_cast at hk' <;> linarith

end Canon.SeifertHandle

end
