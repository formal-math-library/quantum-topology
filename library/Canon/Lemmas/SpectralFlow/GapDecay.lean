/-
Solutions of a flow equation decay where the operator has a gap.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Decay from a gap

Let `T` be a symmetric operator on an inner product space with a gap around zero, and let `w` solve
`w' = T w + η` on a long interval, where `η` is small.  Then `w` is exponentially small in the
middle of the interval.  No projection to the positive and the negative part of the spectrum is
needed: the function `q = ⟪T w, w⟫` satisfies `q' ≥ g |q|` up to an error, and so it is small inside
the interval if it is small at the ends.

## Main results

* `SpectralFlow.monotoneOn_exp_mul`: integrating factors.
* `SpectralFlow.abs_le_of_mul_abs_add_le`: the comparison of functions with `q' ≥ g |q|`.
* `SpectralFlow.hasDerivWithinAt_inner_apply`: the derivative of the quadratic form along a path.
* `SpectralFlow.exists_norm_le_exp_of_abs_inner_le`: the decay, for a gap along the solution.
* `SpectralFlow.exists_norm_le_exp`: the decay.
-/

open Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

/-- **Integrating factors.**  If `f' + p' f` is not negative, then `exp p * f` increases. -/
theorem monotoneOn_exp_mul {D : Set ℝ} (hD : Convex ℝ D) {f f' p p' : ℝ → ℝ}
    (hf : ∀ s ∈ D, HasDerivWithinAt f (f' s) D s) (hp : ∀ s ∈ D, HasDerivWithinAt p (p' s) D s)
    (h : ∀ s ∈ D, 0 ≤ f' s + p' s * f s) : MonotoneOn (fun s => Real.exp (p s) * f s) D := by
  have h1 (s) (hs : s ∈ D) := (hp s hs).exp.mul (hf s hs)
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (fun s hs => (h1 s hs).continuousWithinAt)
    (fun s hs => (h1 s (interior_subset hs)).mono interior_subset) fun s hs => ?_
  linarith [mul_nonneg (Real.exp_pos (p s)).le (h s (interior_subset hs))]

/-- **Comparison on an interval.**  A function whose derivative is at least a multiple of its
absolute value, up to an error, is small inside an interval if it is small at the ends. -/
theorem abs_le_of_mul_abs_add_le {f f' h h' : ℝ → ℝ} {a b g : ℝ} (hg : 0 ≤ g)
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hh : ∀ s ∈ Icc a b, HasDerivWithinAt h (h' s) (Icc a b) s)
    (hle : ∀ s ∈ Icc a b, g * |f s| + |h' s| ≤ f' s + g * h s) (ha : |f a| ≤ h a)
    (hb : |f b| ≤ h b) {s : ℝ} (hs : s ∈ Icc a b) : |f s| ≤ h s := by
  have hab := hs.1.trans hs.2
  have hk (k t : ℝ) : HasDerivWithinAt (fun t => k * t) k (Icc a b) t :=
    (hasDerivAt_const_mul k).hasDerivWithinAt
  refine abs_le.2 ⟨neg_le_iff_add_nonneg'.2 ?_, sub_nonpos.1 ?_⟩
  · refine nonneg_of_mul_nonneg_right ((mul_nonneg (Real.exp_pos _).le
      (neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le ha))).trans (monotoneOn_exp_mul (convex_Icc a b)
        (fun t ht => (hh t ht).fun_add (hf t ht)) (fun t _ => hk g t) (fun t ht => ?_)
          (left_mem_Icc.2 hab) hs hs.1)) (Real.exp_pos _)
    linarith [hle t ht, mul_le_mul_of_nonneg_left (neg_abs_le (f t)) hg, neg_abs_le (h' t)]
  · refine nonpos_of_mul_nonpos_right ((monotoneOn_exp_mul (convex_Icc a b)
      (fun t ht => (hf t ht).fun_sub (hh t ht)) (fun t _ => hk (-g) t) (fun t ht => ?_) hs
        (right_mem_Icc.2 hab) hs.2).trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.2 ((le_abs_self _).trans hb)))) (Real.exp_pos _)
    linarith [hle t ht, mul_le_mul_of_nonneg_left (le_abs_self (f t)) hg, le_abs_self (h' t)]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}

/-- The derivative of the quadratic form of a symmetric operator along a path. -/
theorem hasDerivWithinAt_inner_apply (hT : T.IsSymmetric) {w : ℝ → S} {w' : S} {D : Set ℝ} {s : ℝ}
    (hw : HasDerivWithinAt w w' D s) (hc : ContinuousWithinAt (fun s => T (w s)) D s) :
    HasDerivWithinAt (fun s => ⟪T (w s), w s⟫) (2 * ⟪T (w s), w'⟫) D s := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hw ⊢
  have h1 := ((hc.mono sdiff_subset).tendsto.add_const (T (w s))).inner (𝕜 := ℝ) hw
  rw [← two_smul ℝ, real_inner_smul_left] at h1
  refine h1.congr fun t => ?_
  rw [slope_def_module, slope_def_module, real_inner_smul_right, smul_eq_mul, inner_add_left,
    inner_sub_right, inner_sub_right, hT (w s) (w t), real_inner_comm (w s) (T (w t))]
  ring

/-- The derivative of the quadratic form along a solution bounds the square of `T w`. -/
theorem sq_norm_le_two_mul_inner {x y : S} {m : ℝ} (h : ‖y‖ ≤ ‖x‖ / 4 + m) :
    ‖x‖ ^ 2 ≤ 2 * ⟪x, x + y⟫ + 2 * m ^ 2 := by
  rw [inner_add_right, real_inner_self_eq_norm_sq]
  linarith [neg_le_of_abs_le (abs_real_inner_le_norm x y), sq_nonneg (‖x‖ - 2 * m),
    mul_le_mul_of_nonneg_left h (norm_nonneg x)]

variable {g : ℝ} {w η : ℝ → S}

/-- If the quadratic form is small on an interval of length one, then so is the solution at the
start of the interval. -/
theorem sq_norm_le_of_abs_inner_le (hT : T.IsSymmetric) (hg : 0 < g) {s κ K : ℝ} (hK : 0 ≤ K)
    (hgap : ∀ t ∈ Icc s (s + 1), g * ‖w t‖ ≤ ‖T (w t)‖)
    (hw : ∀ t ∈ Icc s (s + 1), HasDerivWithinAt w (T (w t) + η t) (Icc s (s + 1)) t)
    (hc : ContinuousOn (fun t => T (w t)) (Icc s (s + 1)))
    (hη : ∀ t ∈ Icc s (s + 1), ‖η t‖ ≤ ‖T (w t)‖ / 4 + κ)
    (hq : ∀ t ∈ Icc s (s + 1), |⟪T (w t), w t⟫| ≤ K * κ ^ 2) :
    ‖w s‖ ^ 2 ≤ κ ^ 2 * ((2 * K + 2) / g ^ 2 + 2 * K / g + 2 * K + 4 / g) := by
  have hs0 : s ∈ Icc s (s + 1) := left_mem_Icc.2 (by linarith)
  have hat {t} (ht : t ∈ Ioo s (s + 1)) : Icc s (s + 1) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hd (t) (ht : t ∈ Icc s (s + 1)) := hasDerivWithinAt_inner_apply hT (hw t ht) (hc t ht)
  -- a time at which `T w` is small
  obtain ⟨t, ht, hqt⟩ := exists_hasDerivAt_eq_slope (fun t => ⟪T (w t), w t⟫) _ (lt_add_one s)
    (fun t ht => (hd t ht).continuousWithinAt) fun t ht =>
      (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (hat ht)
  rw [add_sub_cancel_left, div_one] at hqt
  have ht' := Ioo_subset_Icc_self ht
  have hwt : ‖w t‖ ^ 2 ≤ (2 * K + 2) * κ ^ 2 / g ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
    refine (pow_le_pow_left₀ (by positivity) (hgap t ht') 2).trans ?_
    linarith [sq_norm_le_two_mul_inner (hη t ht'), neg_le_of_abs_le (hq s hs0),
      le_of_abs_le (hq (s + 1) (right_mem_Icc.2 (by linarith)))]
  -- from there to `s`
  have hp {r} (hr : r ∈ Icc s (s + 1)) :
      HasDerivWithinAt (fun t => ‖w t‖ ^ 2 + ⟪T (w t), w t⟫ / g)
        (2 * ⟪w r, T (w r) + η r⟫ + 2 * ⟪T (w r), T (w r) + η r⟫ / g) (Icc s (s + 1)) r :=
    (hw r hr).norm_sq.fun_add ((hd r hr).div_const g)
  have hsub : Icc s t ⊆ Icc s (s + 1) := Icc_subset_Icc_right ht.2.le
  obtain ⟨r, hr, hpr⟩ := exists_hasDerivAt_eq_slope (fun t => ‖w t‖ ^ 2 + ⟪T (w t), w t⟫ / g) _
    ht.1 (fun r hr => ((hp (hsub hr)).mono hsub).continuousWithinAt) fun r hr =>
      (hp (hsub (Ioo_subset_Icc_self hr))).hasDerivAt (hat ⟨hr.1, hr.2.trans ht.2⟩)
  have hr' := hsub (Ioo_subset_Icc_self hr)
  have h1 : -(2 * K * κ ^ 2 + 4 * κ ^ 2 / g) ≤
      2 * ⟪w r, T (w r) + η r⟫ + 2 * ⟪T (w r), T (w r) + η r⟫ / g := by
    have h2 : -(‖T (w r)‖ * (‖T (w r)‖ / 4 + κ)) ≤ g * ⟪w r, η r⟫ := by
      linarith [mul_le_mul (hgap r hr') (hη r hr') (norm_nonneg _) (norm_nonneg _),
        mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_real_inner_le_norm (w r) (η r))) hg.le]
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hg]
    have h4 : g * (2 * ⟪w r, T (w r) + η r⟫ + 2 * ⟪T (w r), T (w r) + η r⟫ / g -
        -(2 * K * κ ^ 2 + 4 * κ ^ 2 / g)) = 2 * (g * ⟪T (w r), w r⟫) + 2 * (g * ⟪w r, η r⟫) +
          2 * ⟪T (w r), T (w r) + η r⟫ + g * (2 * K * κ ^ 2) + 4 * κ ^ 2 := by
      rw [inner_add_right (w r), real_inner_comm (T (w r)) (w r)]
      field_simp
      ring
    rw [h4]
    linarith [sq_norm_le_two_mul_inner (hη r hr'), sq_nonneg (‖T (w r)‖ - 2 * κ),
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hq r hr')) hg.le]
  rw [hpr, le_div_iff₀ (sub_pos.2 ht.1)] at h1
  have h6 : (2 * K * κ ^ 2 + 4 * κ ^ 2 / g) * (t - s) ≤ 2 * K * κ ^ 2 + 4 * κ ^ 2 / g :=
    mul_le_of_le_one_right (by positivity) (by linarith [ht.2])
  have h7 := div_le_div_of_nonneg_right (sub_le_sub (le_of_abs_le (hq t ht'))
    (neg_le_of_abs_le (hq s hs0))) hg.le
  rw [sub_div] at h7
  have h8 : κ ^ 2 * ((2 * K + 2) / g ^ 2 + 2 * K / g + 2 * K + 4 / g) =
    (2 * K + 2) * κ ^ 2 / g ^ 2 + (K * κ ^ 2 - -(K * κ ^ 2)) / g +
      (2 * K * κ ^ 2 + 4 * κ ^ 2 / g) := by ring
  linarith

/-- The quadratic form along a solution is exponentially small in the middle of an interval. -/
theorem abs_inner_le_exp (hT : T.IsSymmetric) {a b δ M : ℝ} (hδ : 0 < δ) (hg : 4 * δ < g)
    (hgap : ∀ s ∈ Icc a b, g * ‖w s‖ ≤ ‖T (w s)‖)
    (hw : ∀ s ∈ Icc a b, HasDerivWithinAt w (T (w s) + η s) (Icc a b) s)
    (hc : ContinuousOn (fun s => T (w s)) (Icc a b))
    (hη : ∀ s ∈ Icc a b, ‖η s‖ ≤ ‖T (w s)‖ / 4 +
      M * (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s))))
    (ha : |⟪T (w a), w a⟫| ≤ M ^ 2) (hb : |⟪T (w b), w b⟫| ≤ M ^ 2) {s : ℝ} (hs : s ∈ Icc a b) :
    |⟪T (w s), w s⟫| ≤ (1 + 4 / g) *
      (M * (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s)))) ^ 2 := by
  have hg0 : 0 < g := by linarith
  set K := 1 + 4 / g with hK
  have hKg : 2 ≤ K * (g - 2 * δ) := by
    have : K * g = g + 4 := by rw [hK]; field_simp
    nlinarith
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  set k := fun s => Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s)) with hk
  set k' := fun s => Real.exp (-δ * (b - s)) * δ - Real.exp (-δ * (s - a)) * δ with hk'
  have hkd (t : ℝ) : HasDerivAt k (k' t) t := by
    refine ((((hasDerivAt_id t).sub_const a).const_mul (-δ)).exp.add
      (((hasDerivAt_id t).const_sub b).const_mul (-δ)).exp).congr_deriv ?_
    simp only [hk', id]
    ring
  have hkk (t : ℝ) : |k' t| ≤ δ * k t := by
    have h1 := mul_pos (Real.exp_pos (-δ * (t - a))) hδ
    have h2 := mul_pos (Real.exp_pos (-δ * (b - t))) hδ
    exact abs_le.2 ⟨by simp only [hk, hk']; linarith, by simp only [hk, hk']; linarith⟩
  have hend {t} (h : 1 ≤ k t) : M ^ 2 ≤ K * (M * k t) ^ 2 := by
    rw [mul_pow, mul_left_comm]
    exact le_mul_of_one_le_right (sq_nonneg M) (one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ h))
  have hh (t : ℝ) : HasDerivAt (fun t => K * (M * k t) ^ 2) (2 * K * M ^ 2 * k t * k' t) t :=
    ((((hkd t).const_mul M).fun_pow 2).const_mul K).congr_deriv (by ring)
  refine abs_le_of_mul_abs_add_le hg0.le
    (fun t ht => hasDerivWithinAt_inner_apply hT (hw t ht) (hc t ht))
    (fun t _ => (hh t).hasDerivWithinAt) (fun t ht => ?_)
    (ha.trans (hend (by simp [hk, Real.exp_nonneg])))
    (hb.trans (hend (by simp [hk, Real.exp_nonneg]))) hs
  have h0 : 0 ≤ 2 * K * M ^ 2 * k t := by positivity
  have h1 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (T (w t)) (w t)) hg0.le
  have h2 := mul_le_mul_of_nonneg_left (hgap t ht) (norm_nonneg (T (w t)))
  have h3 := mul_le_mul_of_nonneg_left hKg (sq_nonneg (M * k t))
  rw [abs_mul, abs_of_nonneg h0]
  linarith [sq_norm_le_two_mul_inner (hη t ht), mul_le_mul_of_nonneg_left (hkk t) h0]

variable (S) in
/-- **Decay from a gap along a solution**, if the quadratic form is bounded at the ends. -/
theorem exists_norm_le_exp_of_abs_inner_le {δ : ℝ} (hδ : 0 < δ) (hg : 4 * δ < g) :
    ∃ C, ∀ (T : Module.End ℝ S), T.IsSymmetric → ∀ (a b M : ℝ) (w η : ℝ → S), 0 ≤ M →
      (∀ s ∈ Icc a b, g * ‖w s‖ ≤ ‖T (w s)‖) →
      (∀ s ∈ Icc a b, HasDerivWithinAt w (T (w s) + η s) (Icc a b) s) →
      ContinuousOn (fun s => T (w s)) (Icc a b) →
      (∀ s ∈ Icc a b, ‖η s‖ ≤ ‖T (w s)‖ / 4 +
        M * (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s)))) →
      |⟪T (w a), w a⟫| ≤ M ^ 2 → |⟪T (w b), w b⟫| ≤ M ^ 2 → ∀ s, a ≤ s → s ≤ b - 1 →
        ‖w s‖ ≤ C * M * (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s))) := by
  have hg0 : 0 < g := by linarith
  set K := 1 + 4 / g with hK
  refine ⟨Real.exp δ * √((2 * K + 2) / g ^ 2 + 2 * K / g + 2 * K + 4 / g),
    fun T hT a b M w η hM hgap hw hc hη ha hb s hs hs' => ?_⟩
  set κ := M * (Real.exp δ * (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s)))) with hκ
  have hkκ {t} (ht : t ∈ Icc s (s + 1)) :
      M * (Real.exp (-δ * (t - a)) + Real.exp (-δ * (b - t))) ≤ κ := by
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    refine add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) <;> nlinarith [ht.1, ht.2]
  have hsub : Icc s (s + 1) ⊆ Icc a b := Icc_subset_Icc hs (by linarith)
  have h1 := sq_norm_le_of_abs_inner_le hT hg0 (by positivity : 0 ≤ K)
    (fun t ht => hgap t (hsub ht)) (fun t ht => (hw t (hsub ht)).mono hsub) (hc.mono hsub)
    (fun t ht => (hη t (hsub ht)).trans (add_le_add_right (hkκ ht) _))
    fun t ht => (abs_inner_le_exp hT hδ hg hgap hw hc hη ha hb (hsub ht)).trans
      (by gcongr; exact hkκ ht)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans_eq ?_)
  rw [hκ, mul_pow _ (Real.exp _ + _), mul_pow _ M, mul_pow _ √_, Real.sq_sqrt (by positivity)]
  ring

/-- **Decay from a gap.**  Let a symmetric operator have a gap around zero.  The solutions of the
flow equation on a long interval, up to a small error, are exponentially small in the middle of
it. -/
theorem exists_norm_le_exp {T : Module.End ℝ S} (hT : T.IsSymmetric) {g ε δ : ℝ}
    (hgap : ∀ v, g * ‖v‖ ≤ ‖T v‖) (hδ : 0 < δ) (hg : 4 * δ < g) (hε : ε * (1 + 1 / g) ≤ 1 / 4) :
    ∃ C, ∀ (a b M : ℝ) (w η : ℝ → S),
      (∀ s ∈ Icc a b, HasDerivWithinAt w (T (w s) + η s) (Icc a b) s) →
      ContinuousOn (fun s => T (w s)) (Icc a b) →
      (∀ s ∈ Icc a b, ‖η s‖ ≤ ε * (‖w s‖ + ‖T (w s)‖) +
        M * (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s)))) →
      ‖w a‖ ≤ M → ‖T (w a)‖ ≤ M → ‖w b‖ ≤ M → ‖T (w b)‖ ≤ M →
      ∀ s, a + 1 ≤ s → s ≤ b - 1 →
        ‖w s‖ ≤ C * M * (Real.exp (-δ * (s - a)) + Real.exp (-δ * (b - s))) := by
  obtain ⟨C, hC⟩ := exists_norm_le_exp_of_abs_inner_le S hδ hg
  refine ⟨C, fun a b M w η hw hc hη hwa hTa hwb hTb s hs hs' => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans hwa
  have hq {t} (h1 : ‖w t‖ ≤ M) (h2 : ‖T (w t)‖ ≤ M) : |⟪T (w t), w t⟫| ≤ M ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul h2 h1 (norm_nonneg _) hM).trans_eq (sq M).symm)
  refine hC T hT a b M w η hM (fun t _ => hgap (w t)) hw hc (fun t ht => (hη t ht).trans
    (add_le_add_left ?_ _)) (hq hwa hTa) (hq hwb hTb) s (by linarith) hs'
  have h1 : ‖w t‖ + ‖T (w t)‖ ≤ (1 + 1 / g) * ‖T (w t)‖ := by
    rw [add_mul, one_mul, one_div_mul_eq_div, add_comm]
    exact add_le_add_right ((le_div_iff₀' (by linarith)).2 (hgap (w t))) _
  rcases le_total 0 ε with h | h
  · linarith [mul_le_mul_of_nonneg_left h1 h, mul_le_mul_of_nonneg_right hε (norm_nonneg (T (w t)))]
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by positivity)

end SpectralFlow
