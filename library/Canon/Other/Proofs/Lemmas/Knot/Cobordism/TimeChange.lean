import Canon.Other.Proofs.Lemmas.Braid.Braiding.Ramp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Changes of time fixing neighbourhoods of the ends

A piecewise linear increasing change of time, rounded at its knots, is an increasing
diffeomorphism of the line. When it fixes all times outside a closed interval inside `(0, 1)`, the
straight family from the identity to it is a smooth family of such diffeomorphisms with a smooth
family of inverses.

## Main definitions

* `TimeChange`: an increasing diffeomorphism of the line fixing what lies outside the middle;
* `TimeChange.bend`: a piecewise linear change of time with rounded knots;
* `TimeChange.interp`: the family from the identity to a change of time.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon

open Braiding (ramp rampSlope hasDerivAt_ramp contDiff_ramp)

/-- An increasing smooth change of time that fixes every time outside `[margin, 1 - margin]`. -/
structure TimeChange where
  /-- The new time as a function of the old one. -/
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ t, 0 < deriv toFun t
  /-- The width of the intervals at the two ends on which the change is the identity. -/
  margin : ℝ
  margin_pos : 0 < margin
  margin_lt : margin < 1 / 2
  eq_self : ∀ t, t ∉ Icc margin (1 - margin) → toFun t = t

namespace TimeChange

/-! ### Rounded piecewise linear functions -/

/-- The identity plus rounded kinks: at each knot `b i`, `i < n`, the slope changes by `c i`. -/
def bend (δ : ℝ) (b c : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  t + ∑ i ∈ Finset.range n, c i * (δ * ramp ((t - b i) / δ))

/-- The slope of `bend`. -/
def bendSlope (δ : ℝ) (b c : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.range n, c i * rampSlope ((t - b i) / δ)

variable {δ : ℝ} {b c : ℕ → ℝ} {n : ℕ}

theorem hasDerivAt_bend (hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (bend δ b c n) (bendSlope δ b c n t) t := by
  refine (hasDerivAt_id t).add (HasDerivAt.fun_sum fun i _ => ?_)
  have h := (((hasDerivAt_ramp ((t - b i) / δ)).comp t
    (((hasDerivAt_id t).sub_const (b i)).div_const δ)).const_mul δ).const_mul (c i)
  convert! h using 1
  field_simp

theorem contDiff_bend : ContDiff ℝ ∞ (bend δ b c n) :=
  contDiff_id.add (ContDiff.sum fun _ _ =>
    contDiff_const.mul (contDiff_const.mul
      (contDiff_ramp.comp ((contDiff_id.sub contDiff_const).div_const δ))))

/-- Away from the roundings the bend is piecewise linear. -/
theorem bend_eq (hδ : 0 < δ) {t : ℝ} (ht : ∀ i < n, δ ≤ |t - b i|) :
    bend δ b c n t = t + ∑ i ∈ Finset.range n, c i * max 0 (t - b i) := by
  refine congrArg (t + ·) (Finset.sum_congr rfl fun i hi => congrArg (c i * ·) ?_)
  rcases le_abs.1 (ht i (Finset.mem_range.1 hi)) with h | h
  · rw [Braiding.ramp_eq_self (by rw [le_div_iff₀ hδ]; linarith), max_eq_right (by linarith)]
    field_simp
  · rw [Braiding.ramp_eq_zero (by rw [div_le_iff₀ hδ]; linarith), max_eq_left (by linarith),
      mul_zero]

/-- Knots further apart than the roundings and positive slopes between them give a positive
slope everywhere. -/
theorem bendSlope_pos (hδ : 0 < δ) (hgap : ∀ i, i + 1 < n → b i + 2 * δ ≤ b (i + 1))
    (hsum : ∀ k ≤ n, 0 < 1 + ∑ i ∈ Finset.range k, c i) (t : ℝ) :
    0 < bendSlope δ b c n t := by
  induction n with
  | zero => simp [bendSlope]
  | succ m ih =>
    have hrec := ih (fun i hi => hgap i (by omega)) fun k hk => hsum k (by omega)
    rw [bendSlope, Finset.sum_range_succ, ← add_assoc]
    rw [bendSlope] at hrec
    by_cases ht : t ≤ b m - δ
    · rw [Braiding.rampSlope_eq_zero (by rw [div_le_iff₀ hδ]; linarith)]
      simpa using hrec
    have hm : ∀ i j, i ≤ j → j < m + 1 → b i ≤ b j := by
      intro i j hij hj
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ihj =>
        have := hgap j hj
        linarith [ihj (by omega)]
    have hone : ∀ i ∈ Finset.range m, c i * rampSlope ((t - b i) / δ) = c i := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have := hgap i (by omega)
      have := hm (i + 1) m (by omega) (by omega)
      rw [Braiding.rampSlope_eq_one (by rw [le_div_iff₀ hδ]; linarith), mul_one]
    rw [Finset.sum_congr rfl hone]
    set s := rampSlope ((t - b m) / δ)
    have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
    have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
    have h0 := hsum m (by omega)
    have h1 := hsum (m + 1) le_rfl
    rw [Finset.sum_range_succ] at h1
    rcases le_or_gt 0 (c m) with h | h
    · nlinarith [mul_nonneg h hs0]
    · nlinarith [mul_le_mul_of_nonpos_left hs1 h.le]

/-- The change of time given by knots in the middle whose kinks cancel in slope and in value. -/
def ofBend (δ : ℝ) (b c : ℕ → ℝ) (n : ℕ) (margin : ℝ) (hδ : 0 < δ) (hm : 0 < margin)
    (hm' : margin < 1 / 2) (hb : ∀ i < n, margin + δ ≤ b i ∧ b i + δ ≤ 1 - margin)
    (hgap : ∀ i, i + 1 < n → b i + 2 * δ ≤ b (i + 1))
    (hsum : ∀ k ≤ n, 0 < 1 + ∑ i ∈ Finset.range k, c i)
    (h0 : ∑ i ∈ Finset.range n, c i = 0) (h1 : ∑ i ∈ Finset.range n, c i * b i = 0) :
    TimeChange where
  toFun := bend δ b c n
  smooth := contDiff_bend
  deriv_pos t := by
    rw [(hasDerivAt_bend hδ.ne' t).deriv]
    exact bendSlope_pos hδ hgap hsum t
  margin := margin
  margin_pos := hm
  margin_lt := hm'
  eq_self t ht := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [bend_eq hδ fun i hi => le_abs.2 (Or.inr (by linarith [(hb i hi).1])),
        add_eq_left]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [max_eq_left (by linarith [(hb i (Finset.mem_range.1 hi)).1]), mul_zero]
    · rw [bend_eq hδ fun i hi => le_abs.2 (Or.inl (by linarith [(hb i hi).2])),
        add_eq_left]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [max_eq_right (by linarith [(hb i (Finset.mem_range.1 hi)).2] : 0 ≤ t - b i)]]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h0, h1]
      simp

/-! ### The straight family from the identity -/

variable (h : TimeChange)

theorem hasDerivAt (t : ℝ) : HasDerivAt h.toFun (deriv h.toFun t) t :=
  ((h.smooth.differentiable (by simp)) t).hasDerivAt

theorem strictMono : StrictMono h.toFun := strictMono_of_deriv_pos h.deriv_pos

theorem apply_zero : h.toFun 0 = 0 :=
  h.eq_self 0 fun hm => absurd hm.1 (not_le.2 h.margin_pos)

theorem apply_one : h.toFun 1 = 1 :=
  h.eq_self 1 fun hm => absurd hm.2 (not_le.2 (by linarith [h.margin_pos]))

theorem mem_Icc_iff (t : ℝ) : h.toFun t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  conv_lhs => rw [mem_Icc, ← h.apply_zero, ← h.apply_one]
  rw [h.strictMono.le_iff_le, h.strictMono.le_iff_le, mem_Icc]

/-- The time at stage `s` of the straight family from the identity. -/
def mix (s t : ℝ) : ℝ :=
  t + Real.smoothTransition s * (h.toFun t - t)

theorem hasDerivAt_mix (s t : ℝ) :
    HasDerivAt (h.mix s) (1 + Real.smoothTransition s * (deriv h.toFun t - 1)) t :=
  (hasDerivAt_id t).add (((h.hasDerivAt t).sub (hasDerivAt_id t)).const_mul _)

theorem deriv_mix_pos (s t : ℝ) :
    0 < 1 + Real.smoothTransition s * (deriv h.toFun t - 1) := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have h2 := h.deriv_pos t
  nlinarith [mul_nonneg h0 h2.le, mul_pos h2 (show (0 : ℝ) < 1 by norm_num)]

theorem mix_eq_self {t : ℝ} (ht : t ∉ Icc h.margin (1 - h.margin)) (s : ℝ) : h.mix s t = t := by
  rw [mix, h.eq_self t ht, sub_self, mul_zero, add_zero]

theorem strictMono_mix (s : ℝ) : StrictMono (h.mix s) :=
  strictMono_of_hasDerivAt_pos (h.hasDerivAt_mix s) (h.deriv_mix_pos s)

theorem surjective_mix (s : ℝ) : Function.Surjective (h.mix s) := by
  intro y
  set l := min y 0 - 1
  set r := max y 1 + 1
  have hl : h.mix s l = l := h.mix_eq_self (fun hm => by
    linarith [hm.1, min_le_right y 0, h.margin_pos, show l = min y 0 - 1 from rfl]) s
  have hr : h.mix s r = r := h.mix_eq_self (fun hm => by
    linarith [hm.2, le_max_right y 1, h.margin_pos, show r = max y 1 + 1 from rfl]) s
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := l) (b := r) (f := h.mix s)
    (by linarith [min_le_left y 0, le_max_left y 1, show l = min y 0 - 1 from rfl,
      show r = max y 1 + 1 from rfl])
    (continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_mix s t).continuousAt).continuousOn
    (show y ∈ Icc (h.mix s l) (h.mix s r) by
      rw [hl, hr]
      constructor <;> linarith [min_le_left y 0, le_max_left y 1, show l = min y 0 - 1 from rfl,
        show r = max y 1 + 1 from rfl])
  exact ⟨t, ht⟩

/-- The family as bijections of the line. -/
def interp (s : ℝ) : ℝ ≃ ℝ :=
  Equiv.ofBijective (h.mix s) ⟨(h.strictMono_mix s).injective, h.surjective_mix s⟩

theorem interp_apply (s t : ℝ) : h.interp s t = h.mix s t := rfl

theorem interp_zero : h.interp 0 = Equiv.refl ℝ := by
  ext t
  simp [interp_apply, mix, Real.smoothTransition.zero]

theorem interp_one (t : ℝ) : h.interp 1 t = h.toFun t := by
  simp [interp_apply, mix, Real.smoothTransition.one]

theorem contDiff_interp : ContDiff ℝ ∞ fun q : ℝ × ℝ => h.interp q.1 q.2 :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((h.smooth.comp contDiff_snd).sub contDiff_snd))

/-- The inverses of the family vary smoothly. -/
theorem contDiff_interp_symm : ContDiff ℝ ∞ fun q : ℝ × ℝ => (h.interp q.1).symm q.2 := by
  let e : ℝ × ℝ ≃ ℝ × ℝ :=
    { toFun := fun q => (q.1, h.interp q.1 q.2)
      invFun := fun q => (q.1, (h.interp q.1).symm q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hes : ContDiff ℝ ∞ e := contDiff_fst.prodMk h.contDiff_interp
  have hinj : ∀ q, Function.Injective (fderiv ℝ e q) := by
    intro q
    have hd := ((hes.differentiable (by simp)) q).hasFDerivAt
    have hfst : ∀ v, (fderiv ℝ e q v).1 = v.1 := fun v => by
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := e q)).comp q hd
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v)
        (h1.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
    have hline : HasDerivAt (fun t : ℝ => e (q.1, t)) (fderiv ℝ e q (0, 1)) q.2 :=
      hd.comp_hasDerivAt_of_eq q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
    have hsnd : fderiv ℝ e q (0, 1) =
        (0, 1 + Real.smoothTransition q.1 * (deriv h.toFun q.2 - 1)) :=
      hline.unique ((hasDerivAt_const q.2 q.1).prodMk (h.hasDerivAt_mix q.1 q.2))
    intro u v huv
    have h0 : u.1 = v.1 := by rw [← hfst u, ← hfst v, huv]
    have hw : u - v = (u.2 - v.2) • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [h0]) (by simp)
    have := congrArg (fderiv ℝ e q) hw
    rw [map_sub, huv, sub_self, map_smul, hsnd] at this
    have h2 := congrArg Prod.snd this
    simp only [Prod.snd_zero, Prod.smul_snd, smul_eq_mul] at h2
    exact Prod.ext h0 (sub_eq_zero.1
      ((mul_eq_zero.1 h2.symm).resolve_right (h.deriv_mix_pos q.1 q.2).ne'))
  let D : ∀ q, (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := fun q =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ e q).toLinearMap (hinj q)).toContinuousLinearEquiv
  have hD : ∀ q, HasFDerivAt e (D q : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := fun q => by
    have hd := ((hes.differentiable (by simp)) q).hasFDerivAt
    exact hd.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hopen : IsOpenMap e := isOpenMap_iff_nhds_le.2 fun q =>
    ((hes.contDiffAt.hasStrictFDerivAt' (hD q) (by simp)).map_nhds_eq_of_equiv).ge
  let H : (ℝ × ℝ) ≃ₜ ℝ × ℝ := e.toHomeomorphOfContinuousOpen hes.continuous hopen
  have hs : ContDiff ℝ ∞ H.symm := H.contDiff_symm (fun q => hD q) hes
  exact hs.snd

end TimeChange

end Canon
