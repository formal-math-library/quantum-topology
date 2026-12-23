/-
Bounded weighted corrections of solutions of semilinear equations lie in every order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SemilinearRegularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semilinear regularity with a weight

Let a solution of a semilinear equation on the cylinder be a path with data in every order plus a
correction which is bounded in one order after a weight with bounded smooth rate.  The difference
of the values of the nonlinear term at the two paths is the mean of its derivative along the
segment applied to the correction, so the weighted correction solves a linear equation whose term
of order zero acts in every order.  Linear regularity puts it in every order, and the equation
then makes it bounded smooth in time.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.segmentDeriv Φ p q t`: the mean derivative.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsBddSmooth.weight_comp_time_sub`: weighted differences
  of values.
* `FarTopology.InstantonClosed.Cylinder.exists_weighted_smooth_lift`: the correction in every
  order.
* `FarTopology.InstantonClosed.Cylinder.exists_norm_iteratedDeriv_le_exp`: its decay.
* `FarTopology.InstantonClosed.Cylinder.exists_residual`: the error of an approximate solution.
-/

open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

universe u

section Segment

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] {Φ : ℝ × X → Y} {p q : ℝ → X}

/-- **The mean derivative along a segment** in the position at each time. -/
def segmentDeriv (Φ : ℝ × X → Y) (p q : ℝ → X) (t : ℝ) : X →L[ℝ] Y :=
  ∫ θ in (0 : ℝ)..1,
    (fderiv ℝ Φ (t, q t + θ • (p t - q t))).comp (ContinuousLinearMap.inr ℝ ℝ X)

omit [CompleteSpace Y] in
/-- The integrand is continuous in the time and the parameter. -/
theorem continuous_segmentIntegrand (hΦ : ContDiff ℝ ∞ Φ) (hp : Continuous p)
    (hq : Continuous q) :
    Continuous fun z : ℝ × ℝ =>
      (fderiv ℝ Φ (z.1, q z.1 + z.2 • (p z.1 - q z.1))).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
  ((hΦ.continuous_fderiv (by simp)).comp (continuous_fst.prodMk ((hq.comp continuous_fst).add
    (continuous_snd.smul ((hp.comp continuous_fst).sub (hq.comp continuous_fst)))))).clm_comp
      continuous_const

/-- It carries the difference of the positions to that of the values. -/
theorem segmentDeriv_apply_sub (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) :
    segmentDeriv Φ p q t (p t - q t) = Φ (t, p t) - Φ (t, q t) := by
  have hc : Continuous fun θ : ℝ =>
      (fderiv ℝ Φ (t, q t + θ • (p t - q t))).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
    (continuous_segmentIntegrand (p := fun _ => p t) (q := fun _ => q t) hΦ continuous_const
      continuous_const).comp (continuous_const.prodMk continuous_id)
  rw [segmentDeriv, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  have h : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => Φ (t, q t + s • (p t - q t)))
      (((fderiv ℝ Φ (t, q t + θ • (p t - q t))).comp (ContinuousLinearMap.inr ℝ ℝ X))
        (p t - q t)) θ := fun θ => by
    have h1 : HasDerivAt (fun s : ℝ => (t, q t + s • (p t - q t))) ((0 : ℝ), p t - q t) θ := by
      refine (hasDerivAt_const θ t).prodMk ?_
      simpa using ((hasDerivAt_id θ).smul_const (p t - q t)).const_add (q t)
    exact ((hΦ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h θ)
    ((hc.clm_apply continuous_const).intervalIntegrable 0 1)]
  simp

/-- It commutes with maps which intertwine the nonlinear maps. -/
theorem map_segmentDeriv {X' Y' : Type u} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] {Φ' : ℝ × X' → Y'}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ContDiff ℝ ∞ Φ') (R : X →L[ℝ] X') (R' : Y →L[ℝ] Y')
    (hR : ∀ t x, R' (Φ (t, x)) = Φ' (t, R x)) {p' q' : ℝ → X'} (hp : ∀ t, R (p t) = p' t)
    (hq : ∀ t, R (q t) = q' t) (t : ℝ) (x : X) :
    R' (segmentDeriv Φ p q t x) = segmentDeriv Φ' p' q' t (R x) := by
  have hc : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
      [NormedSpace ℝ Y] {Φ : ℝ × X → Y}, ContDiff ℝ ∞ Φ → ∀ a b : X, Continuous fun θ : ℝ =>
        (fderiv ℝ Φ (t, b + θ • (a - b))).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
    fun hΦ a b => ((continuous_segmentIntegrand (p := fun _ => a) (q := fun _ => b) hΦ
      continuous_const continuous_const).comp (continuous_const.prodMk continuous_id))
  set P := (ContinuousLinearMap.fst ℝ ℝ X).prod (R ∘L ContinuousLinearMap.snd ℝ ℝ X)
  have hD : ∀ z v, R' (fderiv ℝ Φ z v) = fderiv ℝ Φ' (P z) (P v) := fun z v => by
    have h1 := R'.hasFDerivAt.comp z ((hΦ.differentiable (by simp)) z).hasFDerivAt
    have h2 := ((hΦ'.differentiable (by simp)) (P z)).hasFDerivAt.comp z P.hasFDerivAt
    exact congrArg (fun L => L v)
      (h1.unique (h2.congr_of_eventuallyEq (.of_eq (funext fun w => hR w.1 w.2))))
  rw [segmentDeriv, segmentDeriv,
    ContinuousLinearMap.intervalIntegral_apply ((hc hΦ (p t) (q t)).intervalIntegrable 0 1),
    ContinuousLinearMap.intervalIntegral_apply ((hc hΦ' (p' t) (q' t)).intervalIntegrable 0 1),
    ← R'.intervalIntegral_comp_comm
      (((hc hΦ (p t) (q t)).clm_apply continuous_const).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [hD, P, hp, hq]

omit [CompleteSpace Y] in
/-- Along bounded paths it is a bounded continuous path of operators. -/
theorem isBddSmooth_segmentDeriv (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ r : ℝ, ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖fderiv ℝ Φ z‖ ≤ C)
    (hp : IsBddSmooth 0 p) (hq : IsBddSmooth 0 q) : IsBddSmooth 0 (segmentDeriv Φ p q) := by
  obtain ⟨hpc, rp, hrp⟩ := hp
  obtain ⟨hqc, rq, hrq⟩ := hq
  obtain ⟨C, hC⟩ := hb (rq + (rp + rq))
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_segmentIntegrand hΦ hpc hqc) 0 1, |C|, fun t => ?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |C|) fun θ hθ => ?_).trans_eq
    (by norm_num)
  rw [uIoc_of_le zero_le_one, mem_Ioc] at hθ
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_inr_le_one ℝ ℝ X)).trans ((hC _ ?_).trans (le_abs_self C)))
  refine (norm_add_le _ _).trans (add_le_add (hrq t) ?_)
  rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
    ((norm_sub_le _ _).trans (add_le_add (hrp t) (hrq t)))

/-- **Weighted differences of values**: if the weighted difference of two bounded smooth paths is
bounded smooth to an order, so is that of the values of a map of the time and the position with
derivatives bounded while the position is bounded. -/
theorem IsBddSmooth.weight_comp_time_sub {j : ℕ} {φ d : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d) (hp : ∀ j, IsBddSmooth j p)
    (hq : ∀ j, IsBddSmooth j q) (hw : IsBddSmooth j fun t => exp (φ t) • (p t - q t))
    (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Φ z‖ ≤ C) :
    IsBddSmooth j fun t => exp (φ t) • (Φ (t, p t) - Φ (t, q t)) := by
  induction j generalizing Y with
  | zero =>
    have h := (isBddSmooth_segmentDeriv hΦ (fun r => (hb 1 r).imp fun C hC z hz =>
      (norm_iteratedFDeriv_one (f := Φ) (x := z)).symm.trans_le (hC z hz)) (hp 0) (hq 0)).clmApply
        hw
    simpa only [map_smul, segmentDeriv_apply_sub hΦ] using h
  | succ j ih =>
    obtain ⟨-, p', hp1, hp'⟩ := hp (j + 1)
    obtain ⟨-, q', hq1, hq'⟩ := hq (j + 1)
    obtain ⟨hwb, w', hw1, hw'⟩ := id hw
    have hΦ' : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
    have hb' : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r →
        ‖iteratedFDeriv ℝ l (fderiv ℝ Φ) z‖ ≤ C := fun l r =>
      (hb (l + 1) r).imp fun _ h z hz => norm_iteratedFDeriv_fderiv.trans_le (h z hz)
    obtain ⟨C, hC⟩ : ∃ C, ∀ t, ‖exp (φ t) • (Φ (t, p t) - Φ (t, q t))‖ ≤ C := by
      have h := (isBddSmooth_segmentDeriv hΦ (fun r => (hb 1 r).imp fun C hC z hz =>
        (norm_iteratedFDeriv_one (f := Φ) (x := z)).symm.trans_le (hC z hz)) (hp 0) (hq 0)).clmApply
          (show IsBddSmooth 0 fun t => exp (φ t) • (p t - q t) from ⟨hw.continuous, hwb⟩)
      simpa only [map_smul, segmentDeriv_apply_sub hΦ] using h.exists_bound
    have hD := ih hw.of_succ hΦ' hb'
    have hf : ∀ t, exp (φ t) • (p' t - q' t) = w' t - d t • exp (φ t) • (p t - q t) := fun t => by
      rw [(hw1 t).unique ((hφ t).exp.fun_smul ((hp1 t).sub (hq1 t))), smul_smul,
        mul_comm (d t), add_sub_cancel_right]
    have hval : IsBddSmooth j fun t => exp (φ t) • (Φ (t, p t) - Φ (t, q t)) :=
      ih hw.of_succ hΦ hb
    set inr := ContinuousLinearMap.inr ℝ ℝ X
    have hder : ∀ t, HasDerivAt (fun s => exp (φ s) • (Φ (s, p s) - Φ (s, q s)))
        (d t • exp (φ t) • (Φ (t, p t) - Φ (t, q t)) +
          ((exp (φ t) • (fderiv ℝ Φ (t, p t) - fderiv ℝ Φ (t, q t))) ((1 : ℝ), (0 : X)) +
            (exp (φ t) • (fderiv ℝ Φ (t, p t) - fderiv ℝ Φ (t, q t))) (inr (q' t)) +
            fderiv ℝ Φ (t, p t) (inr (w' t - d t • exp (φ t) • (p t - q t))))) t := fun t => by
      refine ((hφ t).exp.fun_smul
        ((((hΦ.differentiable (by simp)) (t, p t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hp1 t))).sub
          (((hΦ.differentiable (by simp)) (t, q t)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hq1 t))))).congr_deriv ?_
      rw [← hf, show ((1 : ℝ), p' t) = ((1 : ℝ), (0 : X)) + inr (p' t) by simp [inr],
        show ((1 : ℝ), q' t) = ((1 : ℝ), (0 : X)) + inr (q' t) by simp [inr]]
      simp only [map_add, map_sub, map_smul, smul_apply, sub_apply, Pi.sub_apply,
        Function.comp_apply, id_eq]
      module
    exact ⟨⟨C, hC⟩, _, hder, ((hd j).bilinear hval (ContinuousLinearMap.lsmul ℝ ℝ)).add
      (((hD.map (ContinuousLinearMap.apply ℝ Y ((1 : ℝ), (0 : X)))).add
        (hD.clmApply (hq'.map inr))).add
          (((hp j).comp_time hΦ' hb').clmApply
            ((hw'.sub ((hd j).bilinear hw.of_succ (ContinuousLinearMap.lsmul ℝ ℝ))).map inr)))⟩

omit [CompleteSpace Y] in
/-- **Decay of the derivatives**: a path which is bounded smooth after a weight has every
derivative bounded by the inverse of the weight. -/
theorem exists_norm_iteratedDeriv_le_exp {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    (hd : ∀ j, IsBddSmooth j d) {v : ℝ → X}
    (hw : ∀ j, IsBddSmooth j fun t => exp (φ t) • v t) (m : ℕ) :
    ∃ C, ∀ t, ‖iteratedDeriv m v t‖ ≤ C * exp (-φ t) := by
  induction m generalizing v with
  | zero =>
    obtain ⟨C, hC⟩ := (hw 0).exists_bound
    refine ⟨C, fun t => ?_⟩
    rw [iteratedDeriv_zero, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    simpa [norm_smul, abs_of_pos (exp_pos _)] using hC t
  | succ m ih =>
    rw [iteratedDeriv_succ']
    refine ih fun j => ?_
    obtain ⟨-, w', hw1, hw'⟩ := hw (j + 1)
    have hvd : ∀ t, HasDerivAt v
        (exp (-φ t) • (w' t - d t • exp (φ t) • v t)) t := fun t => by
      refine (((hφ t).neg.exp.fun_smul (hw1 t)).congr_deriv ?_).congr_of_eventuallyEq
        (.of_eq (funext fun s => by simp [smul_smul, ← exp_add]))
      simp only [Pi.neg_apply]
      module
    have heq : (fun t => exp (φ t) • deriv v t) = fun t => w' t - d t • exp (φ t) • v t :=
      funext fun t => by rw [(hvd t).deriv, smul_smul, ← exp_add, add_neg_cancel, exp_zero,
        one_smul]
    rw [heq]
    exact hw'.sub ((hd j).bilinear (hw j) (ContinuousLinearMap.lsmul ℝ ℝ))

omit [CompleteSpace Y] in
/-- **An error of compact support** is bounded smooth after every smooth weight. -/
theorem isBddSmooth_exp_smul_of_support {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    (hd : ∀ j, IsBddSmooth j d) {v : ℝ → X} (hv : ∀ j, IsBddSmooth j v) {r : ℝ}
    (hr : ∀ t, r ≤ |t| → v t = 0) (j : ℕ) : IsBddSmooth j fun t => exp (φ t) • v t := by
  have key : ∀ (j : ℕ) {f : ℝ → X}, ContDiff ℝ ∞ f → HasCompactSupport f → IsBddSmooth j f := by
    intro j
    induction j with
    | zero => exact fun hf hs => ⟨hf.continuous, hf.continuous.bounded_above_of_compact_support hs⟩
    | succ j ih =>
      exact fun hf hs => ⟨hf.continuous.bounded_above_of_compact_support hs, _,
        fun t => ((hf.differentiable (by simp)) t).hasDerivAt,
        ih (contDiff_infty_iff_deriv.1 hf).2 hs.deriv⟩
  have hφs : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.2 ⟨fun t => (hφ t).differentiableAt, by
    rw [show deriv φ = d from funext fun t => (hφ t).deriv]
    exact contDiff_of_forall_isBddSmooth hd⟩
  refine key j (hφs.exp.smul (contDiff_of_forall_isBddSmooth hv))
    (HasCompactSupport.intro (K := Icc (-r) r) isCompact_Icc fun t ht => ?_)
  rw [hr t (le_of_lt (lt_of_not_ge fun h => ht (abs_le.1 h))), smul_zero]

end Segment

variable {S : Type*} {H : Type u} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {R : H →L[ℝ] H}
  {k₀ : ℕ} {As T U E : ℕ → ℝ → H →L[ℝ] H} {g P a : ℕ → ℝ → H} {G : ℕ → ℝ × H → H}
  {φ d : ℝ → ℝ} {u₀ : ℝ →ᵇ H}
  (hdense : DenseRange i) (hR : Function.Injective R) (hk₀ : 1 ≤ k₀)
  (hA : ∀ k, k = 0 ∨ k₀ ≤ k → ∀ t x φ, ⟪(R ^ k) (As k t x), i φ⟫ = ⟪(R ^ (k + 1)) x, A t φ⟫)
  (hAs : ∀ k, k = 0 ∨ k₀ ≤ k → ∀ j, IsBddSmooth j (As k))
  (hT : ∀ k, k₀ ≤ k → IsBddSmooth 0 (T k) ∧ IsBddSmooth 0 (U k))
  (hTR : ∀ k, k₀ ≤ k → ∀ t x, R (T (k + 1) t x) = T k t (R x) ∧ R (U (k + 1) t x) = U k t (R x))
  (hTU : ∀ k, k₀ ≤ k → ∀ t x, T k t (As k t x) + U k t (R x) = x)
  (hlift : ∀ k, k₀ ≤ k → ∀ B B' : ℝ →ᵇ (H →L[ℝ] H), (∀ t x, R (B' t x) = B t (R x)) →
    ∀ y f : ℝ →ᵇ H, IsWeakPath i A 0 (fun t => (R ^ k) (R (f t) - B t (y t)))
      (fun t => (R ^ k) (y t)) → ∃ y' : ℝ →ᵇ H, ∀ t, R (y' t) = y t)
  (hg : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (g k))
  (hgR : ∀ k, k₀ ≤ k → ∀ t, R (g (k + 1) t) = g k t)
  (hG : ∀ k, k₀ ≤ k → ContDiff ℝ ∞ (G k))
  (hGb : ∀ k, k₀ ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × H, ‖z.2‖ ≤ r →
    ‖iteratedFDeriv ℝ l (G k) z‖ ≤ C)
  (hGR : ∀ k, k₀ ≤ k → ∀ t x, R (G (k + 1) (t, x)) = G k (t, R x))
  (hE : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (E k))
  (hER : ∀ k, k₀ ≤ k → ∀ t x, R (E (k + 1) t x) = E k t (R x))
  (hP : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (P k))
  (hPR : ∀ k, k₀ ≤ k → ∀ t, R (P (k + 1) t) = P k t)
  (hPd : ∀ k, k₀ ≤ k → ∀ t,
    HasDerivAt (P k) (g k t - G k (t, P k t) - As k t (P (k + 1) t) - a k t) t)
  (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d)
  (ha : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j fun t => exp (φ t) • a k t)

include hdense hR hk₀ hA hAs hT hTR hTU hlift hg hgR hG hGb hGR hE hER hP hPR hPd hφ hd ha in
/-- **Regularity of a weighted correction.**  Let a bounded solution `u` of
`v' + A v + G(t, v) + E (v - P) = g` in the order `k₀ + 1`, with data in every order, be within a
bounded multiple of `exp (-φ)` of `P` there, and let the error of `P` be bounded smooth in every
order after the weight.  Then so is `u - P`. -/
theorem exists_weighted_smooth_lift
    (hv : IsWeakPath i A 0
      (fun t => (R ^ k₀) (g k₀ t - G k₀ (t, R (u₀ t)) - E k₀ t (R (u₀ t) - P k₀ t)))
      fun t => (R ^ (k₀ + 1)) (u₀ t))
    (hw : ∃ C, ∀ t, exp (φ t) * ‖u₀ t - P (k₀ + 1) t‖ ≤ C) (n : ℕ) :
    ∃ u p : ℝ → H, (∀ t, (R ^ n) (u t) = (R ^ (k₀ + 1)) (u₀ t)) ∧
      (∀ t, (R ^ n) (p t) = (R ^ (k₀ + 1)) (P (k₀ + 1) t)) ∧ (∀ j, IsBddSmooth j u) ∧
      ∀ j, IsBddSmooth j fun t => exp (φ t) • (u t - p t) := by
  have hinj : ∀ m, Function.Injective (R ^ m : H →L[ℝ] H) := fun m => by
    simpa [FunLike.coe_pow_eq_iterate] using hR.iterate m
  have hsucc : ∀ m x, (R ^ m) (R x) = (R ^ (m + 1)) x := fun m x => by
    rw [pow_succ, mul_apply_eq_comp]
  have hAR : ∀ k, k₀ ≤ k → ∀ t x, R (As (k + 1) t x) = As k t (R x) := fun k hk t x =>
    hinj k (sub_eq_zero.1 (hdense.eq_zero_of_inner_left ℝ fun ψ => by
      rw [inner_sub_left, hsucc, hA (k + 1) (.inr (hk.trans k.le_succ)), hA k (.inr hk), hsucc,
        sub_self]))
  -- the solution in every order
  have hgP : ∀ k, k₀ ≤ k → ∀ t, R (g (k + 1) t + E (k + 1) t (P (k + 1) t)) =
      g k t + E k t (P k t) := fun k hk t => by rw [map_add, hgR k hk, hER k hk, hPR k hk]
  have hsol := exists_semilinear_smooth_lift hdense hR hk₀ hA hAs hT hTR hTU hlift
    (g := fun k t => g k t + E k t (P k t)) (fun k hk j => (hg k hk j).add
      ((hE k hk j).clmApply (hP k hk j))) hgP hG hGb hGR hE hER (u₀ := u₀) (fun ψ t => by
        refine (hv ψ t).congr_deriv ?_
        simp only [map_sub, map_add, inner_sub_left, inner_add_left]
        ring)
  choose V hV hVs using hsol
  have hVR : ∀ k t, R (V (k + 1) t) = V k t := fun k t => hinj k (by rw [hsucc, hV, hV])
  have hV₀ : ∀ t, V (k₀ + 1) t = u₀ t := fun t => hinj (k₀ + 1) (hV (k₀ + 1) t)
  set rhs := fun k t => g k t - G k (t, V k t) - E k t (V k t - P k t) - As k t (V (k + 1) t)
  have hVd : ∀ k, k₀ ≤ k → ∀ t, HasDerivAt (V k) (rhs k t) t := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have hc : Continuous (rhs k₀) :=
        ((((hg k₀ le_rfl 0).sub ((hVs k₀ 0).comp_time (hG k₀ le_rfl) (hGb k₀ le_rfl))).sub
          ((hE k₀ le_rfl 0).clmApply ((hVs k₀ 0).sub (hP k₀ le_rfl 0)))).sub
          ((hAs k₀ (.inr le_rfl) 0).clmApply (hVs (k₀ + 1) 0))).continuous
      refine hasDerivAt_of_weak hdense (hinj k₀) hc fun ψ t => ?_
      simp only [hV]
      refine (hv ψ t).congr_deriv ?_
      have hu : R (u₀ t) = V k₀ t := by rw [← hV₀, hVR]
      simp only [rhs, hu, map_sub, inner_sub_left, hA k₀ (.inr le_rfl), hV₀, Pi.zero_apply,
        zero_apply, inner_zero_left, sub_zero]
    | succ k hk ih =>
      intro t
      obtain ⟨-, V', hV1, -⟩ := hVs (k + 1) 1
      refine (hV1 t).congr_deriv (hR ?_)
      rw [(R.hasFDerivAt.comp_hasDerivAt t (hV1 t)).unique ((ih t).congr_of_eventuallyEq
        (.of_eq (funext fun s => hVR k s)))]
      simp only [rhs, map_sub, hgR k hk, hGR k hk, hER k hk, hAR k hk, hVR, hPR k hk]
  -- the weighted correction
  set W := fun k t => exp (φ t) • (V k t - P k t)
  have hWR : ∀ k, k₀ ≤ k → ∀ t, R (W (k + 1) t) = W k t := fun k hk t => by
    simp only [W, map_smul, map_sub, hVR, hPR k hk]
  have hWd : ∀ k, k₀ ≤ k → ∀ t, HasDerivAt (W k) (d t • W k t - As k t (W (k + 1) t) -
      exp (φ t) • (G k (t, V k t) - G k (t, P k t)) - E k t (W k t) + exp (φ t) • a k t) t :=
    fun k hk t => by
      refine ((hφ t).exp.fun_smul ((hVd k hk t).sub (hPd k hk t))).congr_deriv ?_
      simp only [rhs, W, map_smul, map_sub, Pi.sub_apply]
      module
  have hW0 : ∀ k, k₀ ≤ k → IsBddSmooth 0 (W k) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨C, hC⟩ := hw
      have h : IsBddSmooth 0 (W (k₀ + 1)) :=
        ⟨((continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt).rexp).smul
          ((hVs _ 0).sub (hP _ k₀.le_succ 0)).continuous, C, fun t => by
            simpa [W, norm_smul, abs_of_pos (exp_pos _), hV₀] using hC t⟩
      rw [show W k₀ = fun t => R (W (k₀ + 1) t) from funext fun t => (hWR k₀ le_rfl t).symm]
      exact h.map R
    | succ k hk ih =>
      have hk1 : k₀ ≤ k + 1 := hk.trans k.le_succ
      set L := fun m => segmentDeriv (G m) (V m) (P m)
      set B := fun m t => L m t + E m t - d t • ContinuousLinearMap.id ℝ H
      have hL : ∀ m, k₀ ≤ m → IsBddSmooth 0 (B m) := fun m hm =>
        ((isBddSmooth_segmentDeriv (hG m hm) (fun r => (hGb m hm 1 r).imp fun C hC z hz =>
          (norm_iteratedFDeriv_one (f := G m) (x := z)).symm.trans_le (hC z hz)) (hVs m 0)
          (hP m hm 0)).add (hE m hm 0)).sub
          ((hd 0).map (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ H)))
      obtain ⟨Cb, hCb⟩ := (hL k hk).exists_bound
      obtain ⟨Cb', hCb'⟩ := (hL (k + 1) hk1).exists_bound
      obtain ⟨Cy, hCy⟩ := ih.exists_bound
      obtain ⟨Cf, hCf⟩ := (ha (k + 1) hk1 0).exists_bound
      have haR : ∀ s, R (a (k + 1) s) = a k s := fun s => by
        have h := (R.hasFDerivAt.comp_hasDerivAt s (hPd (k + 1) hk1 s)).unique
          ((hPd k hk s).congr_of_eventuallyEq (.of_eq (funext fun r => hPR k hk r)))
        simpa only [map_sub, hgR k hk, hGR k hk, hAR k hk, hPR k hk, hPR (k + 1) hk1,
          sub_right_inj] using h
      obtain ⟨y, hy⟩ := hlift k hk (.ofNormedAddCommGroup (B k) (hL k hk).continuous Cb hCb)
        (.ofNormedAddCommGroup (B (k + 1)) (hL (k + 1) hk1).continuous Cb' hCb')
        (fun t x => by
          show R (B (k + 1) t x) = B k t (R x)
          simp only [B, L, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
            map_sub, map_smul, hER k hk, map_segmentDeriv (hG (k + 1) hk1) (hG k hk) R R
              (fun t x => hGR k hk t x) (hVR k) (hPR k hk)])
        (.ofNormedAddCommGroup (W k) ih.continuous Cy hCy)
        (.ofNormedAddCommGroup (fun t => exp (φ t) • a (k + 1) t) (ha (k + 1) hk1 0).continuous
          Cf hCf) fun ψ t => by
            refine (((R ^ k).hasFDerivAt.comp_hasDerivAt t (hWd k hk t)).inner ℝ
              (hasDerivAt_const t (i ψ))).congr_deriv ?_
            have hLW : exp (φ t) • (G k (t, V k t) - G k (t, P k t)) = L k t (W k t) := by
              simp only [L, W, map_smul, segmentDeriv_apply_sub (hG k hk)]
            rw [inner_zero_right, zero_add, hLW]
            show _ = ⟪(R ^ k) (R (exp (φ t) • a (k + 1) t) - B k t (W k t)), i ψ⟫ -
              ⟪(R ^ k) (W k t), A t ψ⟫ - _
            simp only [B, map_smul, haR, map_sub, map_add, add_apply, sub_apply, smul_apply,
              ContinuousLinearMap.id_apply, inner_sub_left, inner_add_left, hA k (.inr hk),
              ← hsucc, hWR k hk, Pi.zero_apply, zero_apply, inner_zero_left]
            ring
      rw [show W (k + 1) = y from funext fun t => hR ((hWR k hk t).trans (hy t).symm)]
      exact ⟨y.continuous, ‖y‖, y.norm_coe_le_norm⟩
  have hW : ∀ j k, k₀ ≤ k → IsBddSmooth j (W k) := fun j => by
    induction j with
    | zero => exact hW0
    | succ j ih =>
      intro k hk
      exact ⟨(hW0 k hk).exists_bound, _, hWd k hk,
        ((((((hd j).bilinear (ih k hk) (ContinuousLinearMap.lsmul ℝ ℝ)).sub
          ((hAs k (.inr hk) j).clmApply (ih (k + 1) (hk.trans k.le_succ)))).sub
            (IsBddSmooth.weight_comp_time_sub hφ hd (hVs k) (hP k hk) (ih k hk) (hG k hk)
              (hGb k hk))).sub ((hE k hk j).clmApply (ih k hk))).add (ha k hk j))⟩
  -- every order
  have htel : ∀ m, ∀ t, (R ^ m) (P (k₀ + 1 + m) t) = P (k₀ + 1) t := fun m t => by
    induction m with
    | zero => rfl
    | succ m ih => rw [← hsucc, ← add_assoc, hPR _ (by lia), ih]
  refine ⟨fun t => (R ^ (k₀ + 1)) (V (k₀ + 1 + n) t),
    fun t => (R ^ (k₀ + 1)) (P (k₀ + 1 + n) t), fun t => ?_, fun t => ?_,
    fun j => (hVs _ j).map _, fun j => ?_⟩
  · rw [← mul_apply_eq_comp, ← pow_add, add_comm n, hV]
  · rw [← mul_apply_eq_comp, ← pow_add, add_comm n, pow_add, mul_apply_eq_comp, htel]
  · simpa only [W, map_smul, map_sub] using (hW j (k₀ + 1 + n) (by lia)).map (R ^ (k₀ + 1))

omit [CompleteSpace H] in
/-- **The error of an approximate solution**: a path with data in every order which solves
`v' + A v + G(t, v) = g` outside a bounded interval has an error which is bounded smooth in every
order after every smooth weight. -/
theorem exists_residual {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {As : ℕ → ℝ → X →L[ℝ] X} {g P : ℕ → ℝ → X} {G : ℕ → ℝ × X → X} {φ d : ℝ → ℝ} {k₀ : ℕ}
    (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d)
    (hAs : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (As k)) (hg : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (g k))
    (hG : ∀ k, k₀ ≤ k → ContDiff ℝ ∞ (G k))
    (hGb : ∀ k, k₀ ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r →
      ‖iteratedFDeriv ℝ l (G k) z‖ ≤ C)
    (hP : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (P k)) {r : ℝ}
    (hsol : ∀ k, k₀ ≤ k → ∀ t, r ≤ |t| →
      HasDerivAt (P k) (g k t - G k (t, P k t) - As k t (P (k + 1) t)) t) :
    ∃ a : ℕ → ℝ → X, (∀ k, k₀ ≤ k → ∀ t,
        HasDerivAt (P k) (g k t - G k (t, P k t) - As k t (P (k + 1) t) - a k t) t) ∧
      ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j fun t => exp (φ t) • a k t := by
  refine ⟨fun k t => g k t - G k (t, P k t) - As k t (P (k + 1) t) - deriv (P k) t,
    fun k hk t => ?_, fun k hk => isBddSmooth_exp_smul_of_support hφ hd (fun j => ?_) (r := r)
      fun t ht => sub_eq_zero.2 (hsol k hk t ht).deriv.symm⟩
  · obtain ⟨-, P', hP', -⟩ := hP k hk 1
    simpa only [sub_sub_cancel, (hP' t).deriv] using hP' t
  · exact (((hg k hk j).sub ((hP k hk j).comp_time (hG k hk) (hGb k hk))).sub
      ((hAs k hk j).clmApply (hP (k + 1) (hk.trans k.le_succ) j))).sub
        (forall_isBddSmooth_deriv (hP k hk) j)

end FarTopology.InstantonClosed.Cylinder

end
