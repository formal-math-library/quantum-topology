/-
A constant two-form that pairs twist fields with lengths is the sum of dl wedge dtau.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The two-form from its twist fields

Let a constant antisymmetric form `P` on `ι → ℝ` pair the bounded fields `X k` to minus the
derivatives of functions `ℓ k`, let the functions `τ j` increase along `X k` at the rate
`δ j k` and the `ℓ j` be constant along them.  If `P` vanishes on the common kernel of the `dτ j`
where all `τ j` vanish, then `P = ∑ dℓ ∧ dτ` everywhere: the difference is killed by the fields,
satisfies a linear differential equation along them, and the fields carry every point to one
where all `τ j` vanish.  The vanishing on the kernel follows from an anti-invariant map that fixes
those points.

## Main statements

* `Teichmuller.Penner.eq_sum_wedge`: the form.
* `Teichmuller.Penner.apply_eq_zero_of_antiInvariant`: the vanishing on the kernel.
-/

namespace Teichmuller.Penner

open Set
open scoped ContDiff NNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The difference between the form and `∑ dℓ ∧ dτ`. -/
noncomputable def formDefect (P : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (ℓ τ : κ → (ι → ℝ) → ℝ)
    (y : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  P - ∑ j, ((fderiv ℝ (ℓ j) y).smulRight (fderiv ℝ (τ j) y) -
    (fderiv ℝ (τ j) y).smulRight (fderiv ℝ (ℓ j) y))

omit [Fintype ι] in
/-- The value of the defect. -/
theorem formDefect_apply (P : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
    (ℓ τ : κ → (ι → ℝ) → ℝ) (y a b : ι → ℝ) :
    formDefect P ℓ τ y a b = P a b - ∑ j, (fderiv ℝ (ℓ j) y a * fderiv ℝ (τ j) y b -
      fderiv ℝ (ℓ j) y b * fderiv ℝ (τ j) y a) := by
  simp only [formDefect, sub_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- A bounded smooth field has integral curves on the unit interval from every point. -/
theorem exists_integralCurve {v : (ι → ℝ) → ι → ℝ} (hv : ContDiff ℝ ∞ v) {R : ℝ}
    (hR : ∀ y, ‖v y‖ ≤ R) (y₀ : ι → ℝ) :
    ∃ γ : ℝ → ι → ℝ, γ 0 = y₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (v (γ t)) (Icc 0 1) t := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR y₀)
  obtain ⟨K, hK⟩ := (hv.contDiffOn (s := Metric.closedBall y₀ R)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hpl : IsPicardLindelof (fun _ : ℝ => v) (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) y₀
      ⟨R, hR0⟩ 0 ⟨R, hR0⟩ K :=
    { lipschitzOnWith := fun _ _ => hK
      continuousOn := fun x _ => continuousOn_const
      norm_le := fun _ _ x _ => hR x
      mul_max_le := by simp }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- The derivative of a derivative along a curve. -/
theorem hasDerivWithinAt_fderiv_apply {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {γ : ℝ → ι → ℝ}
    {γ' : ι → ℝ} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ γ' s t) (a : ι → ℝ) :
    HasDerivWithinAt (fun t => fderiv ℝ f (γ t) a) (fderiv ℝ (fderiv ℝ f) (γ t) γ' a) s t := by
  have h : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ t)) (γ t) :=
    (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _).hasFDerivAt
  exact (h.comp_hasDerivWithinAt t hγ).clm_apply (hasDerivWithinAt_const t s a) |>.congr_deriv
    (by simp)

/-- Differentiating a derivative evaluated on a field. -/
theorem fderiv_fderiv_apply_field {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {v : (ι → ℝ) → ι → ℝ} (hv : ContDiff ℝ ∞ v) {c : ℝ} (h : ∀ y, fderiv ℝ f y (v y) = c)
    (y a : ι → ℝ) :
    fderiv ℝ (fderiv ℝ f) y (v y) a + fderiv ℝ f y (fderiv ℝ v y a) = 0 := by
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _).hasFDerivAt
  have h1 := hd.clm_apply (hv.differentiable (by simp) y).hasFDerivAt
  have h2 := h1.unique ((hasFDerivAt_const c y).congr_of_eventuallyEq (.of_forall fun z => h z))
  have h3 := DFunLike.congr_fun h2 a
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply] at h3
  rw [((hf.contDiffAt.of_le (m := 2)
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp)) (v y) a]
  linarith

section

variable {P : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {ℓ τ : κ → (ι → ℝ) → ℝ}
  {X : κ → (ι → ℝ) → ι → ℝ}

omit [Fintype κ] in
/-- The form pairing a field with any vector is minus the second derivative of its function. -/
theorem apply_fderiv_field (k : κ) (hℓ : ContDiff ℝ ∞ (ℓ k)) (hX : ContDiff ℝ ∞ (X k))
    (hpair : ∀ y v, P (X k y) v = -fderiv ℝ (ℓ k) y v) (y a b : ι → ℝ) :
    P (fderiv ℝ (X k) y a) b = -fderiv ℝ (fderiv ℝ (ℓ k)) y a b := by
  have h1 : HasFDerivAt (fun z => P (X k z) b)
      ((P.flip b).comp (fderiv ℝ (X k) y)) y :=
    (P.flip b).hasFDerivAt.comp y (hX.differentiable (by simp) y).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ (ℓ k)) (fderiv ℝ (fderiv ℝ (ℓ k)) y) y :=
    (((hℓ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _).hasFDerivAt
  have h2 := (hd.clm_apply (hasFDerivAt_const b y)).neg
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun z => hpair z b))
  simpa using DFunLike.congr_fun h3 a

variable (hℓ : ∀ j, ContDiff ℝ ∞ (ℓ j)) (hτ : ∀ j, ContDiff ℝ ∞ (τ j))
  (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hskew : ∀ a b, P a b = -P b a)
  (hpair : ∀ k y v, P (X k y) v = -fderiv ℝ (ℓ k) y v)
  [DecidableEq κ] (hdual : ∀ j k y, fderiv ℝ (τ j) y (X k y) = if j = k then 1 else 0)
  (hconst : ∀ j k y, fderiv ℝ (ℓ j) y (X k y) = 0)

include hℓ hτ hX hskew hpair hdual hconst

/-- Along the fields the defect is moved by the derivative of the field. -/
theorem hasDerivWithinAt_formDefect (k : κ) (c : ℝ) {γ : ℝ → ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (c • X k (γ t)) s t) (a b : ι → ℝ) :
    HasDerivWithinAt (fun t => formDefect P ℓ τ (γ t) a b)
      (-c * (formDefect P ℓ τ (γ t) (fderiv ℝ (X k) (γ t) a) b +
        formDefect P ℓ τ (γ t) a (fderiv ℝ (X k) (γ t) b))) s t := by
  set y := γ t
  set D := fderiv ℝ (X k) y
  have h := HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
    ((hasDerivWithinAt_fderiv_apply (hℓ j) hγ a).mul
      (hasDerivWithinAt_fderiv_apply (hτ j) hγ b)).sub
      ((hasDerivWithinAt_fderiv_apply (hℓ j) hγ b).mul
        (hasDerivWithinAt_fderiv_apply (hτ j) hγ a))
  refine ((hasDerivWithinAt_const t s (P a b)).sub h).congr (fun z _ => ?_) ?_ |>.congr_deriv ?_
  · simp [formDefect_apply]
  · simp [formDefect_apply]
  have el : ∀ j x, fderiv ℝ (fderiv ℝ (ℓ j)) y (X k y) x = -fderiv ℝ (ℓ j) y (D x) := fun j x =>
    eq_neg_of_add_eq_zero_left (fderiv_fderiv_apply_field (hℓ j) (hX k) (hconst j k) y x)
  have et : ∀ j x, fderiv ℝ (fderiv ℝ (τ j)) y (X k y) x = -fderiv ℝ (τ j) y (D x) := fun j x =>
    eq_neg_of_add_eq_zero_left (fderiv_fderiv_apply_field (hτ j) (hX k) (hdual j k) y x)
  have hsym : P (D a) b + P a (D b) = 0 := by
    rw [hskew a (D b), apply_fderiv_field k (hℓ k) (hX k) (hpair k),
      apply_fderiv_field k (hℓ k) (hX k) (hpair k),
      (((hℓ k).contDiffAt.of_le (m := 2)
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp)) a b]
    ring
  simp only [y, D] at el et
  simp only [formDefect_apply, map_smul, smul_apply, smul_eq_mul, y, D, el, et]
  rw [zero_sub, ← Finset.sum_neg_distrib,
    show P (D a) b - ∑ j, (fderiv ℝ (ℓ j) y (D a) * fderiv ℝ (τ j) y b -
        fderiv ℝ (ℓ j) y b * fderiv ℝ (τ j) y (D a)) +
      (P a (D b) - ∑ j, (fderiv ℝ (ℓ j) y a * fderiv ℝ (τ j) y (D b) -
        fderiv ℝ (ℓ j) y (D b) * fderiv ℝ (τ j) y a)) =
      -∑ j, ((fderiv ℝ (ℓ j) y (D a) * fderiv ℝ (τ j) y b -
          fderiv ℝ (ℓ j) y b * fderiv ℝ (τ j) y (D a)) +
        (fderiv ℝ (ℓ j) y a * fderiv ℝ (τ j) y (D b) -
          fderiv ℝ (ℓ j) y (D b) * fderiv ℝ (τ j) y a)) by
      rw [Finset.sum_add_distrib]; linear_combination hsym]
  rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The defect stays zero along a field. -/
theorem formDefect_eq_zero_of_curve (k : κ) (c : ℝ) {γ : ℝ → ι → ℝ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (c • X k (γ t)) (Icc 0 1) t)
    (h0 : formDefect P ℓ τ (γ 0) = 0) : formDefect P ℓ τ (γ 1) = 0 := by
  classical
  have hcont : ContinuousOn γ (Icc 0 1) := fun t ht => (hγ t ht).continuousWithinAt
  obtain ⟨K, hK⟩ : ∃ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (X k) (γ t)‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hX k).continuous_fderiv (by simp)).comp_continuousOn hcont)
    exact ⟨K, hK⟩
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  let Q : ℝ → ι × ι → ℝ := fun t q => formDefect P ℓ τ (γ t) (e q.1) (e q.2)
  let Q' : ℝ → ι × ι → ℝ := fun t q =>
    -c * (formDefect P ℓ τ (γ t) (fderiv ℝ (X k) (γ t) (e q.1)) (e q.2) +
      formDefect P ℓ τ (γ t) (e q.1) (fderiv ℝ (X k) (γ t) (e q.2)))
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q (Q' t) (Icc 0 1) t := fun t ht =>
    hasDerivWithinAt_pi.2 fun q =>
      hasDerivWithinAt_formDefect hℓ hτ hX hskew hpair hdual hconst k c (hγ t ht) _ _
  have hval : ∀ (t : ℝ) (x : ι → ℝ) j, |formDefect P ℓ τ (γ t) x (e j)| ≤
      Fintype.card ι * (‖x‖ * ‖Q t‖) ∧
      |formDefect P ℓ τ (γ t) (e j) x| ≤ Fintype.card ι * (‖x‖ * ‖Q t‖) := by
    intro t x j
    have hx : x = ∑ i, x i • e i := pi_eq_sum_univ' x
    constructor
    · conv_lhs => rw [hx]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (‖x‖ * ‖Q t‖) fun i _ => ?_).trans_eq
        (by simp [nsmul_eq_mul]))
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm (Q t) (i, j)) (abs_nonneg _)
        (norm_nonneg _)
    · conv_lhs => rw [hx]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (‖x‖ * ‖Q t‖) fun i _ => ?_).trans_eq
        (by simp [nsmul_eq_mul]))
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm (Q t) (j, i)) (abs_nonneg _)
        (norm_nonneg _)
  have hQ1 : Q 1 = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := Q')
      (K := |c| * (2 * (Fintype.card ι * K))) (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) ?_ (fun t ht => ?_) 1 (right_mem_Icc.2 zero_le_one)
    · funext q
      simp [Q, h0]
    have hK' := hK t (Ico_subset_Icc_self ht)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hK'
    have he : ∀ i, ‖e i‖ ≤ 1 := fun i => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      simp only [e, Pi.single_apply]
      split <;> simp
    have hDe : ∀ i, ‖fderiv ℝ (X k) (γ t) (e i)‖ ≤ K := fun i =>
      ((fderiv ℝ (X k) (γ t)).le_opNorm _).trans
        ((mul_le_mul hK' (he i) (norm_nonneg _) hK0).trans_eq (mul_one K))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
    simp only [Q', Real.norm_eq_abs, abs_mul, abs_neg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg c)
    have b1 := (hval t (fderiv ℝ (X k) (γ t) (e q.1)) q.2).1
    have b2 := (hval t (fderiv ℝ (X k) (γ t) (e q.2)) q.1).2
    have m1 := mul_le_mul_of_nonneg_right (hDe q.1) (norm_nonneg (Q t))
    have m2 := mul_le_mul_of_nonneg_right (hDe q.2) (norm_nonneg (Q t))
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
  simp only [map_sum, map_smul, sum_apply, smul_apply, zero_apply, smul_eq_mul]
  have := fun i j => congrFun hQ1 (j, i)
  simp only [Q, e, Pi.zero_apply] at this
  simp [this]

variable {R : ℝ} (hbound : ∀ k y, ‖X k y‖ ≤ R)
  (hbase : ∀ y, (∀ j, τ j y = 0) → ∀ a b, (∀ j, fderiv ℝ (τ j) y a = 0) →
    (∀ j, fderiv ℝ (τ j) y b = 0) → P a b = 0)

include hbound hbase

/-- **The form is `∑ dℓ ∧ dτ`.** -/
theorem eq_sum_wedge (y a b : ι → ℝ) :
    P a b = ∑ j, (fderiv ℝ (ℓ j) y a * fderiv ℝ (τ j) y b -
      fderiv ℝ (ℓ j) y b * fderiv ℝ (τ j) y a) := by
  have hkill : ∀ y k b, formDefect P ℓ τ y (X k y) b = 0 := fun y k b => by
    simp [formDefect_apply, hpair, hdual, hconst]
  have hkill' : ∀ y k a, formDefect P ℓ τ y a (X k y) = 0 := fun y k a => by
    simp [formDefect_apply, hskew a, hpair, hdual, hconst]
  have hzero : ∀ s : Finset κ, ∀ y, (∀ j ∉ s, τ j y = 0) → formDefect P ℓ τ y = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy
      refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
      let proj : (ι → ℝ) → ι → ℝ := fun a => a - ∑ k, fderiv ℝ (τ k) y a • X k y
      have hproj : ∀ a j, fderiv ℝ (τ j) y (proj a) = 0 := fun a j => by
        simp [proj, hdual]
      have e : formDefect P ℓ τ y a b = formDefect P ℓ τ y (proj a) (proj b) := by
        simp [proj, hkill, hkill']
      rw [e, formDefect_apply, hbase y (fun j => hy j (Finset.notMem_empty j)) _ _ (hproj a)
        (hproj b)]
      simp [hproj]
    | @insert k s hk ih =>
      intro y hy
      set c := -τ k y
      have hcR : ∀ z, ‖c • X k z‖ ≤ |c| * R := by
        intro z
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbound k z) (abs_nonneg c)
      obtain ⟨γ, hγ0, hγ⟩ := exists_integralCurve (v := fun z => c • X k z) ((hX k).const_smul c)
        hcR y
      have hτγ : ∀ j, τ j (γ 1) = τ j y + c * (if j = k then 1 else 0) := fun j => by
        have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
            (fun t => τ j (γ t) - t * (c * if j = k then 1 else 0)) 0 (Icc 0 1) t := fun t ht => by
          have h1 := ((hτ j).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivWithinAt t
            (hγ t ht)
          exact (h1.sub ((hasDerivWithinAt_id t (Icc 0 1)).mul_const _)).congr_deriv
            (by rw [map_smul, hdual, smul_eq_mul]; ring)
        have h := constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableWithinAt)
          (fun t ht => (hd t (Ico_subset_Icc_self ht)).derivWithin
            (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht))) 1
          (right_mem_Icc.2 zero_le_one)
        simp only [zero_mul, one_mul, hγ0, sub_zero] at h
        linarith
      have h1 : formDefect P ℓ τ (γ 1) = 0 := ih _ fun j hj => by
        rw [hτγ]
        by_cases hjk : j = k
        · simp [c, hjk]
        · rw [hy j (by simp [hjk, hj]), if_neg hjk]; ring
      have hrev : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => γ (1 - t))
          ((-c) • X k (γ (1 - t))) (Icc 0 1) t := fun t ht => by
        have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have h := (hγ (1 - t) (hm ht)).scomp t ((hasDerivWithinAt_id t _).const_sub 1) hm
        exact h.congr_deriv (by simp)
      have := formDefect_eq_zero_of_curve hℓ hτ hX hskew hpair hdual hconst k (-c) hrev
        (by simpa using h1)
      simpa [hγ0] using this
  have h := DFunLike.congr_fun (DFunLike.congr_fun
    (hzero Finset.univ y fun j hj => absurd (Finset.mem_univ j) hj) a) b
  rw [formDefect_apply] at h
  simpa [sub_eq_zero] using h

end

/-- A form changed in sign by a map that fixes the common zeros of the functions vanishes on the
common kernel of their differentials there, if these are independent. -/
theorem apply_eq_zero_of_antiInvariant {P : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ}
    {τ : κ → (ι → ℝ) → ℝ} {σ : (ι → ℝ) → ι → ℝ} {y : ι → ℝ}
    (hτ : ∀ j, ContDiffAt ℝ ∞ (τ j) y) (hσ : ContDiffAt ℝ ∞ σ y) (hy : ∀ j, τ j y = 0)
    (hindep : LinearIndependent ℝ fun j => fderiv ℝ (τ j) y)
    (hfix : ∀ᶠ z in nhdsWithin y {z | ∀ j, τ j z = 0}, σ z = z)
    (hanti : ∀ a b, P (fderiv ℝ σ y a) (fderiv ℝ σ y b) = -P a b) {a b : ι → ℝ}
    (ha : ∀ j, fderiv ℝ (τ j) y a = 0) (hb : ∀ j, fderiv ℝ (τ j) y b = 0) : P a b = 0 := by
  have key : ∀ v, (∀ j, fderiv ℝ (τ j) y v = 0) → fderiv ℝ σ y v = v := by
    intro v hv
    funext i
    have hext : IsLocalExtrOn (fun z => σ z i - z i) {z | ∀ j, τ j z = τ j y} y := by
      refine Or.inl ?_
      show ∀ᶠ z in nhdsWithin y {z | ∀ j, τ j z = τ j y}, σ y i - y i ≤ σ z i - z i
      simp only [hy]
      have hy' : σ y = y := hfix.self_of_nhdsWithin (fun j => hy j)
      filter_upwards [hfix] with z hz
      simp [hz, hy']
    have hp : HasStrictFDerivAt (fun z => σ z i - z i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ σ y) - ContinuousLinearMap.proj i) y :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasStrictFDerivAt.comp y
        (hσ.hasStrictFDerivAt (by simp))).sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasStrictFDerivAt
    obtain ⟨Λ, Λ₀, hne, hsum⟩ := hext.exists_multipliers_of_hasStrictFDerivAt
      (fun j => (hτ j).hasStrictFDerivAt (by simp)) hp
    have hΛ₀ : Λ₀ ≠ 0 := fun h0 => by
      rw [h0, zero_smul, add_zero] at hsum
      exact hne (Prod.ext (funext (Fintype.linearIndependent_iff.1 hindep Λ hsum)) h0)
    have := DFunLike.congr_fun hsum v
    simp [hv, hΛ₀, sub_eq_zero] at this
    exact this
  have h := hanti a b
  rw [key a ha, key b hb] at h
  linarith

end Teichmuller.Penner
