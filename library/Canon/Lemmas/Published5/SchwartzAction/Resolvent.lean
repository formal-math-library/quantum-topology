import Canon.Lemmas.Analysis.QuasiPeriodicLineIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Resolvents of a unitary group with entire orbits

Let `P s` be a unitary group whose orbits of the vectors of a subspace `D` extend to entire
functions `P z x`, and let `exp (2 i c) = exp (2 i c') = -1` with `c`, `c'` positive.  Let `N` and
`B` be combinations of symmetric operators `E` with `E P z = exp (μ z) P z E`, where `μ ≤ 0` for
`N`.  The resolvents at `c` and `c'` map `D` into the domain of the adjoint of the operator
`N + (1 + P (-2 i)) B`.  But this adjoint need not be symmetric there when the operator is: the
defect is an integral over an orbit, the residue at a pole of the resolvent.

## Main definitions

* `Published5.SchwartzAction.IsEntireGroup`: unitary groups with entire orbits.
* `Published5.SchwartzAction.HasWeight`: symmetric operators that commute with the group up to an
  exponential.
* `Published5.SchwartzAction.resolventVector`: the resolvent of a vector.

## Main results

* `Published5.SchwartzAction.IsEntireGroup.exists_inner_eq`: resolvents lie in the domains.
* `Published5.SchwartzAction.IsEntireGroup.inner_ne`: the adjoint is not symmetric when the integral
  over the orbit does not vanish.
* `Published5.SchwartzAction.IsEntireGroup.exists_integral_ne_zero`: such orbits exist.
-/

open Complex ComplexConjugate Filter MeasureTheory Set Topology
open scoped FourierTransform InnerProductSpace

noncomputable section

namespace Published5.SchwartzAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

/-- The operators `P z` are a group, unitary at the real numbers, with entire orbits. -/
structure IsEntireGroup (P : ℂ → Module.End ℂ D) : Prop where
  /-- Operators are multiplied by adding the arguments. -/
  apply_apply : ∀ z w x, P z (P w x) = P (z + w) x
  /-- The operator of zero is the identity. -/
  zero_apply : ∀ x, P 0 x = x
  /-- The orbits are entire functions. -/
  differentiable : ∀ x, Differentiable ℂ fun z => (P z x : H)
  /-- The operator of a real number is adjoint to that of the opposite number. -/
  inner_apply : ∀ (z) (x y : D), ⟪(P z x : H), y⟫_ℂ = ⟪(x : H), P (-conj z) y⟫_ℂ

/-- The operator `E` is symmetric, and `E P z = exp (μ z) P z E`. -/
structure HasWeight (P : ℂ → Module.End ℂ D) (μ : ℝ) (E : Module.End ℂ D) : Prop where
  /-- The operator is symmetric. -/
  inner_apply : ∀ x y : D, ⟪(E x : H), y⟫_ℂ = ⟪(x : H), E y⟫_ℂ
  /-- It commutes with the group up to an exponential. -/
  apply_apply : ∀ z x, E (P z x) = cexp (μ * z) • P z (E x)

/-- The resolvent at `c` of the generator of `P`, applied to a vector. -/
def resolventVector (P : ℂ → Module.End ℂ D) (c : ℝ) (x : D) : H :=
  ∫ s in Ioi (0 : ℝ), cexp (-c * s) • (P s x : H)

/-- The adjoint of `(1 + P (-2 i)) E`, applied to the resolvent at `c` of a vector. -/
def crossingVector (P : ℂ → Module.End ℂ D) (c : ℝ) (E : Module.End ℂ D) (x : D) : H :=
  -I • ∫ t in (-2 : ℝ)..0, cexp (-c * (t * I)) • (E (P (t * I) x) : H)

variable {P : ℂ → Module.End ℂ D} (hP : IsEntireGroup P) {c c' μ : ℝ} {E : Module.End ℂ D}
include hP

namespace IsEntireGroup

/-- The operators of real numbers are isometric. -/
theorem norm_apply (s : ℝ) (x : D) : ‖(P s x : H)‖ = ‖(x : H)‖ := by
  have h : ⟪(P s x : H), P s x⟫_ℂ = ⟪(x : H), x⟫_ℂ := by
    rw [hP.inner_apply, conj_ofReal, hP.apply_apply, neg_add_cancel, hP.zero_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The operators of imaginary numbers commute with the group. -/
theorem hasWeight (t : ℝ) : HasWeight P 0 (P (t * I)) where
  inner_apply x y := by
    rw [hP.inner_apply]
    simp
  apply_apply z x := by
    rw [hP.apply_apply, hP.apply_apply, add_comm]
    simp

/-- Orbits are continuous. -/
theorem continuous {f : ℝ → ℂ} (hf : Continuous f) (x : D) :
    Continuous fun s => (P (f s) x : H) :=
  (hP.differentiable x).continuous.comp hf

/-- A matrix element is bounded on horizontal lines. -/
theorem norm_inner_apply_le (x y : D) (z : ℂ) :
    ‖⟪(x : H), P z y⟫_ℂ‖ ≤ ‖(x : H)‖ * ‖(P (z.im * I) y : H)‖ := by
  conv_lhs => rw [← re_add_im z, ← hP.apply_apply]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hP.norm_apply])

/-- The integral that defines the resolvent converges. -/
theorem integrableOn (hc : 0 < c) (x : D) :
    IntegrableOn (fun s : ℝ => cexp (-c * s) • (P s x : H)) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hc).mul_const ‖(x : H)‖).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun s => le_of_eq ?_)
  · exact (by fun_prop : Continuous fun s : ℝ => cexp (-c * s)).smul
      (hP.continuous continuous_ofReal x)
  · rw [norm_smul, hP.norm_apply, norm_exp]
    simp

/-- The integral over the imaginary segment converges. -/
theorem intervalIntegrable (hE : HasWeight P μ E) (x : D) : IntervalIntegrable
    (fun t : ℝ => cexp (-c * (t * I)) • (E (P (t * I) x) : H)) volume (-2) 0 := by
  simp only [hE.apply_apply, Submodule.coe_smul]
  exact Continuous.intervalIntegrable (.smul (by fun_prop) (.smul (by fun_prop)
    (hP.continuous (by fun_prop) _))) _ _

/-- The resolvent is additive. -/
theorem resolventVector_add (hc : 0 < c) (x y : D) :
    resolventVector P c (x + y) = resolventVector P c x + resolventVector P c y := by
  simp only [resolventVector, map_add, Submodule.coe_add, smul_add]
  exact integral_add (hP.integrableOn hc x) (hP.integrableOn hc y)

/-- By Cauchy's theorem for a half strip, `1 + P (-2 i)` cancels the pole of the resolvent. -/
theorem resolventVector_add_apply (hc : 0 < c) (h : cexp (2 * c * I) = -1) (x : D) :
    resolventVector P c (x + P (-2 * I) x) =
      -I • ∫ t in (-2 : ℝ)..0, cexp (-c * (t * I)) • (P (t * I) x : H) := by
  let f : ℂ → H := fun z => cexp (-c * z) • (P z x : H)
  have hf : Differentiable ℂ f := Differentiable.smul (by fun_prop) (hP.differentiable x)
  have h1 : ∀ s : ℝ, f s - f (s + (-2 : ℝ) * I) =
      cexp (-c * s) • (P s (x + P (-2 * I) x) : H) := fun s => by
    have h2 : cexp (-c * (s + (-2 : ℝ) * I)) = -cexp (-c * s) := by
      rw [← mul_neg_one (cexp (-c * s)), ← h, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [map_add, Submodule.coe_add, smul_add, hP.apply_apply]
    simp only [f, h2, neg_smul, sub_neg_eq_add]
    push_cast
    rfl
  have hi : ∀ g : ℝ → ℂ, Continuous g → ∀ a b : ℝ,
      IntervalIntegrable (fun s => f (g s)) volume a b :=
    fun g hg a b => (hf.continuous.comp hg).intervalIntegrable a b
  have key : ∀ S : ℝ, ∫ s in (0 : ℝ)..S, cexp (-c * s) • (P s (x + P (-2 * I) x) : H) =
      -I • (∫ t in (-2 : ℝ)..0, f (t * I)) + I • ∫ t in (-2 : ℝ)..0, f (S + t * I) := by
    intro S
    have h2 := integral_boundary_rect_eq_zero_of_differentiableOn f (-2 * I) S hf.differentiableOn
    simp only [← h1]
    rw [intervalIntegral.integral_sub (hi _ (by fun_prop) _ _) (hi _ (by fun_prop) _ _)]
    simp only [neg_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, zero_mul, sub_zero,
      neg_zero, ofReal_re, neg_im, mul_im, mul_one, ofReal_im, ofReal_zero, zero_add,
      add_zero] at h2
    rw [neg_smul, ← sub_eq_zero, ← neg_eq_zero, ← h2]
    abel
  have h3 : Tendsto (fun S : ℝ => ∫ t in (-2 : ℝ)..0, f (S + t * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun S => Real.exp (-c * S) *
      ∫ t in (-2 : ℝ)..0, ‖(P (t * I) x : H)‖) (fun S => ?_) ?_
    · refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [f]
      rw [norm_smul, ← hP.apply_apply, hP.norm_apply, norm_exp]
      simp
    · simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hc))).mul_const _
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (hP.integrableOn hc _) tendsto_id) ?_
  simpa only [id, key, smul_zero, add_zero] using (h3.const_smul I).const_add _

section Defect

variable (hE : HasWeight P (c + c') E) (x' x : D)
include hE

/-- A matrix element on a strip decays at both ends. -/
theorem norm_mul_inner_le (z : ℂ) : ‖cexp (c' * z) * ⟪(x' : H), P z (E x)⟫_ℂ‖ ≤
      Real.exp (c' * z.re) * (‖(x' : H)‖ * ‖(P (z.im * I) (E x) : H)‖) ∧
    ‖cexp (c' * z) * ⟪(x' : H), P z (E x)⟫_ℂ‖ ≤
      Real.exp (-c * z.re) * (‖(E x' : H)‖ * ‖(P (z.im * I) x : H)‖) := by
  have h : cexp (c' * z) * ⟪(x' : H), P z (E x)⟫_ℂ = cexp (-c * z) * ⟪(E x' : H), P z x⟫_ℂ := by
    rw [hE.inner_apply, hE.apply_apply, Submodule.coe_smul, inner_smul_right, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  constructor
  · rw [norm_mul, norm_exp, re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hP.norm_inner_apply_le _ _ _) (Real.exp_nonneg _)
  · rw [h, norm_mul, norm_exp, ← ofReal_neg, re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hP.norm_inner_apply_le _ _ _) (Real.exp_nonneg _)

variable (hc : 0 < c) (hc' : 0 < c')
include hc hc'

/-- A matrix element is integrable on the two halves of a horizontal line. -/
theorem integrableOn_mul_inner (t : ℝ) :
    IntegrableOn (fun s : ℝ => cexp (c' * (s + t * I)) * ⟪(x' : H), P (s + t * I) (E x)⟫_ℂ)
      (Iic 0) ∧
    IntegrableOn (fun s : ℝ => cexp (c' * (s + t * I)) * ⟪(x' : H), P (s + t * I) (E x)⟫_ℂ)
      (Ioi 0) := by
  have hm : Continuous fun s : ℝ =>
      cexp (c' * (s + t * I)) * ⟪(x' : H), P (s + t * I) (E x)⟫_ℂ :=
    .mul (by fun_prop) (continuous_const.inner (hP.continuous (by fun_prop) _))
  have hb := fun s : ℝ => hP.norm_mul_inner_le hE x' x (s + t * I)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add] at hb
  exact ⟨((integrableOn_exp_mul_Iic hc' 0).mul_const _).mono' hm.aestronglyMeasurable
      (.of_forall fun s => (hb s).1),
    ((exp_neg_integrableOn_Ioi 0 hc).mul_const _).mono' hm.aestronglyMeasurable
      (.of_forall fun s => (hb s).2)⟩

/-- A matrix element is integrable on horizontal lines. -/
theorem integrable_mul_inner (t : ℝ) : Integrable fun s : ℝ =>
    cexp (c' * (s + t * I)) * ⟪(x' : H), P (s + t * I) (E x)⟫_ℂ := by
  obtain ⟨h1, h2⟩ := hP.integrableOn_mul_inner hE x' x hc hc' t
  have := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- The integral of a matrix element is the same on all horizontal lines. -/
theorem integral_mul_inner {t : ℝ} (ht : t ≤ 0) :
    ∫ s : ℝ, cexp (c' * (s + t * I)) * ⟪(x' : H), P (s + t * I) (E x)⟫_ℂ =
      ∫ s : ℝ, cexp (c' * s) * ⟪(x' : H), P s (E x)⟫_ℂ := by
  let q : ℂ → ℂ := fun z => cexp (c' * z) * ⟪(x' : H), P z (E x)⟫_ℂ
  have hq : Differentiable ℂ q := Differentiable.mul (by fun_prop)
    ((innerSL ℂ (x' : H)).differentiable.comp (hP.differentiable _))
  have hi := hP.integrable_mul_inner hE x' x hc hc'
  have h := integral_sub_eq_sum_residues (F := q) ht ∅ 0 (by simp) (fun z _ _ _ => hq z) (by simp)
    ?_ ((hi t).sub (hi 0))
  · rw [integral_sub (hi t) (hi 0)] at h
    simpa [sub_eq_zero] using h
  · intro ε hε
    have hcont : ∀ y : D, Continuous fun s : ℝ => ‖(P (s * I) y : H)‖ := fun y =>
      (hP.continuous (by fun_prop) y).norm
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := t) (b := 0)).exists_bound_of_continuousOn
      (f := fun s : ℝ => max (‖(x' : H)‖ * ‖(P (s * I) (E x) : H)‖)
        (‖(E x' : H)‖ * ‖(P (s * I) x : H)‖))
      (((hcont _).const_mul _).max ((hcont _).const_mul _)).continuousOn
    have hlim : ∀ δ > 0, ∀ᶠ R in atTop, Real.exp (-δ * R) * K ≤ ε := fun δ hδ => by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hδ))).mul_const K
      rw [zero_mul] at this
      exact this.eventually_le_const hε
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((hlim c hc).and (hlim c' hc'))
    refine ⟨R, fun z h1 h2 h3 => ?_⟩
    obtain ⟨h4, h5⟩ := hP.norm_mul_inner_le hE x' x z
    have h6 := (le_abs_self _).trans (hK z.im ⟨h1, h2⟩)
    rcases le_abs.1 h3 with h3 | h3
    · exact h5.trans ((mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h6)
        (Real.exp_nonneg _)).trans (hR _ h3).1)
    · refine h4.trans ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h6)
        (Real.exp_nonneg _)).trans ?_)
      simpa using (hR _ h3).2

end Defect

/-- By Fourier inversion the integrals over the orbits do not all vanish when there are isometries
that commute with `E` and with the group up to any character. -/
theorem exists_integral_ne_zero (hE : HasWeight P (c + c') E) (hc : 0 < c) (hc' : 0 < c')
    (hV : ∀ θ : ℝ, ∃ V : Module.End ℂ D, (∀ x y : D, ⟪(V x : H), V y⟫_ℂ = ⟪(x : H), y⟫_ℂ) ∧
      (∀ x, E (V x) = V (E x)) ∧ ∀ (s : ℝ) x, P s (V x) = cexp (θ * s * I) • V (P s x))
    {x : D} (hx : E x ≠ 0) : ∃ x' x : D, ∫ s : ℝ, cexp (c' * s) * ⟪(x' : H), P s (E x)⟫_ℂ ≠ 0 := by
  by_contra! h0
  let f : ℝ → ℂ := fun s => cexp (c' * s) * ⟪(E x : H), P s (E x)⟫_ℂ
  have hf : Continuous f :=
    .mul (by fun_prop) (continuous_const.inner (hP.continuous continuous_ofReal _))
  have hfi : Integrable f := by simpa using hP.integrable_mul_inner hE (E x) x hc hc' 0
  have h1 : 𝓕 f = 0 := funext fun θ => by
    obtain ⟨V, h1, h2, h3⟩ := hV (-2 * Real.pi * θ)
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply, ← h0 (V (E x)) (V x)]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [f]
    rw [h2, h3, Submodule.coe_smul, inner_smul_right, h1, smul_eq_mul, mul_left_comm]
    congr 3
    push_cast
    ring
  have h2 := congrFun (hf.fourierInv_fourier_eq hfi (by rw [h1]; exact integrable_zero _ _ _)) 0
  rw [h1] at h2
  exact hx (by simpa [f, hP.zero_apply, Real.fourierInv_eq] using h2.symm)

variable [CompleteSpace H]

/-- The matrix elements of the resolvent. -/
theorem inner_resolventVector (hc : 0 < c) (x : D) (w : H) : ⟪w, resolventVector P c x⟫_ℂ =
    ∫ s in Ioi (0 : ℝ), cexp (-c * s) * ⟪w, P s x⟫_ℂ := by
  rw [resolventVector, ← integral_inner (hP.integrableOn hc x)]
  simp only [inner_smul_right]

/-- The adjoint of an operator of weight at most zero on the resolvents. -/
theorem inner_apply_resolventVector (hc : 0 < c) (hE : HasWeight P μ E) (hμ : μ ≤ 0) (w x : D) :
    ⟪(E w : H), resolventVector P c x⟫_ℂ = ⟪(w : H), resolventVector P (c - μ) (E x)⟫_ℂ := by
  rw [hP.inner_resolventVector hc, hP.inner_resolventVector (by linarith)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [hE.inner_apply, hE.apply_apply, Submodule.coe_smul, inner_smul_right, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- On the resolvents this adjoint is symmetric. -/
theorem inner_resolventVector_comm (hc : 0 < c) (hc' : 0 < c') (hE : HasWeight P μ E) (hμ : μ ≤ 0)
    (x' x : D) : ⟪resolventVector P c' x', resolventVector P (c - μ) (E x)⟫_ℂ =
      ⟪resolventVector P (c' - μ) (E x'), resolventVector P c x⟫_ℂ := by
  rw [hP.inner_resolventVector hc, hP.inner_resolventVector (by linarith)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [← inner_conj_symm _ (P s x : H), ← hP.inner_apply_resolventVector hc' hE hμ,
    inner_conj_symm, hE.apply_apply, Submodule.coe_smul, inner_smul_right, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The adjoint of `(1 + P (-2 i)) E` on the resolvents. -/
theorem inner_crossingVector (hc : 0 < c) (h : cexp (2 * c * I) = -1) (hE : HasWeight P μ E)
    (w x : D) : ⟪(E w + P (-2 * I) (E w) : H), resolventVector P c x⟫_ℂ =
      ⟪(w : H), crossingVector P c E x⟫_ℂ := by
  have h2 : ⟪(P (-2 * I) (E w) : H), resolventVector P c x⟫_ℂ =
      ⟪(E w : H), resolventVector P c (P (-2 * I) x)⟫_ℂ := by
    simpa using hP.inner_apply_resolventVector hc (hP.hasWeight (-2)) le_rfl (E w) x
  rw [inner_add_left, h2, ← inner_add_right, ← hP.resolventVector_add hc,
    hP.resolventVector_add_apply hc h, crossingVector, inner_smul_right, inner_smul_right]
  congr 1
  refine ((innerSL ℂ (E w : H)).intervalIntegral_comp_comm ?_).symm.trans
    (Eq.trans ?_ ((innerSL ℂ (w : H)).intervalIntegral_comp_comm (hP.intervalIntegrable hE x)))
  · exact Continuous.intervalIntegrable (.smul (by fun_prop) (hP.continuous (by fun_prop) _)) _ _
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp [hE.inner_apply]

/-- The adjoint of `(1 + P (-2 i)) E` is not symmetric on the resolvents: the defect is an integral
over an orbit. -/
theorem inner_crossingVector_sub (hE : HasWeight P (c + c') E) (hc : 0 < c) (hc' : 0 < c')
    (x' x : D) : ⟪resolventVector P c' x', crossingVector P c E x⟫_ℂ -
        ⟪crossingVector P c' E x', resolventVector P c x⟫_ℂ =
      -2 * I * ∫ s : ℝ, cexp (c' * s) * ⟪(x' : H), P s (E x)⟫_ℂ := by
  let q : ℂ → ℂ := fun z => cexp (c' * z) * ⟪(x' : H), P z (E x)⟫_ℂ
  have hA : ∀ t : ℝ, ⟪resolventVector P c' x', cexp (-c * (t * I)) • (E (P (t * I) x) : H)⟫_ℂ =
      ∫ s : ℝ in Iic 0, q (s + t * I) := fun t => by
    rw [← neg_zero, ← integral_comp_neg_Ioi, ← inner_conj_symm, hP.inner_resolventVector hc',
      ← integral_conj]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [q]
    rw [map_mul, inner_conj_symm, inner_smul_right, hE.apply_apply, Submodule.coe_smul,
      inner_smul_right, hP.inner_apply, hP.apply_apply, conj_ofReal, ← exp_conj, ← mul_assoc,
      ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ofReal_neg]
    congr 2
    simp
    ring
  have hB : ∀ t : ℝ,
      conj ⟪resolventVector P c x, cexp (-c' * (t * I)) • (E (P (t * I) x') : H)⟫_ℂ =
      ∫ s : ℝ in Ioi 0, q (s + t * I) := fun t => by
    rw [inner_conj_symm, hP.inner_resolventVector hc]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [q]
    rw [inner_smul_left, hE.inner_apply, hE.apply_apply, Submodule.coe_smul, inner_smul_right,
      hP.inner_apply, hP.apply_apply, ← exp_conj, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add, add_comm (s : ℂ)]
    congr 2
    · simp
      ring
    · simp
  have h2 : (-2 : ℝ) ≤ 0 := by norm_num
  have hi := fun c x => (hP.intervalIntegrable (c := c) hE x).1
  have hI : conj (-I) = I := by simp
  rw [← inner_conj_symm (crossingVector P c' E x'), crossingVector, crossingVector,
    inner_smul_right, inner_smul_right, intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_of_le h2, ← integral_inner (hi _ _), ← integral_inner (hi _ _),
    map_mul, ← integral_conj, hI, neg_mul, ← neg_add', ← mul_add,
    ← integral_add ((hi _ _).const_inner _)]
  · simp only [hA, hB]
    rw [setIntegral_congr_fun (g := fun _ => ∫ s : ℝ, q s) measurableSet_Ioc fun t ht => ?_]
    · simp [q]
      ring
    · obtain ⟨h3, h4⟩ := hP.integrableOn_mul_inner hE x' x hc hc' t
      exact (intervalIntegral.integral_Iic_add_Ioi h3 h4).trans
        (hP.integral_mul_inner hE x' x hc hc' ht.2)
  · simp only [inner_conj_symm]
    exact (hi _ _).inner_const _

/-- The resolvents of vectors lie in the domain of the adjoint of each `N + (1 + P (-2 i)) B`. -/
theorem exists_inner_eq (hc : 0 < c) (h : cexp (2 * c * I) = -1) (x : D) {N B : Module.End ℂ D}
    (hN : N ∈ Submodule.span ℂ {E | ∃ μ ≤ 0, HasWeight P μ E})
    (hB : B ∈ Submodule.span ℂ {E | ∃ μ, HasWeight P μ E}) :
    ∃ g : H, ∀ w : D, ⟪g, w⟫_ℂ = ⟪resolventVector P c x, (N + (1 + P (-2 * I)) * B) w⟫_ℂ := by
  have key : ∀ (A : Module.End ℂ D →ₗ[ℂ] Module.End ℂ D) (S : Set (Module.End ℂ D)),
      (∀ E ∈ S, ∃ g : H, ∀ w : D, ⟪g, w⟫_ℂ = ⟪resolventVector P c x, A E w⟫_ℂ) →
      ∀ E ∈ Submodule.span ℂ S, ∃ g : H, ∀ w : D, ⟪g, w⟫_ℂ = ⟪resolventVector P c x, A E w⟫_ℂ := by
    intro A S hS E hE
    induction hE using Submodule.span_induction with
    | mem E hE => exact hS E hE
    | zero => exact ⟨0, by simp⟩
    | add E F _ _ hE hF =>
      obtain ⟨g, hg⟩ := hE
      obtain ⟨g', hg'⟩ := hF
      exact ⟨g + g', fun w => by simp [inner_add_left, inner_add_right, hg, hg']⟩
    | smul r E _ hE =>
      obtain ⟨g, hg⟩ := hE
      exact ⟨conj r • g, fun w => by simp [inner_smul_left, inner_smul_right, hg]⟩
  obtain ⟨g, hg⟩ := key LinearMap.id _ (by
    rintro E ⟨μ, hμ, hE⟩
    exact ⟨_, fun w => by
      rw [← inner_conj_symm, ← hP.inner_apply_resolventVector hc hE hμ, inner_conj_symm]
      rfl⟩) N hN
  obtain ⟨g', hg'⟩ := key (LinearMap.mulLeft ℂ (1 + P (-2 * I))) _ (by
    rintro E ⟨μ, hE⟩
    exact ⟨_, fun w => by
      rw [← inner_conj_symm, ← hP.inner_crossingVector hc h hE, inner_conj_symm]
      rfl⟩) B hB
  exact ⟨g + g', fun w => by
    rw [inner_add_left, hg, hg', ← inner_add_right]
    rfl⟩

/-- The adjoint of `E₀ + (1 + P (-2 i)) E` is not symmetric on the resolvents when the integral over
the orbit does not vanish. -/
theorem inner_ne (hD : Dense (D : Set H)) (hc : 0 < c) (hc' : 0 < c') (h : cexp (2 * c * I) = -1)
    (h' : cexp (2 * c' * I) = -1) {E₀ : Module.End ℂ D} (hE₀ : HasWeight P μ E₀) (hμ : μ ≤ 0)
    (hE : HasWeight P (c + c') E) {x' x : D}
    (hne : ∫ s : ℝ, cexp (c' * s) * ⟪(x' : H), P s (E x)⟫_ℂ ≠ 0) {g' g : H}
    (hg' : ∀ w : D, ⟪g', w⟫_ℂ = ⟪resolventVector P c' x', (E₀ + (1 + P (-2 * I)) * E) w⟫_ℂ)
    (hg : ∀ w : D, ⟪g, w⟫_ℂ = ⟪resolventVector P c x, (E₀ + (1 + P (-2 * I)) * E) w⟫_ℂ) :
    ⟪g', resolventVector P c x⟫_ℂ ≠ ⟪resolventVector P c' x', g⟫_ℂ := by
  intro heq
  have key : ∀ {c : ℝ} (_ : 0 < c) (_ : cexp (2 * c * I) = -1) (x : D) (g : H)
      (_ : ∀ w : D, ⟪g, w⟫_ℂ = ⟪resolventVector P c x, (E₀ + (1 + P (-2 * I)) * E) w⟫_ℂ),
      g = resolventVector P (c - μ) (E₀ x) + crossingVector P c E x := fun hc h x g hg => by
    refine hD.eq_of_inner_left ℂ fun w hw => ?_
    rw [hg ⟨w, hw⟩, inner_add_left, ← inner_conj_symm (resolventVector _ _ _) w,
      ← inner_conj_symm (crossingVector _ _ _ _) w,
      ← hP.inner_apply_resolventVector hc hE₀ hμ ⟨w, hw⟩, ← hP.inner_crossingVector hc h hE ⟨w, hw⟩,
      inner_conj_symm, inner_conj_symm, ← inner_add_right]
    rfl
  rw [key hc h x g hg, key hc' h' x' g' hg', inner_add_left, inner_add_right,
    hP.inner_resolventVector_comm hc hc' hE₀ hμ, add_right_inj] at heq
  have h3 := hP.inner_crossingVector_sub hE hc hc' x' x
  rw [heq, sub_self] at h3
  exact hne (by simpa using h3.symm)

end IsEntireGroup

end Published5.SchwartzAction
