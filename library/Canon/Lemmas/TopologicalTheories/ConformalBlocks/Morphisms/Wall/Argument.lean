/-
The frame argument of a family of matrices of periods as an integral.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The frame argument as an integral

For `λ ≠ 1` of norm one the angle `arg (-λ)` is `-2 Im ∫₀¹ (a - λ)⁻¹ da`.  So when the eigenvalues
of `T = R⁻¹ R̄` have norm one and `q` is the characteristic polynomial of `T` without its root `1`,
the frame argument of `R` is `Im ∫₀¹ q'(a) / q(a) da`.  It is therefore continuous along families
on which the multiplicity of the eigenvalue `1` is constant, and `exp (4 i θ) = (det T)⁻²`.
-/

noncomputable section

open Polynomial Complex
open scoped Matrix

namespace FarTopology.ConformalBlocks

/-- The imaginary part of the frame exponent: minus half the sum of the arguments, in
`(-π, π]`, of `-λ` over the eigenvalues `λ ≠ 1`, with multiplicity, of `R⁻¹ R̄`. -/
def frameArgument {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  -(1 / 2 : ℝ) * ((R⁻¹ * R.map (starRingEnd ℂ)).charpoly.roots.map
    fun lam => if lam = 1 then 0 else Complex.arg (-lam)).sum

/-- The normalised logarithm attached to a matrix `R` of periods: its real part is `log |det R|` and
its imaginary part the frame argument. -/
def frameExponent {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (Real.log ‖R.det‖ : ℂ) + (frameArgument R : ℂ) * Complex.I

namespace FrameCocycle

/-- The angle `arg (-z)` of a number `z ≠ 1` of norm one, as an integral over the real segment. -/
theorem arg_neg_eq_integral {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Complex.arg (-z) = -2 * (∫ a in (0 : ℝ)..1, ((a : ℂ) - z)⁻¹).im := by
  have hslit : ∀ a : ℝ, a ∈ Set.uIcc (0 : ℝ) 1 → (a : ℂ) - z ∈ Complex.slitPlane := by
    intro a ha
    rw [Set.uIcc_of_le zero_le_one] at ha
    by_cases him : z.im = 0
    · refine Or.inl ?_
      have hre : |z.re| = 1 := by
        rw [← hz]
        exact Complex.abs_re_eq_norm.2 him
      rcases abs_choice z.re with h | h
      · exact absurd (Complex.ext (h.symm.trans hre) him) h1
      · simp only [sub_re, ofReal_re]
        linarith [ha.1]
    · exact Or.inr (by simpa using him)
  have hcont : ContinuousOn (fun a : ℝ => ((a : ℂ) - z)⁻¹) (Set.uIcc 0 1) :=
    ((continuous_ofReal.sub continuous_const).continuousOn).inv₀
      fun a ha => Complex.slitPlane_ne_zero (hslit a ha)
  have hint : ∫ a in (0 : ℝ)..1, ((a : ℂ) - z)⁻¹ = Complex.log (1 - z) - Complex.log (-z) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a : ℝ => Complex.log ((a : ℂ) - z)) (fun a ha => ?_) hcont.intervalIntegrable
    · simpa using h
    · have hd : HasDerivAt (fun w : ℂ => Complex.log (w - z)) (((a : ℂ) - z)⁻¹) (a : ℂ) := by
        simpa using ((hasDerivAt_id (a : ℂ)).sub_const z).clog (hslit a ha)
      exact hd.comp_ofReal
  rw [hint, Complex.sub_im, Complex.log_im, Complex.log_im]
  set φ := Complex.arg (-z)
  have hexp : Complex.exp (φ * I) = -z := by
    have h := Complex.norm_mul_exp_arg_mul_I (-z)
    rwa [norm_neg, hz, Complex.ofReal_one, one_mul] at h
  have hne : φ ≠ Real.pi := by
    intro h
    rw [h, Complex.exp_pi_mul_I] at hexp
    exact h1 (neg_injective hexp.symm)
  have hlt : φ < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) hne
  have hgt : -Real.pi < φ := Complex.neg_pi_lt_arg _
  have hcos : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : 1 - z = ((2 * Real.cos (φ / 2) : ℝ) : ℂ) *
      (Complex.cos ((φ / 2 : ℝ) : ℂ) + Complex.sin ((φ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_mul_I, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat,
      Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
    rw [Complex.exp_zero, hexp]
    ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (mul_pos two_pos hcos) ⟨by linarith, by linarith⟩]
  ring

variable {n : ℕ}

/-- The matrix `R⁻¹ R̄` whose eigenvalues give the frame argument of `R`. -/
def conjRatio (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  R⁻¹ * R.map (starRingEnd ℂ)

/-- The characteristic polynomial of `R⁻¹ R̄` with the power `k` of `X - 1` taken out. -/
def reducedCharpoly (R : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℂ[X] :=
  (conjRatio R).charpoly /ₘ (X - C 1) ^ k

/-- Where the power of `X - 1` is the multiplicity of the eigenvalue `1`, the roots of the reduced
characteristic polynomial are the other eigenvalues. -/
theorem roots_reducedCharpoly (R : Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (hk : (conjRatio R).charpoly.rootMultiplicity 1 = k) :
    (reducedCharpoly R k).roots = (conjRatio R).charpoly.roots.filter (· ≠ 1) := by
  classical
  have hp : (conjRatio R).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hfac : (X - C (1 : ℂ)) ^ k * reducedCharpoly R k = (conjRatio R).charpoly := by
    subst hk
    exact pow_mul_divByMonic_rootMultiplicity_eq _ 1
  have hq : (reducedCharpoly R k).eval 1 ≠ 0 := by
    subst hk
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hp
  have h0 : (X - C (1 : ℂ)) ^ k * reducedCharpoly R k ≠ 0 := by rwa [hfac]
  have hone : ∀ x ∈ ((X - C (1 : ℂ)) ^ k).roots, ¬ x ≠ 1 := by
    intro x hx
    rw [roots_pow, roots_X_sub_C] at hx
    simpa using Multiset.mem_of_mem_nsmul hx
  have hother : ∀ x ∈ (reducedCharpoly R k).roots, x ≠ 1 :=
    fun x hx h => hq (h ▸ isRoot_of_mem_roots hx)
  calc (reducedCharpoly R k).roots
      = ((X - C (1 : ℂ)) ^ k * reducedCharpoly R k).roots.filter (· ≠ 1) := by
        rw [roots_mul h0, Multiset.filter_add, Multiset.filter_eq_nil.2 hone, zero_add,
          Multiset.filter_eq_self.2 hother]
    _ = _ := by rw [hfac]

variable {R : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}

/-- A sum over the eigenvalues other than `1`, read as the sum in the frame argument. -/
theorem sum_filter_ne_one (m : Multiset ℂ) (f : ℂ → ℝ) :
    (m.map fun x => if x = 1 then 0 else f x).sum = ((m.filter (· ≠ 1)).map f).sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases h : a = 1 <;> simp [h, ih]

/-- When the eigenvalues of `R⁻¹ R̄` have norm one, the reduced characteristic polynomial has no
root on the segment `[0, 1]`. -/
theorem eval_reducedCharpoly_ne_zero (hroot : ∀ z ∈ (conjRatio R).charpoly.roots, ‖z‖ = 1)
    (hk : (conjRatio R).charpoly.rootMultiplicity 1 = k) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (reducedCharpoly R k).eval (a : ℂ) ≠ 0 := by
  classical
  intro h
  have hne : reducedCharpoly R k ≠ 0 := by
    intro h0
    have := pow_mul_divByMonic_rootMultiplicity_eq (conjRatio R).charpoly 1
    rw [hk] at this
    change (X - C 1) ^ k * reducedCharpoly R k = _ at this
    rw [h0, mul_zero] at this
    exact (Matrix.charpoly_monic _).ne_zero this.symm
  have hm : (a : ℂ) ∈ (reducedCharpoly R k).roots := (mem_roots hne).2 h
  rw [roots_reducedCharpoly R hk, Multiset.mem_filter] at hm
  have h1 := hroot _ hm.1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1] at h1
  exact hm.2 (by simp [h1])

/-- **The frame argument as an integral.** -/
theorem frameArgument_eq_integral (hroot : ∀ z ∈ (conjRatio R).charpoly.roots, ‖z‖ = 1)
    (hk : (conjRatio R).charpoly.rootMultiplicity 1 = k) :
    frameArgument R = (∫ a in (0 : ℝ)..1,
      (reducedCharpoly R k).derivative.eval (a : ℂ) / (reducedCharpoly R k).eval (a : ℂ)).im := by
  classical
  have hlhs : frameArgument R =
      ((reducedCharpoly R k).roots.map fun z => (∫ a in (0 : ℝ)..1, ((a : ℂ) - z)⁻¹).im).sum := by
    change -(1 / 2 : ℝ) * ((conjRatio R).charpoly.roots.map _).sum = _
    rw [sum_filter_ne_one _ (fun z => Complex.arg (-z)), roots_reducedCharpoly R hk,
      ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
    rw [Multiset.mem_filter] at hz
    rw [arg_neg_eq_integral (hroot z hz.1) hz.2]
    ring
  have hint : ∀ z ∈ (reducedCharpoly R k).roots, IntervalIntegrable
      (fun a : ℝ => ((a : ℂ) - z)⁻¹) MeasureTheory.volume 0 1 := by
    intro z hz
    rw [roots_reducedCharpoly R hk, Multiset.mem_filter] at hz
    refine ContinuousOn.intervalIntegrable (((continuous_ofReal.sub
      continuous_const).continuousOn).inv₀ fun a ha h => hz.2 ?_)
    rw [Set.uIcc_of_le zero_le_one] at ha
    have e : z = (a : ℂ) := (sub_eq_zero.1 h).symm
    have h1 := hroot z hz.1
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1] at h1
    simp [e, h1]
  have hsum : ∀ m : Multiset ℂ, (∀ z ∈ m, IntervalIntegrable
      (fun a : ℝ => ((a : ℂ) - z)⁻¹) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun a : ℝ => (m.map fun z => ((a : ℂ) - z)⁻¹).sum)
        MeasureTheory.volume 0 1 ∧
      (∫ a in (0 : ℝ)..1, (m.map fun z => ((a : ℂ) - z)⁻¹).sum).im =
        (m.map fun z => (∫ a in (0 : ℝ)..1, ((a : ℂ) - z)⁻¹).im).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => exact fun _ => ⟨by simp, by simp⟩
    | cons b s ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
      have hb := h b (Multiset.mem_cons_self b s)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ⟨hb.add h1, by rw [intervalIntegral.integral_add hb h1, Complex.add_im, h2]⟩
  rw [hlhs, ← (hsum _ hint).2]
  refine congrArg Complex.im (intervalIntegral.integral_congr fun a ha => ?_)
  rw [Set.uIcc_of_le zero_le_one] at ha
  simp only [← one_div]
  exact ((IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero
    (eval_reducedCharpoly_ne_zero hroot hk ha)).symm

/-- The coefficients of the characteristic polynomial are continuous in the entries. -/
theorem continuous_coeff_charpoly {X : Type*} [TopologicalSpace X]
    {T : X → Matrix (Fin n) (Fin n) ℂ} (hT : Continuous T) (i : ℕ) :
    Continuous fun x => (T x).charpoly.coeff i := by
  have e : ∀ x, (T x).charpoly.coeff i =
      MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun p : Fin n × Fin n => T x p.1 p.2)
        ((Matrix.charpoly.univ ℂ (Fin n)).coeff i) := fun x => by
    rw [Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  simp only [e]
  exact (_root_.MvPolynomial.continuous_eval _).comp
    (continuous_pi fun p => (continuous_apply p.2).comp ((continuous_apply p.1).comp hT))

/-- Division by a monic polynomial, as a linear map. -/
def quotientByMonic (g : ℂ[X]) (hg : g.Monic) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := p /ₘ g
  map_add' p p' := (div_modByMonic_unique (p /ₘ g + p' /ₘ g) (p %ₘ g + p' %ₘ g) hg
    ⟨by rw [mul_add, add_add_add_comm, modByMonic_add_div, modByMonic_add_div],
      (degree_add_le _ _).trans_lt
        (max_lt (degree_modByMonic_lt _ hg) (degree_modByMonic_lt _ hg))⟩).1
  map_smul' c p := (div_modByMonic_unique (c • (p /ₘ g)) (c • (p %ₘ g)) hg
    ⟨by rw [mul_smul_comm, ← smul_add, modByMonic_add_div],
      (degree_smul_le _ _).trans_lt (degree_modByMonic_lt _ hg)⟩).1

/-- A polynomial made from a characteristic polynomial by a linear operation has values
continuous in the matrix and in the argument. -/
theorem continuous_eval_linear_charpoly {X : Type*} [TopologicalSpace X]
    {T : X → Matrix (Fin n) (Fin n) ℂ} (hT : Continuous T) (L : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    Continuous fun x : X × ℂ => (L (T x.1).charpoly).eval x.2 := by
  have e : ∀ x : X × ℂ, (L (T x.1).charpoly).eval x.2 =
      ∑ i ∈ Finset.range (n + 1),
        (T x.1).charpoly.coeff i * (L (monomial i 1)).eval x.2 := by
    intro x
    have hdeg : (T x.1).charpoly.natDegree < n + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact n.lt_succ_self
    conv_lhs => rw [(T x.1).charpoly.as_sum_range' (n + 1) hdeg]
    rw [map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show monomial i ((T x.1).charpoly.coeff i) =
      (T x.1).charpoly.coeff i • monomial i (1 : ℂ) by simp [smul_monomial], map_smul, eval_smul,
      smul_eq_mul]
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_coeff_charpoly hT i).comp continuous_fst).mul
      ((Polynomial.continuous _).comp continuous_snd)

/-- **Continuity of the frame argument** along a family with eigenvalues of norm one on which the
multiplicity of the eigenvalue `1` is constant. -/
theorem continuous_frameArgument {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {R : X → Matrix (Fin n) (Fin n) ℂ} (hR : Continuous fun x => conjRatio (R x)) {k : ℕ}
    (hroot : ∀ x, ∀ z ∈ (conjRatio (R x)).charpoly.roots, ‖z‖ = 1)
    (hk : ∀ x, (conjRatio (R x)).charpoly.rootMultiplicity 1 = k) :
    Continuous fun x => frameArgument (R x) := by
  have e : ∀ x, frameArgument (R x) = (∫ a in (0 : ℝ)..1,
      (reducedCharpoly (R x) k).derivative.eval ((Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ) : ℂ) /
        (reducedCharpoly (R x) k).eval ((Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ) : ℂ)).im := by
    intro x
    rw [frameArgument_eq_integral (hroot x) (hk x)]
    refine congrArg Complex.im (intervalIntegral.integral_congr fun a ha => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ha
    simp only [Set.projIcc_of_mem zero_le_one ha]
  simp only [e]
  refine Complex.continuous_im.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)
  have ha : Continuous fun p : X × ℝ =>
      ((p.1, ((Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ) : ℂ)) : X × ℂ) :=
    continuous_fst.prodMk (continuous_ofReal.comp
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
  let L := quotientByMonic ((Polynomial.X - C (1 : ℂ)) ^ k) ((monic_X_sub_C 1).pow k)
  exact Continuous.div₀ ((continuous_eval_linear_charpoly hR (derivative.comp L)).comp ha)
    ((continuous_eval_linear_charpoly hR L).comp ha)
    fun p => eval_reducedCharpoly_ne_zero (hroot p.1) (hk p.1) (Set.projIcc _ _ _ p.2).2

/-- The fourth power of the exponential of the frame argument is the square of
`det R / conj (det R)`. -/
theorem exp_four_frameArgument (hroot : ∀ z ∈ (conjRatio R).charpoly.roots, ‖z‖ = 1) :
    Complex.exp (4 * (frameArgument R : ℂ) * I) =
      (R.det / starRingEnd ℂ R.det) ^ 2 := by
  classical
  have hdet : (conjRatio R).det = R.det⁻¹ * starRingEnd ℂ R.det := by
    rw [conjRatio, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      RingHom.map_det, RingHom.mapMatrix_apply]
  have hexp : ∀ z : ℂ, ‖z‖ = 1 →
      Complex.exp (4 * ((-(1 / 2 : ℝ) * (if z = 1 then 0 else Complex.arg (-z))) : ℝ) * I) =
        (z⁻¹) ^ 2 := by
    intro z hz
    by_cases h : z = 1
    · simp [h]
    · rw [if_neg h]
      have h' : Complex.exp ((Complex.arg (-z) : ℂ) * I) = -z := by
        have := Complex.norm_mul_exp_arg_mul_I (-z)
        rwa [norm_neg, hz, Complex.ofReal_one, one_mul] at this
      push_cast
      rw [show (4 : ℂ) * (-(1 / 2) * (Complex.arg (-z) : ℂ)) * I =
          ((2 : ℕ) : ℂ) * (-((Complex.arg (-z) : ℂ) * I)) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_neg, h', inv_neg, neg_sq]
  have hprod : ∀ m : Multiset ℂ, (∀ z ∈ m, ‖z‖ = 1) →
      Complex.exp (4 * ((-(1 / 2 : ℝ) *
        (m.map fun z => if z = 1 then 0 else Complex.arg (-z)).sum : ℝ) : ℂ) * I) =
        (m.prod⁻¹) ^ 2 := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.ofReal_add, mul_add, add_mul,
        Complex.exp_add, hexp b (h b (Multiset.mem_cons_self b s)),
        ih fun z hz => h z (Multiset.mem_cons_of_mem hz), Multiset.prod_cons, mul_inv, mul_pow]
  change Complex.exp (4 * ((-(1 / 2 : ℝ) * ((conjRatio R).charpoly.roots.map _).sum : ℝ) : ℂ) *
    I) = _
  rw [hprod _ hroot, ← Matrix.det_eq_prod_roots_charpoly, hdet, mul_inv, inv_inv, div_eq_mul_inv]

end FrameCocycle

end FarTopology.ConformalBlocks
