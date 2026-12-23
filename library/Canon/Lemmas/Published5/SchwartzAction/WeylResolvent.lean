import Canon.Lemmas.Published5.SchwartzAction.Resolvent
import Canon.Lemmas.Published5.SchwartzAction.TestVectors

/-!
# Adjoints of exponentials of the generators that are not symmetric

For a Weyl family with the form `M` and a vector `b` let `N` be a combination of exponentials
`exp (m x)` of the generators with `0 ≤ M(m, b)`, and `B` a combination of any exponentials.  There
are two vectors in the domains of the adjoints of all operators `N + (1 + exp (2 b x)) B` on which
the adjoint of one such symmetric operator is not symmetric.

## Main results

* `FurtherTheory.WeylOrbit.isEntireGroup`: the operators of the multiples of a vector.
* `FurtherTheory.WeylOrbit.exists_inner_ne`: the two vectors.
-/

open Complex ComplexConjugate Published5.SchwartzAction
open scoped InnerProductSpace Real

noncomputable section

namespace FurtherTheory.WeylOrbit

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {M : ι → ι → ℝ} {W : (ι → ℝ) → H →L[ℂ] H}

/-- The complex form of multiples of real vectors. -/
theorem complexForm_mul_mul (z w : ℂ) (u v : ι → ℝ) :
    complexForm M (fun i => z * u i) (fun i => w * v i) =
      z * w * (∑ e, ∑ f, u e * v f * M e f : ℝ) := by
  simp only [complexForm]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

variable (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
  (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0)
include hM

/-- The operators of complex multiples of real vectors commute up to the value of the form. -/
theorem complexOperator_comm (z w : ℂ) (u v : ι → ℝ) (x : entireVectors W) :
    complexOperator hW (fun i => z * u i) (complexOperator hW (fun i => w * v i) x) =
      cexp (-2 * (z * w * (∑ e, ∑ f, u e * v f * M e f : ℝ)) * I) •
        complexOperator hW (fun i => w * v i) (complexOperator hW (fun i => z * u i) x) := by
  have h : ∑ e, ∑ f, v e * u f * M e f = -∑ e, ∑ f, u e * v f * M e f := by
    have h := hM (u + v)
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, hM] at h
    linarith
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, complexOperator_mul, complexOperator_mul,
    complexForm_mul_mul, complexForm_mul_mul, h, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_smul, ← Complex.exp_add, add_comm (fun i => w * (v i : ℂ))]
  congr 2
  push_cast
  ring

/-- The operators of the multiples of a vector are a group. -/
theorem complexOperator_apply_apply (b : ι → ℝ) (z w : ℂ) (x : entireVectors W) :
    complexOperator hW (fun i => z * b i) (complexOperator hW (fun i => w * b i) x) =
      complexOperator hW (fun i => (z + w) * b i) x := by
  rw [← Module.End.mul_apply, complexOperator_mul, complexForm_mul_mul, hM]
  simp only [ofReal_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul, add_mul]
  rfl

variable (h0 : W 0 = 1) (hn : ∀ v x, ‖W v x‖ = ‖x‖)
include h0 hn

/-- The operators of the multiples of a vector are a unitary group with entire orbits. -/
theorem isEntireGroup (b : ι → ℝ) :
    IsEntireGroup fun z : ℂ => complexOperator hW fun i => z * b i where
  apply_apply := complexOperator_apply_apply hW hM b
  zero_apply x := by
    simp only [zero_mul]
    exact DFunLike.congr_fun (complexOperator_zero hW h0) x
  differentiable x := ((isEntireOrbit_extendedOrbit W x).contDiff.differentiable (by simp)).comp
    (by fun_prop)
  inner_apply z x y := by
    have h1 : ∀ (s : ℝ) (x : entireVectors W),
        (complexOperator hW (fun i => s * b i) x : H) = W (s • b) x := fun s x => by
      simpa using! (isEntireOrbit_extendedOrbit W x).apply_real (s • b)
    have h2 := inner_complexOperator hW hM h0 hn (-z.im • b)
    have h3 : (fun i => -I * ((-z.im • b) i : ℂ)) = fun i => z.im * I * b i := funext fun i => by
      simp
      ring
    have h4 : -conj z = ((-z.re : ℝ) : ℂ) + z.im * I := by simp [Complex.ext_iff]
    rw [h3] at h2
    rw [h4, ← complexOperator_apply_apply hW hM, h1, neg_smul, ← inner_apply_left hW hM h0 hn,
      neg_neg, ← h1, ← h2, complexOperator_apply_apply hW hM, add_comm, re_add_im]

/-- The exponentials of the generators have the weights given by the form. -/
theorem hasWeight_complexOperator (b m : ι → ℝ) :
    HasWeight (fun z : ℂ => complexOperator hW fun i => z * b i)
      (-2 * ∑ e, ∑ f, m e * b f * M e f) (complexOperator hW fun i => -I * m i) where
  inner_apply := inner_complexOperator hW hM h0 hn m
  apply_apply z x := by
    rw [complexOperator_comm hW hM]
    congr 2
    push_cast
    linear_combination (2 * z * ∑ e, ∑ f, (m e * b f * M e f : ℂ)) * I_mul_I

/-- **The adjoint is not symmetric.**  Two vectors belong to the domain of the adjoint of each
operator `N + (1 + exp (2 b x)) B`, where `0 ≤ M(m, b)` for the exponentials `exp (m x)` of `N`, and
the adjoint of `exp (m₀ x) + (1 + exp (2 b x)) exp (m x)` is not symmetric on them. -/
theorem exists_inner_ne [Nontrivial H] (hc : ∀ x, Continuous fun v => W v x) {b m : ι → ℝ}
    (hm : ∑ e, ∑ f, m e * b f * M e f = -π) : ∃ f' f : H,
      (∀ N ∈ Submodule.span ℂ ((fun m : ι → ℝ => complexOperator hW fun i => -I * m i) ''
        {m | 0 ≤ ∑ e, ∑ f, m e * b f * M e f}), ∀ B ∈ exponentialSpan hW,
        (∃ g : H, ∀ w : entireVectors W, ⟪g, w⟫_ℂ =
          ⟪f', (N + (1 + complexOperator hW fun i => -2 * I * b i) * B) w⟫_ℂ) ∧
        ∃ g : H, ∀ w : entireVectors W, ⟪g, w⟫_ℂ =
          ⟪f, (N + (1 + complexOperator hW fun i => -2 * I * b i) * B) w⟫_ℂ) ∧
      ∀ m₀ : ι → ℝ, 0 ≤ ∑ e, ∑ f, m₀ e * b f * M e f → ∀ g' g : H,
        (∀ w : entireVectors W, ⟪g', w⟫_ℂ = ⟪f', (complexOperator hW (fun i => -I * m₀ i) +
          (1 + complexOperator hW fun i => -2 * I * b i) *
            complexOperator hW fun i => -I * m i) w⟫_ℂ) →
        (∀ w : entireVectors W, ⟪g, w⟫_ℂ = ⟪f, (complexOperator hW (fun i => -I * m₀ i) +
          (1 + complexOperator hW fun i => -2 * I * b i) *
            complexOperator hW fun i => -I * m i) w⟫_ℂ) → ⟪g', f⟫_ℂ ≠ ⟪f', g⟫_ℂ := by
  let P : ℂ → Module.End ℂ (entireVectors W) := fun z => complexOperator hW fun i => z * b i
  have hP : IsEntireGroup P := isEntireGroup hW hM h0 hn b
  have hE := hasWeight_complexOperator hW hM h0 hn b
  have hD := dense_entireVectors hW hM h0 hn hc
  have h1 : cexp (2 * (π / 2 : ℝ) * I) = -1 := by
    rw [← exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have h2 : cexp (2 * (3 * π / 2 : ℝ) * I) = -1 := by
    rw [show (2 * (3 * π / 2 : ℝ) * I : ℂ) = π * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, exp_pi_mul_I, exp_two_pi_mul_I, mul_one]
  have hEm : HasWeight P (π / 2 + 3 * π / 2) (complexOperator hW fun i => -I * m i) := by
    convert hE m using 1
    rw [hm]
    ring
  obtain ⟨x, hx⟩ : ∃ x : entireVectors W, complexOperator hW (fun i => -I * m i) x ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0 : H)
    obtain ⟨x, hx, hx0⟩ := hD.exists_mem_open isOpen_compl_singleton ⟨y, hy⟩
    refine ⟨complexOperator hW (fun i => I * m i) ⟨x, hx⟩, fun h => hx0 ?_⟩
    rw [complexOperator_apply_apply hW hM, neg_add_cancel] at h
    exact congrArg Subtype.val (((isEntireGroup hW hM h0 hn m).zero_apply _).symm.trans h)
  have hV : ∀ θ : ℝ, ∃ V : Module.End ℂ (entireVectors W),
      (∀ x y, ⟪(V x : H), V y⟫_ℂ = ⟪(x : H), y⟫_ℂ) ∧
      (∀ x, complexOperator hW (fun i => -I * m i) (V x) =
        V (complexOperator hW (fun i => -I * m i) x)) ∧
      ∀ (s : ℝ) x, P s (V x) = cexp (θ * s * I) • V (P s x) := fun θ => by
    refine ⟨complexOperator hW fun i => ((-θ / (2 * π) : ℝ) : ℂ) * m i, fun x y => ?_, fun x => ?_,
      fun s x => (complexOperator_comm hW hM _ _ _ _ _).trans ?_⟩
    · have hm := isEntireGroup hW hM h0 hn m
      refine (hm.inner_apply _ x _).trans ?_
      rw [conj_ofReal, hm.apply_apply, neg_add_cancel, hm.zero_apply]
    · rw [complexOperator_comm hW hM, hM]
      simp
    · have h : ∑ e, ∑ f, b e * m f * M e f = π := by
        have h := hM (m + b)
        simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, hM, hm] at h
        linarith
      rw [h]
      congr 2
      push_cast
      field_simp
  obtain ⟨x', x, h⟩ := hP.exists_integral_ne_zero hEm (by positivity) (by positivity) hV hx
  refine ⟨resolventVector P (3 * π / 2) x', resolventVector P (π / 2) x, fun N hN B hB => ?_,
    fun m₀ hm₀ g' g => hP.inner_ne hD (by positivity) (by positivity) h1 h2 (hE m₀)
      (by simpa using hm₀) hEm h⟩
  have hN' : N ∈ Submodule.span ℂ {E | ∃ μ ≤ 0, HasWeight P μ E} := by
    refine Submodule.span_mono ?_ hN
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, by simpa using hm, hE m⟩
  have hB' : B ∈ Submodule.span ℂ {E | ∃ μ, HasWeight P μ E} := by
    refine Submodule.span_mono ?_ hB
    rintro _ ⟨m, rfl⟩
    exact ⟨_, hE m⟩
  exact ⟨hP.exists_inner_eq (by positivity) h2 x' hN' hB',
    hP.exists_inner_eq (by positivity) h1 x hN' hB'⟩

end FurtherTheory.WeylOrbit
