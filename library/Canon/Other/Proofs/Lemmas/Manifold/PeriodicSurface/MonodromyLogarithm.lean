import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation
import Canon.Other.Proofs.Lemmas.Manifold.ZeroDerivative
import Canon.Other.Proofs.Lemmas.LinearAlgebra.UnitaryDiagonal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Logarithms of a covariantly constant gauge transformation

The polynomials in a covariantly constant matrix function are covariantly constant, so on a
connected manifold their traces are constant. For a gauge transformation this makes the eigenvalues
the same at all points, and interpolation on them gives a covariantly constant logarithm of the
`n`-th power, normalised to trace zero, with the one-parameter family that it generates.

## Main results

* `Canon.trace_aeval_eq_of_covariantDifferential_eq_zero`
* `Canon.IsGaugeTransformation.exists_monodromyLogarithm`
-/

noncomputable section

open Matrix Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ}
  {A : MatrixOneForm I X n} {P : X → Matrix (Fin n) (Fin n) ℂ}

/-- A polynomial in a unitarily diagonalised matrix is diagonalised by the same unitary. -/
private theorem aeval_conj_diagonal (U : unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (q : ℂ[X]) :
    aeval ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * star (U : Matrix (Fin n) (Fin n) ℂ)) q =
      (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ q.eval (d i)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    mem_unitaryGroup_iff'.1 U.2
  have hU' : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    mem_unitaryGroup_iff.1 U.2
  induction q using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, ← smul_one_eq_diagonal,
      mul_smul_comm, smul_mul_assoc, mul_one, hU']
  | add p q hp hq =>
    simp only [map_add, hp, hq, eval_add, ← diagonal_add, mul_add, add_mul]
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, map_mul, h, aeval_X]
    simp only [mul_assoc, eval_mul, eval_X, ← diagonal_mul_diagonal]
    rw [← mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)) (U : Matrix (Fin n) (Fin n) ℂ), hU,
      one_mul]

/-- The entries of a polynomial in a smooth matrix function are smooth. -/
private theorem contMDiff_entry_aeval (hP : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ P x i j)
    (q : ℂ[X]) (i j : Fin n) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ aeval (P x) q i j := by
  induction q using Polynomial.induction_on generalizing i j with
  | C a => simpa only [aeval_C] using contMDiff_const
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply]
    exact (hp i j).add (hq i j)
  | monomial k a h =>
    simp only [pow_succ, ← mul_assoc, map_mul _ (C a * _) Polynomial.X, aeval_X]
    exact contMDiff_entry_mul h hP i j

/-- Polynomials in a covariantly constant matrix function are covariantly constant. -/
theorem covariantDifferential_aeval_eq_zero (hP : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ P x i j)
    (hc : covariantDifferential A P = 0) (q : ℂ[X]) :
    covariantDifferential A (fun x ↦ aeval (P x) q) = 0 := by
  induction q using Polynomial.induction_on with
  | C a =>
    funext x
    ext v : 1
    simp only [aeval_C, covariantDifferential_apply, matrixDifferential_const,
      Algebra.commutes, sub_self, add_zero]
    rfl
  | add p q hp hq =>
    funext x
    ext v : 1
    have hd : matrixDifferential I (fun y ↦ aeval (P y) p + aeval (P y) q) x v =
        matrixDifferential I (fun y ↦ aeval (P y) p) x v +
          matrixDifferential I (fun y ↦ aeval (P y) q) x v := by
      ext i j
      simp only [matrixDifferential_apply, Matrix.add_apply]
      exact congrArg (fun L ↦ L v)
        (((contMDiff_entry_aeval hP p i j).mdifferentiableAt (by simp)).hasMFDerivAt.add
          ((contMDiff_entry_aeval hP q i j).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hp' := LinearMap.congr_fun (congrFun hp x) v
    have hq' := LinearMap.congr_fun (congrFun hq x) v
    simp only [covariantDifferential_apply, Pi.zero_apply, LinearMap.zero_apply] at hp' hq'
    simp only [map_add, covariantDifferential_apply, hd, mul_add, add_mul, Pi.zero_apply,
      LinearMap.zero_apply]
    linear_combination (norm := abel) hp' + hq'
  | monomial k a h =>
    funext x
    ext v : 1
    have h' := LinearMap.congr_fun (congrFun h x) v
    have hc' := LinearMap.congr_fun (congrFun hc x) v
    simp only [covariantDifferential_apply, Pi.zero_apply, LinearMap.zero_apply] at h' hc'
    simp only [pow_succ, ← mul_assoc, map_mul _ (C a * _) Polynomial.X, aeval_X,
      covariantDifferential_apply, matrixDifferential_mul' (contMDiff_entry_aeval hP _) hP,
      eq_neg_of_add_eq_zero_left h', eq_neg_of_add_eq_zero_left hc', Pi.zero_apply,
      LinearMap.zero_apply]
    simp only [neg_sub, sub_mul, mul_sub, mul_assoc]
    abel

variable [IsManifold I ∞ X]

/-- On a connected manifold the trace of a polynomial in a covariantly constant matrix function
is constant. -/
theorem trace_aeval_eq_of_covariantDifferential_eq_zero [PreconnectedSpace X]
    (hP : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ P x i j) (hc : covariantDifferential A P = 0)
    (q : ℂ[X]) (x y : X) : Matrix.trace (aeval (P x) q) = Matrix.trace (aeval (P y) q) := by
  have : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hd : ∀ i z, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun z ↦ aeval (P z) q i i) z := fun i z ↦
    (contMDiff_entry_aeval hP q i i).mdifferentiableAt (by simp)
  have hsum : ∀ z, HasMFDerivAt I 𝓘(ℝ, ℂ) (fun z ↦ Matrix.trace (aeval (P z) q)) z
      (∑ i, (mfderiv I 𝓘(ℝ, ℂ) (fun z ↦ aeval (P z) q i i) z : E →L[ℝ] ℂ)) := fun z ↦ by
    have h := HasMFDerivAt.sum (t := (Finset.univ : Finset (Fin n)))
      (f := fun i z ↦ aeval (P z) q i i) fun i _ ↦ (hd i z).hasMFDerivAt
    rwa [show (∑ i, fun z ↦ aeval (P z) q i i) = fun z ↦ Matrix.trace (aeval (P z) q) from
      funext fun z ↦ by simp [Matrix.trace]] at h
  refine apply_eq_of_mfderiv_eq_zero (fun z ↦ (hsum z).mdifferentiableAt) (fun z ↦ ?_) x y
  ext v
  have h := congrArg Matrix.trace (eq_neg_of_add_eq_zero_left
    ((covariantDifferential_apply A _ z v).symm.trans
      (LinearMap.congr_fun (congrFun (covariantDifferential_aeval_eq_zero hP hc q) z) v)))
  rw [Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_mul_comm (A z v), sub_self, neg_zero] at h
  rw [(hsum z).mfderiv]
  let w : E := v
  let D : Fin n → E →L[ℝ] ℂ := fun i ↦ mfderiv I 𝓘(ℝ, ℂ) (fun z ↦ aeval (P z) q i i) z
  show (∑ i, D i) w = (0 : ℂ)
  rw [_root_.sum_apply]
  exact h

namespace IsGaugeTransformation

variable [PreconnectedSpace X]

/-- A covariantly constant gauge transformation `P` on a connected manifold has, for every period
`L`, a smooth `Ξ` and a covariantly constant family `W` in `SU(n)` with `W' = -W Ξ` that returns
to itself after the time `L` up to `P ^ n`. -/
theorem exists_monodromyLogarithm [Nonempty X] (hP : IsGaugeTransformation I P)
    (hc : covariantDifferential A P = 0) {L : ℕ} (hL : 0 < L) :
    ∃ (Ξ : X → Matrix (Fin n) (Fin n) ℂ) (W : X → ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ Ξ x i j) ∧
      (∀ i j, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun z : X × ℝ ↦ W z.1 z.2 i j) ∧
      (∀ x t, W x t ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      (∀ x t i j, HasDerivAt (fun s ↦ W x s i j) ((-(W x t * Ξ x)) i j) t) ∧
      (∀ x t, P x ^ n * W x (t + L) = W x t) ∧
      ∀ t, covariantDifferential A (fun x ↦ W x t) = 0 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U, d, hd⟩ := exists_unitary_diagonal (mem_specialUnitaryGroup_iff.1 (hP.mem x₀)).1
  set Λ : Finset ℂ := Finset.univ.image fun i ↦ (d i : ℂ)
  have hdΛ : ∀ i, (d i : ℂ) ∈ Λ := fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  -- the eigenvalues at every point lie among those at the base point
  have hspec : ∀ x, ∃ (V : unitaryGroup (Fin n) ℂ) (e : Fin n → ℂ), (∀ i, e i ∈ Λ) ∧
      P x = (V : Matrix (Fin n) (Fin n) ℂ) * diagonal e *
        star (V : Matrix (Fin n) (Fin n) ℂ) ∧
      ∀ q : ℂ[X], ∑ i, q.eval (e i) = ∑ i, q.eval (d i : ℂ) := by
    intro x
    obtain ⟨V, e, he⟩ := exists_unitary_diagonal (mem_specialUnitaryGroup_iff.1 (hP.mem x)).1
    have htr : ∀ q : ℂ[X], ∑ i, q.eval (e i : ℂ) = ∑ i, q.eval (d i : ℂ) := fun q ↦ by
      have h := trace_aeval_eq_of_covariantDifferential_eq_zero hP.smooth hc q x x₀
      rwa [he, hd, aeval_conj_diagonal, aeval_conj_diagonal, Matrix.trace_mul_cycle,
        Matrix.trace_mul_cycle (U : Matrix (Fin n) (Fin n) ℂ), mem_unitaryGroup_iff'.1 U.2,
        mem_unitaryGroup_iff'.1 V.2, one_mul, one_mul, trace_diagonal, trace_diagonal] at h
    refine ⟨V, fun i ↦ e i, fun i ↦ ?_, he, htr⟩
    by_contra hi
    set s : Finset ℂ := (Finset.univ.image fun j ↦ (e j : ℂ)) ∪ Λ
    have heval : ∀ z ∈ s, (Lagrange.basis s id (e i : ℂ)).eval z =
        if z = (e i : ℂ) then 1 else 0 := by
      intro z hz
      split_ifs with h
      · rw [h]
        exact Lagrange.eval_basis_self (Set.injOn_id _)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) hz
    have h := htr (Lagrange.basis s id (e i : ℂ))
    rw [Finset.sum_congr rfl fun j _ ↦ heval _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
      Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ (heval _
        (Finset.mem_union_right _ (hdΛ j))).trans (if_neg fun h' : (d j : ℂ) = e i ↦
          hi (show (e i : ℂ) ∈ Λ from h' ▸ hdΛ j)),
      Finset.sum_boole, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at h
    exact h (Finset.mem_univ i) rfl
  have hzero : ∀ x (q q' : ℂ[X]), (∀ l ∈ Λ, q.eval l = q'.eval l) →
      aeval (P x) q = aeval (P x) q' := by
    intro x q q' h
    obtain ⟨V, e, heΛ, he, -⟩ := hspec x
    rw [he, aeval_conj_diagonal, aeval_conj_diagonal, funext fun i ↦ h _ (heΛ i)]
  -- the normalised logarithm of the eigenvalues
  have hexp : ∀ i, Complex.exp (Complex.arg (d i : ℂ) * Complex.I) = (d i : ℂ) := fun i ↦ by
    have h := Complex.norm_mul_exp_arg_mul_I (d i : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ i, (Complex.arg (d i : ℂ) : ℂ) = k * (2 * Real.pi) := by
    have hdet : ∏ i, (d i : ℂ) = 1 := by
      rw [← (mem_specialUnitaryGroup_iff.1 (hP.mem x₀)).2, hd, det_mul_right_comm,
        mem_unitaryGroup_iff.1 U.2, one_mul,
        det_diagonal]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp ((∑ i, (Complex.arg (d i : ℂ) : ℂ)) * Complex.I) = 1 by
        rw [Finset.sum_mul, Complex.exp_sum, ← hdet]
        exact Finset.prod_congr rfl fun i _ ↦ hexp i)
    refine ⟨k, mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)⟩
    ring
  set c : ℂ → ℂ := fun l ↦
    Complex.I * ((n : ℂ) * (Complex.arg l : ℂ) - 2 * Real.pi * k) / L with hcdef
  set g : ℝ → ℂ → ℂ := fun t l ↦ Complex.exp (-(t : ℂ) * c l) with hg
  have hev : ∀ (r : ℂ → ℂ), ∀ l ∈ Λ, (Lagrange.interpolate Λ id r).eval l = r l := fun r l hl ↦
    Lagrange.eval_interpolate_at_node (v := id) r (Set.injOn_id _) hl
  set B : ℂ → X → Matrix (Fin n) (Fin n) ℂ := fun l x ↦ aeval (P x) (Lagrange.basis Λ id l)
  have happly : ∀ (r : ℂ → ℂ) x i j, aeval (P x) (Lagrange.interpolate Λ id r) i j =
      ∑ l ∈ Λ, r l * B l x i j := by
    intro r x i j
    simp only [Lagrange.interpolate_apply, map_sum, map_mul, aeval_C, Matrix.sum_apply, B,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  have hcnorm : ∀ t l, ‖g t l‖ = 1 := fun t l ↦ by
    simp [hg, hcdef, Complex.norm_exp, Complex.div_re, Complex.div_im]
  have hsum : ∑ i, c (d i : ℂ) = 0 := by
    simp only [hcdef, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, hk,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨fun x ↦ aeval (P x) (Lagrange.interpolate Λ id c),
    fun x t ↦ aeval (P x) (Lagrange.interpolate Λ id (g t)),
    contMDiff_entry_aeval hP.smooth _, fun i j ↦ ?_, fun x t ↦ ?_, fun x t i j ↦ ?_,
    fun x t ↦ ?_, fun t ↦ covariantDifferential_aeval_eq_zero hP.smooth hc _⟩
  · simp only [happly]
    refine contMDiff_finsetSum fun l _ ↦ (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (ContMDiff.prodMk_space ?_ ((contMDiff_entry_aeval hP.smooth _ i j).comp contMDiff_fst))
    have : ContDiff ℝ ∞ fun s : ℝ ↦ g s l :=
      ((Complex.ofRealCLM.contDiff (n := ∞)).neg.mul contDiff_const).cexp
    exact this.contMDiff.comp contMDiff_snd
  · obtain ⟨V, e, heΛ, he, htr⟩ := hspec x
    simp only [he, aeval_conj_diagonal, fun i ↦ hev (g t) _ (heΛ i)]
    refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem (mul_mem V.2 (mem_unitaryGroup_iff.2 ?_))
      (Unitary.star_mem V.2), ?_⟩
    · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      show g t (e i) * (starRingEnd ℂ) (g t (e i)) = 1
      simp [Complex.mul_conj', hcnorm]
    · have hsum' : ∑ i, c (e i) = 0 := by
        rw [← hsum, ← Finset.sum_congr rfl fun i _ ↦ hev c _ (heΛ i), htr,
          Finset.sum_congr rfl fun i _ ↦ hev c _ (hdΛ i)]
      rw [det_mul_right_comm, mem_unitaryGroup_iff.1 V.2, one_mul, det_diagonal]
      simp only [hg, ← Complex.exp_sum, ← Finset.mul_sum, hsum', mul_zero, Complex.exp_zero]
  · have hderiv : (-(aeval (P x) (Lagrange.interpolate Λ id (g t)) *
        aeval (P x) (Lagrange.interpolate Λ id c))) =
        aeval (P x) (Lagrange.interpolate Λ id fun l ↦ g t l * -c l) := by
      rw [← map_mul, ← map_neg]
      refine hzero x _ _ fun l hl ↦ ?_
      simp only [eval_neg, eval_mul, hev _ l hl, mul_neg]
    rw [hderiv]
    simp only [happly, hg]
    refine HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.mul_const ?_ _
    simpa using ((hasDerivAt_id t).ofReal_comp.neg.mul_const (c l)).cexp
  · rw [show P x ^ n = aeval (P x) ((Polynomial.X : ℂ[X]) ^ n) by simp, ← map_mul]
    refine hzero x _ _ fun l hl ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
    rw [eval_mul, eval_pow, eval_X, hev _ _ hl, hev _ _ hl]
    conv_lhs => arg 1; rw [← hexp i]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    have : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    simp only [hcdef]
    push_cast
    field_simp
    ring

end IsGaugeTransformation

end Canon

end
