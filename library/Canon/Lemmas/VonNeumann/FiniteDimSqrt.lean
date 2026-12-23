/-
Square roots in a finite-dimensional star-algebra with a faithful positive functional.
-/
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Square roots in a finite-dimensional star-algebra

A finite-dimensional complex star-algebra `A` with a faithful positive linear functional `tr`
acts faithfully on itself by left multiplication, as a star-algebra of operators on the
finite-dimensional Hilbert space with the inner product `tr (star x * y)`. So an element that is
positive as an operator is positive in the algebra: a self-adjoint `p` with
`tr (star z * (p * z)) ≥ 0` for all `z` is the square of a self-adjoint element, which is a
polynomial in `p` with real coefficients.

## Main results

* `LinearMap.IsPositive.exists_aeval_sq_sub_eq_zero`: a positive operator on a
  finite-dimensional inner product space has a square root that is a real polynomial in it.
* `exists_star_eq_self_mul_self_eq`: the square root in the algebra.
-/

open scoped ComplexOrder

/-- A positive operator `T` on a finite-dimensional complex inner product space has a square
root that is a polynomial in `T` with real coefficients: the polynomial `p ^ 2 - X` vanishes at
`T`. -/
theorem LinearMap.IsPositive.exists_aeval_sq_sub_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} (hT : T.IsPositive) :
    ∃ p : Polynomial ℝ,
      Polynomial.aeval T ((p.map (algebraMap ℝ ℂ)) ^ 2 - Polynomial.X) = 0 := by
  classical
  have hn : Module.finrank ℂ V = Module.finrank ℂ V := rfl
  let ev : Fin (Module.finrank ℂ V) → ℝ := hT.isSymmetric.eigenvalues hn
  let p : Polynomial ℝ :=
    Lagrange.interpolate (Finset.univ.image ev) (fun x : ℝ => x) fun x => Real.sqrt x
  have hp : ∀ i, p.eval (ev i) = Real.sqrt (ev i) := fun i =>
    Lagrange.eval_interpolate_at_node (v := fun x : ℝ => x) _ (fun _ _ _ _ h => h)
      (Finset.mem_image_of_mem ev (Finset.mem_univ i))
  refine ⟨p, (hT.isSymmetric.eigenvectorBasis hn).toBasis.ext fun i => ?_⟩
  have h1 : (p.map (algebraMap ℝ ℂ)).eval ((ev i : ℝ) : ℂ) = ((p.eval (ev i) : ℝ) : ℂ) := by
    rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]
  have h2 : Module.End.HasEigenvector T ((ev i : ℝ) : ℂ)
      (hT.isSymmetric.eigenvectorBasis hn i) :=
    hT.isSymmetric.hasEigenvector_eigenvectorBasis hn i
  rw [OrthonormalBasis.coe_toBasis, Module.End.aeval_apply_of_hasEigenvector h2,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, h1, hp i,
    ← Complex.ofReal_pow, Real.sq_sqrt (hT.nonneg_eigenvalues hn i), sub_self, zero_smul,
    LinearMap.zero_apply]

/-- A linear functional `tr` on a complex star-algebra with `tr (star a * a)` real for all `a`
is hermitian: `tr (star x * y)` is the conjugate of `tr (star y * x)`. -/
theorem conj_tr_star_mul_of_im_eq_zero {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (tr : A →ₗ[ℂ] ℂ) (him : ∀ a : A, (tr (star a * a)).im = 0) (x y : A) :
    (starRingEnd ℂ) (tr (star y * x)) = tr (star x * y) := by
  have e1 : tr (star (x + y) * (x + y)) =
      tr (star x * x) + tr (star x * y) + tr (star y * x) + tr (star y * y) := by
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add]
    ring
  have e2 : tr (star (x + Complex.I • y) * (x + Complex.I • y)) =
      tr (star x * x) + Complex.I * tr (star x * y) - Complex.I * tr (star y * x) +
        tr (star y * y) := by
    simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
      map_smul, smul_eq_mul, Complex.star_def, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h1 := him (x + y)
  have h2 := him (x + Complex.I • y)
  rw [e1] at h1
  rw [e2] at h2
  have hx := him x
  have hy := him y
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- In a finite-dimensional complex star-algebra with a linear functional `tr` such that
`tr (star a * a) ≥ 0`, with equality only for `a = 0`, a self-adjoint element `p` with
`tr (star z * (p * z)) ≥ 0` for all `z` is the square of a self-adjoint element. -/
theorem exists_star_eq_self_mul_self_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Module.Finite ℂ A] (tr : A →ₗ[ℂ] ℂ)
    (hpos : ∀ a : A, 0 ≤ tr (star a * a)) (hfaith : ∀ a : A, tr (star a * a) = 0 → a = 0)
    {p : A} (hp : star p = p) (hp' : ∀ z : A, 0 ≤ (tr (star z * (p * z))).re) :
    ∃ c : A, star c = c ∧ c * c = p := by
  classical
  have him : ∀ x : A, (tr (star x * x)).im = 0 := fun x =>
    (Complex.nonneg_iff.mp (hpos x)).2.symm
  have hsym : ∃ q : Polynomial ℝ,
      Polynomial.aeval (LinearMap.mulLeft ℂ p) ((q.map (algebraMap ℝ ℂ)) ^ 2 -
        Polynomial.X) = 0 := by
    let core : InnerProductSpace.Core ℂ A :=
      { inner := fun x y => tr (star x * y)
        conj_inner_symm := fun x y => conj_tr_star_mul_of_im_eq_zero tr him x y
        re_inner_nonneg := fun x => (Complex.nonneg_iff.mp (hpos x)).1
        add_left := fun x y z => by
          change tr (star (x + y) * z) = tr (star x * z) + tr (star y * z)
          rw [star_add, add_mul, map_add]
        smul_left := fun x y r => by
          change tr (star (r • x) * y) = (starRingEnd ℂ) r * tr (star x * y)
          rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
          rfl
        definite := fun x h => hfaith x h }
    let _ : NormedAddCommGroup A := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    let _ : InnerProductSpace ℂ A := InnerProductSpace.ofCore _
    have hT : (LinearMap.mulLeft ℂ p).IsPositive := by
      refine ⟨fun x y => ?_, fun z => ?_⟩
      · change tr (star (p * x) * y) = tr (star x * (p * y))
        rw [star_mul, hp, mul_assoc]
      · change 0 ≤ (tr (star (p * z) * z)).re
        rw [star_mul, hp, mul_assoc]
        exact hp' z
    exact hT.exists_aeval_sq_sub_eq_zero
  obtain ⟨q, hq⟩ := hsym
  have hc1 : star (Polynomial.aeval p (q.map (algebraMap ℝ ℂ))) =
      Polynomial.aeval p (q.map (algebraMap ℝ ℂ)) := by
    simp only [Polynomial.aeval_eq_sum_range, star_sum, star_smul, star_pow, hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.star_def, Complex.conj_ofReal]
  have key : Polynomial.aeval p ((q.map (algebraMap ℝ ℂ)) ^ 2 - Polynomial.X) = 0 := by
    have h0 : Algebra.lmul ℂ A (Polynomial.aeval p ((q.map (algebraMap ℝ ℂ)) ^ 2 -
        Polynomial.X)) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact hq
    have h2 := congrArg (fun f : A →ₗ[ℂ] A => f 1) h0
    simpa using h2
  rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at key
  exact ⟨_, hc1, by rw [← pow_two, key]⟩
