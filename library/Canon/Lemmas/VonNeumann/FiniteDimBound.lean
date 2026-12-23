/-
Elements of a finite-dimensional star-algebra with a faithful positive functional are bounded.
-/
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Bounds in a finite-dimensional star-algebra

A finite-dimensional complex star-algebra with a faithful positive linear functional is a
C*-algebra: it acts faithfully on itself by left multiplication, as a star-algebra of operators
on a finite-dimensional Hilbert space.  This file proves the one consequence that is needed to
bound products in larger algebras: for every element `b` there is a real number `C ≥ 0` such
that `C - b⋆ b` is of the form `c⋆ c`.

## Main results

* `exists_smul_one_sub_star_mul_self_eq`: the bound.
-/

open scoped ComplexOrder

/-- A symmetric operator `T` on a finite-dimensional complex inner product space is bounded by
a real number `C ≥ 0`, and `C - T` has a square root that is a polynomial in `T` with real
coefficients: the polynomial `p ^ 2 - (C - X)` vanishes at `T`. -/
theorem LinearMap.IsSymmetric.exists_aeval_sq_sub_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) :
    ∃ (C : ℝ) (p : Polynomial ℝ), 0 ≤ C ∧
      Polynomial.aeval T ((p.map (algebraMap ℝ ℂ)) ^ 2 -
        (Polynomial.C (C : ℂ) - Polynomial.X)) = 0 := by
  classical
  have hn : Module.finrank ℂ V = Module.finrank ℂ V := rfl
  let ev : Fin (Module.finrank ℂ V) → ℝ := hT.eigenvalues hn
  let C : ℝ := ∑ i, |ev i|
  let p : Polynomial ℝ :=
    Lagrange.interpolate (Finset.univ.image ev) (fun x : ℝ => x) fun x => Real.sqrt (C - x)
  have hp : ∀ i, p.eval (ev i) = Real.sqrt (C - ev i) := fun i =>
    Lagrange.eval_interpolate_at_node (v := fun x : ℝ => x) _ (fun _ _ _ _ h => h)
      (Finset.mem_image_of_mem ev (Finset.mem_univ i))
  have hC : ∀ i, ev i ≤ C := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |ev j|) (fun j _ => abs_nonneg (ev j))
      (Finset.mem_univ i))
  refine ⟨C, p, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  refine (hT.eigenvectorBasis hn).toBasis.ext fun i => ?_
  have h1 : (p.map (algebraMap ℝ ℂ)).eval ((ev i : ℝ) : ℂ) = ((p.eval (ev i) : ℝ) : ℂ) := by
    rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]
  have h2 : Module.End.HasEigenvector T ((ev i : ℝ) : ℂ) (hT.eigenvectorBasis hn i) :=
    hT.hasEigenvector_eigenvectorBasis hn i
  rw [OrthonormalBasis.coe_toBasis, Module.End.aeval_apply_of_hasEigenvector h2,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, h1, hp i, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (hC i)),
    Complex.ofReal_sub, sub_self, zero_smul, LinearMap.zero_apply]

/-- In a finite-dimensional complex star-algebra with a linear functional `tr` such that
`tr (a⋆ a) ≥ 0`, with equality only for `a = 0`, every element `b` is bounded: there are a real
number `C ≥ 0` and an element `c` with `C • 1 - b⋆ b = c⋆ c`. -/
theorem exists_smul_one_sub_star_mul_self_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Module.Finite ℂ A] (tr : A →ₗ[ℂ] ℂ)
    (hpos : ∀ a : A, 0 ≤ tr (star a * a)) (hfaith : ∀ a : A, tr (star a * a) = 0 → a = 0)
    (b : A) : ∃ (C : ℝ) (c : A), 0 ≤ C ∧ (C : ℂ) • (1 : A) - star b * b = star c * c := by
  classical
  have hh : star (star b * b) = star b * b := by rw [star_mul, star_star]
  have him : ∀ x : A, (tr (star x * x)).im = 0 := fun x =>
    (Complex.nonneg_iff.mp (hpos x)).2.symm
  have hherm : ∀ x y : A, (starRingEnd ℂ) (tr (star y * x)) = tr (star x * y) := by
    intro x y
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
  have hsym : ∃ (C : ℝ) (p : Polynomial ℝ), 0 ≤ C ∧
      Polynomial.aeval (LinearMap.mulLeft ℂ (star b * b)) ((p.map (algebraMap ℝ ℂ)) ^ 2 -
        (Polynomial.C (C : ℂ) - Polynomial.X)) = 0 := by
    let core : InnerProductSpace.Core ℂ A :=
      { inner := fun x y => tr (star x * y)
        conj_inner_symm := fun x y => hherm x y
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
    have hT : (LinearMap.mulLeft ℂ (star b * b)).IsSymmetric := fun x y => by
      change tr (star (star b * b * x) * y) = tr (star x * (star b * b * y))
      rw [star_mul, hh, mul_assoc]
    exact hT.exists_aeval_sq_sub_eq_zero
  obtain ⟨C, p, hC, hp⟩ := hsym
  have hc1 : star (Polynomial.aeval (star b * b) (p.map (algebraMap ℝ ℂ))) =
      Polynomial.aeval (star b * b) (p.map (algebraMap ℝ ℂ)) := by
    simp only [Polynomial.aeval_eq_sum_range, star_sum, star_smul, star_pow, hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.star_def, Complex.conj_ofReal]
  have key : Polynomial.aeval (star b * b) ((p.map (algebraMap ℝ ℂ)) ^ 2 -
      (Polynomial.C (C : ℂ) - Polynomial.X)) = 0 := by
    have h0 : Algebra.lmul ℂ A (Polynomial.aeval (star b * b) ((p.map (algebraMap ℝ ℂ)) ^ 2 -
        (Polynomial.C (C : ℂ) - Polynomial.X))) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact hp
    have h2 := congrArg (fun f : A →ₗ[ℂ] A => f 1) h0
    simpa using h2
  rw [map_sub, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, sub_eq_zero] at key
  exact ⟨C, _, hC, by rw [hc1, ← pow_two, key]⟩
