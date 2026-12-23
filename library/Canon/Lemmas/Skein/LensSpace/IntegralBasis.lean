import Canon.Lemmas.Skein.LensSpace
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The basis of the skein module of a lens space over a domain

For a gluing matrix `(a p; b q)` of determinant `-1` with `p > 0` the classes `1 ⊗ αᵏ`,
`0 ≤ k ≤ p / 2`, span the tensor product presentation of the skein module of the lens space over
every ring.  The functionals `lensBracket` are diagonal on `p / 2 + 1` vectors, with diagonal
values `u (1 - A ^ (4 m))` or `2 u (1 - A ^ (4 m))` for units `u`.  Over a domain in which these
values are not zero, a spanning family of `p / 2 + 1` vectors is then linearly independent: the
classes `1 ⊗ αᵏ` form a basis.  This is the theorem of Hoste and Przytycki over the Laurent
polynomials `ℤ[A, A⁻¹]`, in the presentation of Frohman and Gelca.

Main results:

* `Skein.linearIndependent_of_span_of_diagonal`: over a domain, a finite spanning family is
  linearly independent as soon as as many functionals are diagonal on as many vectors.
* `Skein.linearIndependent_lens_corePow_of_isDomain`, `Skein.exists_basis_lens_corePow`: the
  basis `1 ⊗ αᵏ`, `0 ≤ k ≤ p / 2`, over a domain in which `2 ≠ 0` and `A ^ (4 m) ≠ 1`.
* `Skein.exists_basis_lens_corePow_laurent`: the basis over `ℤ[A, A⁻¹]`.
-/

namespace Skein

open QuantumTorus LaurentModel TensorProduct

/-- Over a domain, a finite family `v` that spans a module is linearly independent as soon as
there are as many linear functionals `G i` and vectors `w i` with `G i (w j) = 0` for `i ≠ j` and
`G i (w i) ≠ 0`. -/
theorem linearIndependent_of_span_of_diagonal {ι R N : Type*} [Fintype ι] [CommRing R]
    [IsDomain R] [AddCommGroup N] [Module R N] (v : ι → N)
    (hv : Submodule.span R (Set.range v) = ⊤) (G : ι → N →ₗ[R] R) (w : ι → N)
    (h0 : ∀ i j, i ≠ j → G i (w j) = 0) (h1 : ∀ i, G i (w i) ≠ 0) : LinearIndependent R v := by
  classical
  have hW : ∀ j, ∃ c : ι → R, ∑ k, c k • v k = w j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun R).mp (hv ▸ Submodule.mem_top)
  choose W hW using hW
  -- the matrix of the functionals on the spanning family
  let B : Matrix ι ι R := Matrix.of fun i k => G i (v k)
  have hBW : B * Matrix.of (fun k j => W j k) = Matrix.diagonal fun i => G i (w i) := by
    ext i j
    have h : ∑ k, G i (v k) * W j k = G i (w j) := by
      rw [← hW j, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.of_apply, B]
    rw [h]
    split_ifs with hij
    · rw [hij]
    · exact h0 i j hij
  have hdet : B.det ≠ 0 := by
    intro h
    have h' := congrArg Matrix.det hBW
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_diagonal] at h'
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => h1 i) h'.symm
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hBc : B.mulVec c = 0 := by
    ext i
    have h := congrArg (G i) hc
    rw [map_sum, map_zero] at h
    rw [Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hBc)

variable {R : Type*} [CommRing R] [IsDomain R] (A : Rˣ)

/-- The theorem of Hoste and Przytycki over a domain, in the presentation of Frohman and Gelca:
over a domain in which `2 ≠ 0` and `A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`, the classes `1 ⊗ αᵏ`,
`0 ≤ k ≤ p / 2`, of the skein module of the lens space glued by a matrix `(a p; b q)` of
determinant `-1` are linearly independent. -/
theorem linearIndependent_lens_corePow_of_isDomain (a b q : ℤ) (n : ℕ) (hn : 0 < n)
    (hdet : a * q - b * n = -1) (h2 : (2 : R) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : R) ^ (4 * m) ≠ 1) :
    LinearIndependent R fun k : Fin (n / 2 + 1) => LensSkein.corePow R A a b n q k := by
  have hp : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : ∀ m : ℕ, 0 < m → m ≤ n → (1 : R) - ((A ^ (4 * (m : ℤ)) : Rˣ) : R) ≠ 0 := by
    intro m hm hmn
    rw [show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
    exact sub_ne_zero.mpr (Ne.symm (hA m hm hmn))
  choose x hx using exists_solidTorusToLaurent_eq_anti R A
  refine linearIndependent_of_span_of_diagonal _ (lens_span_corePow R A a b q n hn hdet)
    (fun i : Fin (n / 2 + 1) => lensBracket R A hp hdet (a * ((i : ℕ) : ℤ)))
    (fun i => LensSkein.mk R A a b n q
      (x (if (i : ℕ) = 0 then (n : ℤ) else ((i : ℕ) : ℤ)) ⊗ₜ[R] x (n : ℤ))) ?_ ?_
  · intro i i' hii'
    have hne : (i : ℕ) ≠ (i' : ℕ) := fun h => hii' (Fin.ext h)
    obtain ⟨hd1, hd2⟩ := not_dvd_of_ne hn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp i'.isLt)
      hne
    rw [lensBracket_mk_tmul_of_anti R A hp hdet _ (hx _) (hx _),
      lensKernel_eq_zero_of_not_dvd A hdet (dvd_refl _) hd1,
      lensKernel_eq_zero_of_not_dvd A hdet (Int.dvd_neg.mpr (dvd_refl _)) hd1,
      lensKernel_eq_zero_of_not_dvd A hdet (dvd_refl _) hd2,
      lensKernel_eq_zero_of_not_dvd A hdet (Int.dvd_neg.mpr (dvd_refl _)) hd2]
    ring
  · intro i
    rw [lensBracket_mk_tmul_of_anti R A hp hdet _ (hx _) (hx _)]
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0, h0, Nat.cast_zero, mul_zero]
      obtain ⟨u, hu⟩ := exists_lensKernel_zero_eq A a b q hp
      rw [hu]
      exact mul_ne_zero (mul_ne_zero h2 u.ne_zero) (hpow n hn le_rfl)
    · rw [if_neg h0]
      have hi := Nat.lt_succ_iff.mp i.isLt
      obtain ⟨u, c, hc, hu⟩ := exists_lensKernel_diag_eq A hdet (t := ((i : ℕ) : ℤ))
        (by omega) (by omega)
      rw [hu]
      have hc0 : c ≠ 0 := by
        rcases hc with rfl | rfl
        · exact one_ne_zero
        · exact h2
      exact mul_ne_zero (mul_ne_zero hc0 u.ne_zero) (hpow i (by omega) (by omega))

/-- Over a domain in which `2 ≠ 0` and `A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`, the classes `1 ⊗ αᵏ`,
`0 ≤ k ≤ p / 2`, form a basis of the skein module of the lens space glued by a matrix
`(a p; b q)` of determinant `-1`. -/
theorem exists_basis_lens_corePow (a b q : ℤ) (n : ℕ) (hn : 0 < n)
    (hdet : a * q - b * n = -1) (h2 : (2 : R) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : R) ^ (4 * m) ≠ 1) :
    ∃ B : Module.Basis (Fin (n / 2 + 1)) R (LensSkein R A a b n q),
      ∀ k, B k = LensSkein.corePow R A a b n q k :=
  ⟨Module.Basis.mk (linearIndependent_lens_corePow_of_isDomain A a b q n hn hdet h2 hA)
      (lens_span_corePow R A a b q n hn hdet).ge,
    fun k => Module.Basis.mk_apply _ _ k⟩

/-- The theorem of Hoste and Przytycki in the presentation of Frohman and Gelca: over the Laurent
polynomials `ℤ[A, A⁻¹]`, with the variable as the parameter, the classes `1 ⊗ αᵏ`,
`0 ≤ k ≤ p / 2`, form a basis of the skein module of the lens space glued by a matrix
`(a p; b q)` of determinant `-1`. -/
theorem exists_basis_lens_corePow_laurent (A : (LaurentPolynomial ℤ)ˣ)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) (a b q : ℤ) (n : ℕ) (hn : 0 < n)
    (hdet : a * q - b * n = -1) :
    ∃ B : Module.Basis (Fin (n / 2 + 1)) (LaurentPolynomial ℤ)
        (LensSkein (LaurentPolynomial ℤ) A a b n q),
      ∀ k, B k = LensSkein.corePow (LaurentPolynomial ℤ) A a b n q k := by
  refine exists_basis_lens_corePow A a b q n hn hdet ?_ ?_
  · intro h
    have e : (2 : LaurentPolynomial ℤ) = LaurentPolynomial.C 2 := by
      rw [LaurentPolynomial.C_eq_algebraMap]
      simp
    rw [e] at h
    have h' := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 0) h
    simp at h'
  · intro m hm _ h
    rw [hA, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_zero] at h
    have h' := congrArg LaurentPolynomial.degree h
    rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h'
    have h'' : ((4 * m : ℕ) : ℤ) * 1 = 0 := by exact_mod_cast h'
    omega

end Skein
