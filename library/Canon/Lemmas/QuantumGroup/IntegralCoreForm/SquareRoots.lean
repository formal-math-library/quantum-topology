import Canon.QuantumGroup.CyclotomicSqrtExtension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Adjoining square roots gives a free module

Let `a_i` be elements of a commutative ring `R`. The algebra `R[x_i] / (x_i² - a_i)` is a free
`R`-module: the square-free monomials in the `x_i` are a basis. So the extension `Ã` of
`A = ℤ[v, v⁻¹]` by square roots of the cyclotomic values is free over `A`.

## Main results

* `AdjoinSqrt.basis`: the basis of the square-free monomials.
* `CyclotomicSqrtExtension.free`: the extension `Ã` is a free `A`-module.
* `CyclotomicSqrtExtension.not_sqrtCyclotomic_dvd_one`: the adjoined roots are not units.
-/

noncomputable section

open MvPolynomial

namespace AdjoinSqrt

variable {R σ : Type*} [CommRing R] (a : σ → R)

/-- The ideal of the relations `x_i² = a_i`. -/
abbrev relations : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range fun i => X i ^ 2 - C (a i))

/-- The remainder of a polynomial: a monomial `x^m` is replaced by the square-free monomial with the
exponents `m_i mod 2`, times the product of the `a_i ^ ⌊m_i / 2⌋`. -/
def remainder : MvPolynomial σ R →ₗ[R] (σ →₀ ℕ) →₀ R :=
  (basisMonomials σ R).constr R fun m =>
    Finsupp.single (m.mapRange (· % 2) rfl)
      ((m.mapRange (· / 2) rfl).prod fun i n => a i ^ n)

/-- The remainder of a monomial. -/
theorem remainder_monomial (m : σ →₀ ℕ) (r : R) :
    remainder a (monomial m r) =
      Finsupp.single (m.mapRange (· % 2) rfl)
        (r * (m.mapRange (· / 2) rfl).prod fun i n => a i ^ n) := by
  have h : monomial m r = r • basisMonomials σ R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, remainder, Module.Basis.constr_basis, Finsupp.smul_single, smul_eq_mul]

/-- Multiples of a relation have the remainder `0`. -/
theorem remainder_mul_relation (p : MvPolynomial σ R) (i : σ) :
    remainder a (p * (X i ^ 2 - C (a i))) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    have h1 : (m + Finsupp.single i 2).mapRange (· % 2) rfl = m.mapRange (· % 2) rfl := by
      ext j
      by_cases hj : i = j
      · subst hj
        simp
      · simp [Finsupp.single_eq_of_ne' hj]
    have h2 : (m + Finsupp.single i 2).mapRange (· / 2) rfl =
        m.mapRange (· / 2) rfl + Finsupp.single i 1 := by
      ext j
      by_cases hj : i = j
      · subst hj
        simp
      · simp [Finsupp.single_eq_of_ne' hj]
    have h3 : ((m.mapRange (· / 2) rfl + Finsupp.single i 1).prod fun i n => a i ^ n) =
        ((m.mapRange (· / 2) rfl).prod fun i n => a i ^ n) * a i := by
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
      congr 1
      exact (Finsupp.prod_single_index (h := fun i n => a i ^ n) (pow_zero _)).trans (pow_one _)
    rw [mul_sub, map_sub, X_pow_eq_monomial, monomial_mul, mul_one, mul_comm _ (C _),
      C_mul_monomial, remainder_monomial, remainder_monomial, h1, h2, h3, sub_eq_zero]
    congr 1
    ring
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

/-- The remainder vanishes on the ideal of the relations. -/
theorem remainder_of_mem {p : MvPolynomial σ R} (hp : p ∈ relations a) : remainder a p = 0 := by
  suffices h : ∀ q, remainder a (q * p) = 0 by simpa using h 1
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun q => remainder_mul_relation a q i
  | zero => simp
  | add x y _ _ hx hy => exact fun q => by rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => exact fun q => by rw [smul_eq_mul, ← mul_assoc, hx]

/-- The remainder on the quotient by the relations. -/
def quotientRemainder : (MvPolynomial σ R ⧸ relations a) →ₗ[R] (σ →₀ ℕ) →₀ R :=
  ((relations a).restrictScalars R).liftQ (remainder a) fun _ hp => remainder_of_mem a hp

/-- The exponent vectors of the square-free monomials. -/
abbrev SquareFree (σ : Type*) : Type _ := {m : σ →₀ ℕ // ∀ i, m i < 2}

/-- In the quotient a monomial is a multiple of a square-free one. -/
theorem mk_monomial (m : σ →₀ ℕ) :
    Ideal.Quotient.mk (relations a) (monomial m 1) =
      algebraMap R _ ((m.mapRange (· / 2) rfl).prod fun i n => a i ^ n) *
        Ideal.Quotient.mk (relations a) (monomial (m.mapRange (· % 2) rfl) 1) := by
  have hX : ∀ i, Ideal.Quotient.mk (relations a) (X i) ^ 2 =
      algebraMap R (MvPolynomial σ R ⧸ relations a) (a i) := fun i => by
    rw [← map_pow]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
  have hm : m = m.mapRange (· % 2) rfl + 2 • m.mapRange (· / 2) rfl := by
    ext i
    simp [Nat.mod_add_div]
  have h1 : (monomial m 1 : MvPolynomial σ R) = monomial (m.mapRange (· % 2) rfl) 1 *
      monomial (m.mapRange (· / 2) rfl) 1 ^ 2 := by
    rw [monomial_pow, monomial_mul, one_pow, mul_one, ← hm]
  rw [h1, map_mul, monomial_eq (s := m.mapRange (· / 2) rfl), C_1, one_mul, Finsupp.prod, map_pow,
    map_prod, ← Finset.prod_pow, mul_comm, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, ← hX, ← pow_mul, ← pow_mul, mul_comm]

/-- **The square-free monomials are a basis** of the algebra `R[x_i] / (x_i² - a_i)`. -/
def basis : Module.Basis (SquareFree σ) R (MvPolynomial σ R ⧸ relations a) :=
  Module.Basis.mk (v := fun m => Ideal.Quotient.mk (relations a) (monomial m.1 1))
    (by
      refine LinearIndependent.of_comp (quotientRemainder a) ?_
      have h : (quotientRemainder a ∘ fun m : SquareFree σ =>
          Ideal.Quotient.mk (relations a) (monomial m.1 1)) =
          fun m : SquareFree σ => Finsupp.single m.1 (1 : R) := by
        funext m
        have h1 : m.1.mapRange (· % 2) rfl = m.1 := by
          ext i
          simpa using Nat.mod_eq_of_lt (m.2 i)
        have h2 : m.1.mapRange (· / 2) rfl = 0 := by
          ext i
          simpa using m.2 i
        refine (remainder_monomial a m.1 1).trans ?_
        rw [h1, h2, Finsupp.prod_zero_index, mul_one]
      rw [h]
      exact (Finsupp.linearIndependent_single_one R (σ →₀ ℕ)).comp _ Subtype.val_injective)
    (by
      rintro x -
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hs : ∀ (r : R) (x : MvPolynomial σ R ⧸ relations a), algebraMap R _ r * x = r • x :=
        fun r x => (Algebra.smul_def r x).symm
      induction p using MvPolynomial.induction_on' with
      | monomial m r =>
        have h : Ideal.Quotient.mk (relations a) (monomial m r) =
            algebraMap R _ r * Ideal.Quotient.mk (relations a) (monomial m 1) :=
          (congrArg (Ideal.Quotient.mk _) (by rw [C_mul_monomial, mul_one])).trans
            (map_mul _ (C r) _)
        rw [h, mk_monomial, hs, hs]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨⟨m.mapRange (· % 2) rfl, fun i => by simpa using Nat.mod_lt _ two_pos⟩, rfl⟩))
      | add p q hp hq => rw [map_add]; exact add_mem hp hq)

end AdjoinSqrt

namespace CyclotomicSqrtExtension

/-- The extension `Ã` is a free module over the Laurent polynomials. -/
theorem free : Module.Free (LaurentPolynomial ℤ) CyclotomicSqrtExtension :=
  Module.Free.of_basis (AdjoinSqrt.basis LaurentPolynomial.qCyclotomic)

/-- The adjoined roots are not units: the square root of `φ_n(q)` vanishes where `q` is a primitive
`n`-th root of unity. -/
theorem not_sqrtCyclotomic_dvd_one (n : ℕ+) : ¬ sqrtCyclotomic n ∣ 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (Complex.exp (2 * Real.pi * Complex.I / (n : ℕ))) two_pos
  have hp : IsPrimitiveRoot (z ^ 2) n := hz ▸ Complex.isPrimitiveRoot_exp n n.ne_zero
  have hz0 : z ≠ 0 := fun h => Complex.exp_ne_zero _ (by rw [← hz, h, zero_pow two_ne_zero])
  let E : LaurentPolynomial ℤ →+* ℂ :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 z hz0)
  have h2 : E (LaurentPolynomial.T 2) = z ^ 2 := by
    rw [LaurentPolynomial.eval₂_T]
    simp
  have hE : E (LaurentPolynomial.qCyclotomic n) = 0 := by
    have h := hp.isRoot_cyclotomic n.pos
    rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic_int n ℂ, Polynomial.eval_map] at h
    rw [LaurentPolynomial.qCyclotomic, Polynomial.aeval_def, Polynomial.hom_eval₂, h2, ← h]
    congr 1
    exact RingHom.ext_int _ _
  choose r hr using fun m : ℕ+ =>
    IsAlgClosed.exists_pow_nat_eq (E (LaurentPolynomial.qCyclotomic m)) two_pos
  let f : CyclotomicSqrtExtension →+* ℂ :=
    Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom E r) fun x hx => by
      refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ hx
      rintro _ ⟨m, rfl⟩
      simp [RingHom.mem_ker, CyclotomicSqrtExtension.rel, hr]
  have hf : f (sqrtCyclotomic n) = 0 := by
    have h : f (sqrtCyclotomic n) = r n := MvPolynomial.eval₂Hom_X' E r n
    rw [h, ← sq_eq_zero_iff, hr, hE]
  rintro ⟨c, hc⟩
  have h := congrArg f hc
  rw [map_one, map_mul, hf, zero_mul] at h
  exact one_ne_zero h

end CyclotomicSqrtExtension
