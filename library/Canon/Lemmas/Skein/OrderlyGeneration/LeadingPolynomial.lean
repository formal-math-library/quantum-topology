/-
Leading terms in a quantum torus: from the order of the lattice, and of monic polynomials.
-/
import Canon.Lemmas.Skein.QuantumTorusLeading
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic

/-!
# Leading terms from a partial order, and of monic polynomials

Two ways of producing leading terms in a quantum torus, in the sense of
`Skein.QuantumTorus.HasLeading`, for a degree function `ℓ` on the lattice.

* When the lattice is partially ordered and `ℓ` is strictly increasing, an element with an
  invertible coefficient at `e k` all of whose other monomials lie below `k` has the leading
  term `e k`.  This is the form in which the leading monomial of the quantum trace of a normal
  multicurve is known.
* A monic polynomial of degree `d` evaluated at an element with leading term `e a` of positive
  degree has the leading term `e (d • a)`; a linear map that reverses products commutes with
  the evaluation of polynomials.  This gives the leading term of a curve threaded by a
  Chebyshev polynomial.

## Main results

* `Skein.QuantumTorus.hasLeading_of_forall_le`: leading terms from a partial order.
* `Skein.QuantumTorus.HasLeading.add_of_mem_degreeLE`: adding an element of smaller degree.
* `Skein.QuantumTorus.HasLeading.aeval_of_monic`: leading terms of monic polynomials.
* `LinearMap.map_aeval_of_map_mul_rev`, `LinearMap.map_aeval_of_map_mul`: a linear map which
  preserves `1` and reverses, or preserves, products commutes with the evaluation of
  polynomials.
-/

open Polynomial

/-- A linear map between algebras which sends `1` to `1` and reverses products sends powers to
powers. -/
theorem LinearMap.map_pow_of_map_mul_rev {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] (T : A →ₗ[R] B) (h1 : T 1 = 1)
    (hmul : ∀ x y, T (x * y) = T y * T x) (x : A) (n : ℕ) : T (x ^ n) = T x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ n ih => rw [pow_succ, hmul, ih, pow_succ']

/-- A linear map between algebras which sends `1` to `1` and reverses products commutes with
the evaluation of polynomials. -/
theorem LinearMap.map_aeval_of_map_mul_rev {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] (T : A →ₗ[R] B) (h1 : T 1 = 1)
    (hmul : ∀ x y, T (x * y) = T y * T x) (x : A) (p : R[X]) :
    T (aeval x p) = aeval (T x) p := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, T.map_pow_of_map_mul_rev h1 hmul]

/-- A linear map between algebras which sends `1` to `1` and preserves products commutes with
the evaluation of polynomials. -/
theorem LinearMap.map_aeval_of_map_mul {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] (T : A →ₗ[R] B) (h1 : T 1 = 1)
    (hmul : ∀ x y, T (x * y) = T x * T y) (x : A) (p : R[X]) :
    T (aeval x p) = aeval (T x) p := by
  have hpow : ∀ n : ℕ, T (x ^ n) = T x ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, hpow]

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {ℓ : Λ →+ ℤ}

/-- **Leading terms from a partial order.**  Let the lattice be partially ordered and the degree
function `ℓ` strictly increasing.  An element of the quantum torus with an invertible
coefficient at `e k`, all of whose other monomials have exponents below `k`, has the leading
term `e k`. -/
theorem hasLeading_of_forall_le [PartialOrder Λ] (hℓ : StrictMono ℓ) {x : QuantumTorus R q ω}
    {k : Λ} (hu : IsUnit ((basis q ω).repr x k))
    (hle : ∀ l, (basis q ω).repr x l ≠ 0 → l ≤ k) : HasLeading ℓ x k := by
  classical
  refine ⟨(basis q ω).repr x k, hu, ?_⟩
  have himage : e q ω '' {a | ℓ a ≤ ℓ k - 1} = (basis q ω) '' {a | ℓ a ≤ ℓ k - 1} := by
    refine Set.image_congr fun a _ => ?_
    rw [basis_apply]
  rw [degreeLE, himage, Module.Basis.mem_span_image]
  intro l hl
  rw [Finset.mem_coe, Finsupp.mem_support_iff, map_sub, map_smul, repr_e, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul] at hl
  by_cases hlk : l = k
  · subst hlk
    rw [Finsupp.single_eq_same, mul_one, sub_self] at hl
    exact absurd rfl hl
  · rw [Finsupp.single_eq_of_ne hlk, mul_zero, sub_zero] at hl
    have hlt : ℓ l < ℓ k := hℓ (lt_of_le_of_ne (hle l hl) hlk)
    show ℓ l ≤ ℓ k - 1
    omega

/-- An element with leading term `e a` keeps it when an element of smaller degree is added. -/
theorem HasLeading.add_of_mem_degreeLE {x y : QuantumTorus R q ω} {a : Λ}
    (hx : HasLeading ℓ x a) (hy : y ∈ degreeLE q ω ℓ (ℓ a - 1)) : HasLeading ℓ (x + y) a := by
  obtain ⟨c, hc, hxc⟩ := hx
  refine ⟨c, hc, ?_⟩
  have h1 : x + y - c • e q ω a = (x - c • e q ω a) + y := by abel
  rw [h1]
  exact Submodule.add_mem _ hxc hy

/-- **Leading terms of monic polynomials.**  Let `y` have the leading term `e a` with `ℓ a`
positive, and let `p` be a monic polynomial of degree `d`.  Then `p (y)` has the leading term
`e (d • a)`. -/
theorem HasLeading.aeval_of_monic {y : QuantumTorus R q ω} {a : Λ} (hy : HasLeading ℓ y a)
    (ha : 0 < ℓ a) {p : R[X]} (hp : p.Monic) :
    HasLeading ℓ (aeval y p) (p.natDegree • a) := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul, add_comm]
  refine (hy.pow p.natDegree).add_of_mem_degreeLE (Submodule.sum_mem _ fun n hn => ?_)
  have hn' : n < p.natDegree := Finset.mem_range.1 hn
  refine Submodule.smul_mem _ _ (degreeLE_mono ?_ (hy.pow n).mem_degreeLE)
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : ((n : ℤ) + 1) * ℓ a ≤ (p.natDegree : ℤ) * ℓ a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn') ha.le
  linarith

end QuantumTorus

end Skein
