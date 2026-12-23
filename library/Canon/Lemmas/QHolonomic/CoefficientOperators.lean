import Canon.Lemmas.QHolonomic.Glue
import Canon.Lemmas.QHolonomic.SubfieldRelations

/-!
# Operators of the `q`-Weyl algebra with given coefficients

A finitely supported family of coefficients `c (a, b)`, indexed by pairs of exponent vectors
with natural coordinates, gives the operator `∑ c (a, b) Q ^ a E ^ b` of the `q`-Weyl algebra.
This file relates its action on discrete functions to the recursion relations of their
extensions by zero to the lattice:

* `QHolonomic.QWeylAlgebra.ofCoeff q c`: the operator `∑ c (a, b) Q ^ a E ^ b`, which sends `f`
  to `n ↦ ∑ c (a, b) q ^ (a ⬝ n) • f (n + b)` (`QHolonomic.QWeylAlgebra.toEnd_ofCoeff`);
* `QHolonomic.latticeEval w G x c`: the sum of the `c (a, b) w ^ (a ⬝ x) G (x + b)` for a
  function `G` on the lattice and a lattice point `x`;
* `QHolonomic.toEnd_ofCoeff_eq_latticeEval`: the operator applied to a discrete function takes
  at a point `n` the value at `n` of the relation for the extension by zero of the function;
* `QHolonomic.exists_latticeEval_eq_smul_relSum`: a relation with coefficients in the fraction
  field and non-negative exponent vectors is a nonzero multiple of one with coefficients in the
  ring.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset Module

noncomputable section

namespace QHolonomic

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace QWeylAlgebra

variable {M : Type*} [AddCommMonoid M] [Module R M] {q : R}

omit [Fintype ι] in
/-- The action of a product of powers of the generators `E i` along a list of indices. -/
theorem toEnd_listProd_E_pow (l : List ι) (b : ι → ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (l.map fun i => E q i ^ b i).prod f n =
      f (n + (l.map fun i => Pi.single i (b i)).sum) := by
  induction l generalizing n with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, toEnd_E_pow_apply, ih,
      List.map_cons, List.sum_cons, add_assoc]

omit [Fintype ι] in
/-- The action of a product of powers of the generators `Q i` along a list of indices. -/
theorem toEnd_listProd_Q_pow (l : List ι) (a : ι → ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (l.map fun i => Q q i ^ a i).prod f n =
      q ^ (l.map fun i => a i * n i).sum • f n := by
  induction l generalizing f with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, toEnd_Q_pow_apply, ih,
      List.map_cons, List.sum_cons, smul_smul, ← pow_add]

/-- The monomial `Q ^ a E ^ b` of the `q`-Weyl algebra with exponent vectors `p = (a, b)`: the
product of the powers `Q i ^ a i` times the product of the powers `E i ^ b i`. -/
def monomial (q : R) (p : (ι → ℕ) × (ι → ℕ)) : QWeylAlgebra R q ι :=
  ((Finset.univ : Finset ι).toList.map fun i => Q q i ^ p.1 i).prod *
    ((Finset.univ : Finset ι).toList.map fun i => E q i ^ p.2 i).prod

/-- The monomial `Q ^ a E ^ b` sends `f` to the twisted shift `n ↦ q ^ (a ⬝ n) • f (n + b)`. -/
theorem toEnd_monomial (p : (ι → ℕ) × (ι → ℕ)) (f : (ι → ℕ) → M) :
    toEnd M q (monomial q p) f = twist q p.1 p.2 f := by
  funext n
  rw [monomial, map_mul, Module.End.mul_apply, toEnd_listProd_Q_pow, toEnd_listProd_E_pow,
    Finset.sum_map_toList, Finset.sum_map_toList, Finset.univ_sum_single]
  rfl

/-- The operator `∑ c (a, b) Q ^ a E ^ b` with the finitely supported family of coefficients
`c`. -/
def ofCoeff (q : R) : ((ι → ℕ) × (ι → ℕ) →₀ R) →ₗ[R] QWeylAlgebra R q ι :=
  Finsupp.linearCombination R (monomial q)

/-- The operator `∑ c (a, b) Q ^ a E ^ b` sends `f` to `n ↦ ∑ c (a, b) q ^ (a ⬝ n) • f (n + b)`. -/
theorem toEnd_ofCoeff (c : (ι → ℕ) × (ι → ℕ) →₀ R) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (ofCoeff q c) f n = c.sum fun p r => r • twist q p.1 p.2 f n := by
  rw [ofCoeff, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
    Finset.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, LinearMap.smul_apply, toEnd_monomial, Pi.smul_apply]

end QWeylAlgebra

variable {K : Type*} [Field K] [Algebra R K]

/-- The value at the lattice point `x` of the operator `∑ c (a, b) Q ^ a E ^ b` applied to a
function `G` on the lattice, where `Q_i` multiplies by `w ^ x i` and `E_i` shifts the `i`-th
variable: the sum of the `c (a, b) w ^ (a ⬝ x) G (x + b)`, as a linear map in the family of
coefficients `c`. -/
def latticeEval (w : Kˣ) (G : (ι → ℤ) → K) (x : ι → ℤ) : ((ι → ℕ) × (ι → ℕ) →₀ R) →ₗ[R] K :=
  Finsupp.linearCombination R fun p =>
    qchar w (fun i => (p.1 i : ℤ)) x * G (x + fun i => (p.2 i : ℤ))

omit [DecidableEq ι] in
/-- The value of an operator at a lattice point, as a sum over its coefficients. -/
theorem latticeEval_apply (w : Kˣ) (G : (ι → ℤ) → K) (x : ι → ℤ)
    (c : (ι → ℕ) × (ι → ℕ) →₀ R) :
    latticeEval w G x c = c.sum fun p r =>
      r • (qchar w (fun i => (p.1 i : ℤ)) x * G (x + fun i => (p.2 i : ℤ))) := by
  rw [latticeEval, Finsupp.linearCombination_apply]

/-- The operator `∑ c (a, b) Q ^ a E ^ b` applied to a discrete function `φ` takes at the point
`n` the value `∑ c (a, b) q ^ (a ⬝ n) φ (n + b)`: the value at `n` of the relation with
coefficients `c` for the extension by zero of `φ`. -/
theorem toEnd_ofCoeff_eq_latticeEval {q : R} {w : Kˣ} (hq : algebraMap R K q = (w : K))
    (c : (ι → ℕ) × (ι → ℕ) →₀ R) (φ : (ι → ℕ) → K) (n : ι → ℕ) :
    QWeylAlgebra.toEnd K q (QWeylAlgebra.ofCoeff q c) φ n =
      latticeEval w (zeroExtend φ) (fun i => (n i : ℤ)) c := by
  rw [QWeylAlgebra.toEnd_ofCoeff, latticeEval_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ((fun i => (n i : ℤ)) + fun i => (p.2 i : ℤ)) = fun i => (((n + p.2) i : ℕ) : ℤ) := by
    funext i
    simp
  have h2 : qchar w (fun i => (p.1 i : ℤ)) (fun i => (n i : ℤ)) = (w : K) ^ (∑ i, p.1 i * n i) := by
    rw [qchar, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    congr 2
    push_cast
    rfl
  dsimp only
  rw [h1, zeroExtend_natCast, h2, twist, Algebra.smul_def (q ^ _), map_pow, hq]

variable [IsDomain R]

omit [DecidableEq ι] in
/-- Clearing denominators: a relation with coefficients in the fraction field `K₀` of `R` and
non-negative exponent vectors is a nonzero multiple of one with coefficients in `R`. -/
theorem exists_latticeEval_eq_smul_relSum {K₀ : Type*} [Field K₀] [Algebra R K₀]
    [IsFractionRing R K₀] [Algebra K₀ K] [IsScalarTower R K₀ K] (w : Kˣ)
    (c₀ : (ι → ℤ) × (ι → ℤ) →₀ K₀) (hc₀ : ∀ p ∈ c₀.support, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∃ (d : R) (c : (ι → ℕ) × (ι → ℕ) →₀ R), d ≠ 0 ∧ ∀ (G : (ι → ℤ) → K) (x : ι → ℤ),
      latticeEval w G x c = d • relSum K₀ w G c₀ x := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (c₀.support.image c₀)
  have hr : ∀ p ∈ c₀.support, ∃ r : R, algebraMap R K₀ r = (d : R) • c₀ p := fun p hp =>
    hd (c₀ p) (Finset.mem_image_of_mem _ hp)
  choose! r hr using hr
  refine ⟨d, ∑ p ∈ c₀.support,
    Finsupp.single (fun i => (p.1 i).toNat, fun i => (p.2 i).toNat) (r p),
    nonZeroDivisors.coe_ne_zero d, fun G x => ?_⟩
  rw [map_sum, relSum_apply, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 : (fun i => (((p.1 i).toNat : ℕ) : ℤ)) = p.1 :=
    funext fun i => Int.toNat_of_nonneg ((hc₀ p hp).1 i)
  have h2 : (fun i => (((p.2 i).toNat : ℕ) : ℤ)) = p.2 :=
    funext fun i => Int.toNat_of_nonneg ((hc₀ p hp).2 i)
  rw [latticeEval, Finsupp.linearCombination_single]
  simp only [h1, h2]
  rw [← smul_assoc, ← hr p hp, algebraMap_smul]

end QHolonomic

end
