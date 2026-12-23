import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.InjSurj

/-!
# Skew polynomial rings over a commutative ring

For a commutative ring `R` with a ring endomorphism `σ`, the skew polynomial ring `R[E; σ]`
consists of the polynomials `∑ a_i E ^ i` with the product determined by `E * a = σ a * E`.
This file builds it on the polynomials of Mathlib: `QHolonomic.Orthant.SkewPoly R σ` is a
structure with one field, a polynomial, so that coefficients and degrees are those of
`Polynomial`, and only the product is new.

## Main definitions and results

* `QHolonomic.Orthant.skewMul σ p q`: the twisted product of two polynomials.
* `QHolonomic.Orthant.SkewPoly R σ`: the ring `R[E; σ]`.
* `QHolonomic.Orthant.SkewPoly.moduleOfSemilinear ε hε`: an `R`-module `N` with an additive map
  `ε` such that `ε (c • u) = σ c • ε u` is a module over `R[E; σ]`, where `E` acts by `ε`.
* `QHolonomic.Orthant.SkewPoly.map f hf`: the ring homomorphism `R[E; σ] → R'[E; σ']` induced by
  a ring homomorphism `f` with `f ∘ σ = σ' ∘ f`.
* `QHolonomic.Orthant.SkewPoly.noZeroDivisors`: if `R` is a domain and `σ` is injective, then
  `R[E; σ]` has no zero divisors.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Polynomial

noncomputable section

namespace QHolonomic.Orthant

variable {R : Type*} [CommRing R]

/-- The twisted product of two polynomials for the endomorphism `σ` of the coefficients: the
sum of the `a_i X ^ i q^{σ ^ i}`, where `q^{σ ^ i}` is `q` with `σ ^ i` applied to its
coefficients; so `(a X ^ i) (b X ^ j) = a σ ^ i (b) X ^ (i + j)`. -/
def skewMul (σ : R →+* R) (p q : R[X]) : R[X] :=
  p.sum fun i a => C a * X ^ i * q.map (σ ^ i)

variable (σ : R →+* R)

/-- The twisted product is additive in the first factor. -/
theorem skewMul_add_left (p p' q : R[X]) :
    skewMul σ (p + p') q = skewMul σ p q + skewMul σ p' q := by
  unfold skewMul
  refine Polynomial.sum_add_index p p' _ (fun i => ?_) (fun i a b => ?_)
  · simp
  · rw [C_add, add_mul, add_mul]

/-- The twisted product is additive in the second factor. -/
theorem skewMul_add_right (p q q' : R[X]) :
    skewMul σ p (q + q') = skewMul σ p q + skewMul σ p q' := by
  unfold skewMul
  simp only [Polynomial.map_add, mul_add]
  exact Polynomial.sum_add p _ _

/-- The twisted product with zero on the left. -/
@[simp]
theorem zero_skewMul (q : R[X]) : skewMul σ 0 q = 0 := by
  simp [skewMul]

/-- The twisted product with zero on the right. -/
@[simp]
theorem skewMul_zero (p : R[X]) : skewMul σ p 0 = 0 := by
  simp [skewMul, Polynomial.sum]

/-- The twisted product of a monomial and a polynomial. -/
theorem monomial_skewMul (i : ℕ) (a : R) (q : R[X]) :
    skewMul σ (monomial i a) q = C a * X ^ i * q.map (σ ^ i) := by
  unfold skewMul
  rw [Polynomial.sum_monomial_index]
  simp

/-- The twisted product of two monomials. -/
theorem monomial_skewMul_monomial (i j : ℕ) (a b : R) :
    skewMul σ (monomial i a) (monomial j b) = monomial (i + j) (a * (σ ^ i) b) := by
  rw [monomial_skewMul, Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial (a := (σ ^ i) b),
    ← C_mul_X_pow_eq_monomial (a := a * (σ ^ i) b), C_mul, pow_add]
  ring

/-- Moving a monomial factor out of the first factor of a twisted product. -/
theorem C_mul_X_pow_mul_skewMul (a : R) (i : ℕ) (q r : R[X]) :
    skewMul σ (C a * X ^ i * q) r = C a * X ^ i * skewMul σ q (r.map (σ ^ i)) := by
  induction q using Polynomial.induction_on' with
  | add q q' hq hq' => rw [mul_add, skewMul_add_left, hq, hq', skewMul_add_left, mul_add]
  | monomial j b =>
    have h1 : C a * X ^ i * monomial j b = monomial (i + j) (a * b) := by
      rw [← C_mul_X_pow_eq_monomial (a := b), ← C_mul_X_pow_eq_monomial (a := a * b), C_mul,
        pow_add]
      ring
    rw [h1, monomial_skewMul, monomial_skewMul, Polynomial.map_map, C_mul, pow_add]
    have h2 : (σ ^ j).comp (σ ^ i) = σ ^ (i + j) := by
      rw [add_comm, pow_add]
      rfl
    rw [h2]
    ring

variable {σ} in
/-- A ring homomorphism of the coefficients that intertwines the endomorphisms respects the
twisted products. -/
theorem map_skewMul {R' : Type*} [CommRing R'] {σ' : R' →+* R'} (f : R →+* R')
    (hf : ∀ c, f (σ c) = σ' (f c)) (p q : R[X]) :
    (skewMul σ p q).map f = skewMul σ' (p.map f) (q.map f) := by
  have hpow : ∀ (i : ℕ) (c : R), f ((σ ^ i) c) = (σ' ^ i) (f c) := by
    intro i
    induction i with
    | zero => intro c; simp
    | succ i ih =>
      intro c
      rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_apply,
        RingHom.comp_apply, ih, hf]
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    rw [skewMul_add_left, Polynomial.map_add, hp, hp', Polynomial.map_add, skewMul_add_left]
  | monomial i a =>
    rw [monomial_skewMul, Polynomial.map_monomial, monomial_skewMul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_map, Polynomial.map_map]
    congr 2
    ext c
    simp only [RingHom.comp_apply, hpow]

/-- The twisted product is associative. -/
theorem skewMul_assoc (p q r : R[X]) :
    skewMul σ (skewMul σ p q) r = skewMul σ p (skewMul σ q r) := by
  have hcomm : ∀ (i : ℕ) (c : R), (σ ^ i) (σ c) = σ ((σ ^ i) c) := by
    intro i c
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← RingHom.mul_def, ← RingHom.mul_def,
      ← pow_succ, ← pow_succ']
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [skewMul_add_left, skewMul_add_left, hp, hp', skewMul_add_left]
  | monomial i a =>
    rw [monomial_skewMul, monomial_skewMul, C_mul_X_pow_mul_skewMul,
      map_skewMul (σ ^ i) (hcomm i)]

/-- The constant polynomial one is a left unit of the twisted product. -/
theorem one_skewMul (q : R[X]) : skewMul σ 1 q = q := by
  have h : (1 : R[X]) = monomial 0 1 := by simp
  rw [h, monomial_skewMul, pow_zero, pow_zero, RingHom.one_def, Polynomial.map_id]
  simp

/-- The constant polynomial one is a right unit of the twisted product. -/
theorem skewMul_one (p : R[X]) : skewMul σ p 1 = p := by
  unfold skewMul
  simp only [Polynomial.map_one, mul_one]
  exact Polynomial.sum_C_mul_X_pow_eq p

/-- The skew polynomial ring `R[E; σ]` over a commutative ring `R` with an endomorphism `σ`: a
polynomial `∑ a_i E ^ i`, with the product in which `E * a = σ a * E`. -/
@[ext]
structure SkewPoly (R : Type*) [CommRing R] (σ : R →+* R) where
  /-- The polynomial of the coefficients `a_i` of `∑ a_i E ^ i`. -/
  toPoly : R[X]

namespace SkewPoly

variable {σ}

/-- Two skew polynomials with the same coefficients are equal. -/
theorem toPoly_injective : Function.Injective (toPoly : SkewPoly R σ → R[X]) :=
  fun _ _ h => SkewPoly.ext h

/-- The zero skew polynomial, with the zero polynomial of coefficients. -/
instance : Zero (SkewPoly R σ) := ⟨⟨0⟩⟩

/-- The sum of two skew polynomials, formed coefficient by coefficient. -/
instance : Add (SkewPoly R σ) := ⟨fun p q => ⟨p.toPoly + q.toPoly⟩⟩

/-- The negative of a skew polynomial, formed coefficient by coefficient. -/
instance : Neg (SkewPoly R σ) := ⟨fun p => ⟨-p.toPoly⟩⟩

/-- The difference of two skew polynomials, formed coefficient by coefficient. -/
instance : Sub (SkewPoly R σ) := ⟨fun p q => ⟨p.toPoly - q.toPoly⟩⟩

/-- The multiple of a skew polynomial by a natural number, formed coefficient by coefficient. -/
instance : SMul ℕ (SkewPoly R σ) := ⟨fun n p => ⟨n • p.toPoly⟩⟩

/-- The multiple of a skew polynomial by an integer, formed coefficient by coefficient. -/
instance : SMul ℤ (SkewPoly R σ) := ⟨fun n p => ⟨n • p.toPoly⟩⟩

/-- The skew polynomial `1`, with the constant polynomial `1` of coefficients. -/
instance : One (SkewPoly R σ) := ⟨⟨1⟩⟩

/-- The product of two skew polynomials: the twisted product `skewMul σ` of their polynomials of
coefficients. -/
instance : Mul (SkewPoly R σ) := ⟨fun p q => ⟨skewMul σ p.toPoly q.toPoly⟩⟩

/-- The skew polynomials form an additive commutative group, that of the polynomials of their
coefficients. -/
instance : AddCommGroup (SkewPoly R σ) :=
  toPoly_injective.addCommGroup toPoly rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The coefficients of zero. -/
@[simp]
theorem toPoly_zero : (0 : SkewPoly R σ).toPoly = 0 :=
  rfl

/-- The coefficients of a sum. -/
@[simp]
theorem toPoly_add (p q : SkewPoly R σ) : (p + q).toPoly = p.toPoly + q.toPoly :=
  rfl

/-- The coefficients of a difference. -/
@[simp]
theorem toPoly_sub (p q : SkewPoly R σ) : (p - q).toPoly = p.toPoly - q.toPoly :=
  rfl

/-- The coefficients of one. -/
@[simp]
theorem toPoly_one : (1 : SkewPoly R σ).toPoly = 1 :=
  rfl

/-- The coefficients of a product are the twisted product of the coefficients. -/
theorem toPoly_mul (p q : SkewPoly R σ) : (p * q).toPoly = skewMul σ p.toPoly q.toPoly :=
  rfl

/-- The skew polynomials form a ring, with the twisted product. -/
instance : Ring (SkewPoly R σ) :=
  { (inferInstance : AddCommGroup (SkewPoly R σ)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun p q r => SkewPoly.ext (skewMul_assoc σ _ _ _)
    one_mul := fun p => SkewPoly.ext (one_skewMul σ _)
    mul_one := fun p => SkewPoly.ext (skewMul_one σ _)
    left_distrib := fun p q r => SkewPoly.ext (skewMul_add_right σ _ _ _)
    right_distrib := fun p q r => SkewPoly.ext (skewMul_add_left σ _ _ _)
    zero_mul := fun p => SkewPoly.ext (zero_skewMul σ p.toPoly)
    mul_zero := fun p => SkewPoly.ext (skewMul_zero σ p.toPoly) }

/-- The coefficients of a finite sum. -/
theorem toPoly_sum {α : Type*} (s : Finset α) (f : α → SkewPoly R σ) :
    (∑ x ∈ s, f x).toPoly = ∑ x ∈ s, (f x).toPoly := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, toPoly_add, ih]


/-- The constant skew polynomial `a`. -/
def C (σ : R →+* R) (a : R) : SkewPoly R σ :=
  ⟨Polynomial.C a⟩

/-- The variable `E` of the skew polynomial ring. -/
def X (σ : R →+* R) : SkewPoly R σ :=
  ⟨Polynomial.X⟩

/-- The coefficients of a constant. -/
@[simp]
theorem toPoly_C (a : R) : (C σ a).toPoly = Polynomial.C a :=
  rfl

/-- The coefficients of the variable. -/
@[simp]
theorem toPoly_X : (X σ).toPoly = Polynomial.X :=
  rfl

/-- The constant skew polynomial zero. -/
@[simp]
theorem C_zero : C σ (0 : R) = 0 :=
  SkewPoly.ext Polynomial.C_0

/-- The constant skew polynomial of a sum. -/
theorem C_add (a b : R) : C σ (a + b) = C σ a + C σ b :=
  SkewPoly.ext Polynomial.C_add

/-- The product of a constant and a skew polynomial multiplies the coefficients. -/
theorem toPoly_C_mul (a : R) (p : SkewPoly R σ) :
    (C σ a * p).toPoly = Polynomial.C a * p.toPoly := by
  rw [toPoly_mul, toPoly_C, ← Polynomial.monomial_zero_left, monomial_skewMul, pow_zero,
    pow_zero, RingHom.one_def, Polynomial.map_id, mul_one, Polynomial.monomial_zero_left]

/-- The constant skew polynomial of a product. -/
theorem C_mul (a b : R) : C σ (a * b) = C σ a * C σ b := by
  apply SkewPoly.ext
  rw [toPoly_C_mul, toPoly_C, toPoly_C, Polynomial.C_mul]

/-- The product of the variable and a skew polynomial: the endomorphism is applied to the
coefficients and the degrees go up by one. -/
theorem toPoly_X_mul (p : SkewPoly R σ) :
    (X σ * p).toPoly = Polynomial.X * p.toPoly.map σ := by
  rw [toPoly_mul, toPoly_X, ← Polynomial.monomial_one_one_eq_X, monomial_skewMul, pow_one,
    pow_one, Polynomial.C_1, one_mul, Polynomial.monomial_one_one_eq_X]

/-- The product of a power of the variable and a skew polynomial. -/
theorem toPoly_X_pow_mul (k : ℕ) (p : SkewPoly R σ) :
    (X σ ^ k * p).toPoly = Polynomial.X ^ k * p.toPoly.map (σ ^ k) := by
  induction k generalizing p with
  | zero => simp [RingHom.one_def]
  | succ k ih =>
    rw [pow_succ', mul_assoc, toPoly_X_mul, ih, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_map, pow_succ' Polynomial.X, mul_assoc, pow_succ' σ]
    rfl

/-- The coefficients of a power of the variable. -/
theorem toPoly_X_pow (k : ℕ) : (X σ ^ k).toPoly = Polynomial.X ^ k := by
  have h := toPoly_X_pow_mul (σ := σ) k 1
  rwa [mul_one, toPoly_one, Polynomial.map_one, mul_one] at h

/-- The coefficients of the monomial `a E ^ k`. -/
theorem toPoly_C_mul_X_pow (a : R) (k : ℕ) :
    (C σ a * X σ ^ k).toPoly = Polynomial.monomial k a := by
  rw [toPoly_C_mul, toPoly_X_pow, Polynomial.C_mul_X_pow_eq_monomial]

/-- A constant fixed by the endomorphism is central. -/
theorem C_mul_comm {a : R} (ha : σ a = a) (p : SkewPoly R σ) : C σ a * p = p * C σ a := by
  have hpow : ∀ i : ℕ, (σ ^ i) a = a := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, ha, ih]
  apply SkewPoly.ext
  rw [toPoly_C_mul, toPoly_mul, toPoly_C, skewMul]
  simp only [Polynomial.map_C, hpow]
  calc Polynomial.C a * p.toPoly
      = Polynomial.C a * p.toPoly.sum fun i b => Polynomial.C b * Polynomial.X ^ i := by
        rw [Polynomial.sum_C_mul_X_pow_eq]
    _ = p.toPoly.sum fun i b => Polynomial.C b * Polynomial.X ^ i * Polynomial.C a := by
        rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- A skew polynomial is the sum of its monomials. -/
theorem eq_sum_C_mul_X_pow (p : SkewPoly R σ) :
    p = ∑ i ∈ p.toPoly.support, C σ (p.toPoly.coeff i) * X σ ^ i := by
  apply SkewPoly.ext
  rw [toPoly_sum]
  simp only [toPoly_C_mul_X_pow]
  exact (Polynomial.sum_monomial_eq p.toPoly).symm

/-- The coefficient of the twisted product in the sum of the degrees of the factors. -/
theorem coeff_skewMul_natDegree_add (p q : R[X]) :
    (skewMul σ p q).coeff (p.natDegree + q.natDegree) =
      p.leadingCoeff * (σ ^ p.natDegree) q.leadingCoeff := by
  unfold skewMul
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ i : ℕ, i ≤ p.natDegree →
      (Polynomial.C (p.coeff i) * Polynomial.X ^ i * q.map (σ ^ i)).coeff
        (p.natDegree + q.natDegree) =
      p.coeff i * (σ ^ i) (q.coeff (p.natDegree + q.natDegree - i)) := by
    intro i hi
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos (by omega),
      Polynomial.coeff_map]
  rw [Finset.sum_eq_single p.natDegree]
  · rw [hterm _ le_rfl, Nat.add_sub_cancel_left]
    rfl
  · intro i hi hne
    have h1 : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
    have h2 : i < p.natDegree := lt_of_le_of_ne h1 hne
    have h3 : q.coeff (p.natDegree + q.natDegree - i) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hterm i h1, h3, map_zero, mul_zero]
  · intro h
    rw [Polynomial.notMem_support_iff.1 h, Polynomial.C_0, zero_mul, zero_mul,
      Polynomial.coeff_zero]

/-- Over a domain with an injective endomorphism, the skew polynomial ring has no zero
divisors. -/
theorem noZeroDivisors [IsDomain R] (hσ : Function.Injective σ) :
    NoZeroDivisors (SkewPoly R σ) := by
  refine ⟨fun {p q} h => ?_⟩
  have h1 := coeff_skewMul_natDegree_add (σ := σ) p.toPoly q.toPoly
  rw [← toPoly_mul, h, toPoly_zero, Polynomial.coeff_zero] at h1
  have hinj : Function.Injective (σ ^ p.toPoly.natDegree) := by
    rw [RingHom.coe_pow]
    exact hσ.iterate _
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact Or.inl (SkewPoly.ext (Polynomial.leadingCoeff_eq_zero.1 h2))
  · refine Or.inr (SkewPoly.ext (Polynomial.leadingCoeff_eq_zero.1 ?_))
    exact hinj (h2.trans (map_zero _).symm)

/-- The ring homomorphism of skew polynomial rings induced by a ring homomorphism of the
coefficients that intertwines the endomorphisms. -/
def map {R' : Type*} [CommRing R'] {σ' : R' →+* R'} (f : R →+* R')
    (hf : ∀ c, f (σ c) = σ' (f c)) : SkewPoly R σ →+* SkewPoly R' σ' where
  toFun p := ⟨p.toPoly.map f⟩
  map_one' := SkewPoly.ext (Polynomial.map_one f)
  map_mul' p q := SkewPoly.ext (map_skewMul f hf p.toPoly q.toPoly)
  map_zero' := SkewPoly.ext (Polynomial.map_zero f)
  map_add' _ _ := SkewPoly.ext (Polynomial.map_add f)

/-!
### The module given by a semilinear map
-/

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- The value of the operator `∑ a_i ε ^ i` at `u`, for an additive map `ε` and the polynomial
`p` of the coefficients `a_i`. -/
def act (ε : N →+ N) (p : R[X]) (u : N) : N :=
  p.sum fun i a => a • ε^[i] u

/-- The operator of a sum of polynomials. -/
theorem act_add_left (ε : N →+ N) (p q : R[X]) (u : N) :
    act ε (p + q) u = act ε p u + act ε q u := by
  unfold act
  exact Polynomial.sum_add_index p q _ (fun i => zero_smul R _) fun i a b => add_smul a b _

/-- The operator of a polynomial is additive. -/
theorem act_add_right (ε : N →+ N) (p : R[X]) (u v : N) :
    act ε p (u + v) = act ε p u + act ε p v := by
  unfold act
  simp only [Polynomial.sum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterate_map_add, smul_add]

/-- The operator of the zero polynomial. -/
@[simp]
theorem act_zero_left (ε : N →+ N) (u : N) : act ε (0 : R[X]) u = 0 := by
  simp [act]

/-- The operator of a polynomial at zero. -/
@[simp]
theorem act_zero_right (ε : N →+ N) (p : R[X]) : act ε p (0 : N) = 0 := by
  simp [act, Polynomial.sum_def, iterate_map_zero]

/-- The operator of a monomial. -/
theorem act_monomial (ε : N →+ N) (i : ℕ) (a : R) (u : N) :
    act ε (Polynomial.monomial i a) u = a • ε^[i] u := by
  unfold act
  rw [Polynomial.sum_monomial_index]
  exact zero_smul R _

/-- The iterates of a semilinear map are semilinear for the powers of the endomorphism. -/
theorem iterate_smul_of_semilinear {ε : N →+ N} (hε : ∀ (c : R) (u : N), ε (c • u) = σ c • ε u)
    (i : ℕ) (c : R) (u : N) : ε^[i] (c • u) = (σ ^ i) c • ε^[i] u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, hε, Function.iterate_succ_apply', pow_succ']
    rfl

/-- The operator of `a X ^ i q^{σ ^ i}` is `a ε ^ i` after the operator of `q`. -/
theorem act_C_mul_X_pow_mul_map {ε : N →+ N} (hε : ∀ (c : R) (u : N), ε (c • u) = σ c • ε u)
    (a : R) (i : ℕ) (q : R[X]) (u : N) :
    act ε (Polynomial.C a * Polynomial.X ^ i * q.map (σ ^ i)) u = a • ε^[i] (act ε q u) := by
  induction q using Polynomial.induction_on' with
  | add q q' hq hq' =>
    rw [Polynomial.map_add, mul_add, act_add_left, hq, hq', act_add_left, iterate_map_add,
      smul_add]
  | monomial j b =>
    have h1 : Polynomial.C a * Polynomial.X ^ i * (Polynomial.monomial j b).map (σ ^ i) =
        Polynomial.monomial (i + j) (a * (σ ^ i) b) := by
      rw [← monomial_skewMul, monomial_skewMul_monomial]
    rw [h1, act_monomial, act_monomial, iterate_smul_of_semilinear hε, mul_smul,
      Function.iterate_add_apply]

/-- The operator of a twisted product is the composition of the operators. -/
theorem act_skewMul {ε : N →+ N} (hε : ∀ (c : R) (u : N), ε (c • u) = σ c • ε u)
    (p q : R[X]) (u : N) : act ε (skewMul σ p q) u = act ε p (act ε q u) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [skewMul_add_left, act_add_left, hp, hp', act_add_left]
  | monomial i a => rw [monomial_skewMul, act_C_mul_X_pow_mul_map hε, act_monomial]

/-- An `R`-module with an additive map `ε` that is semilinear for the endomorphism `σ` of `R`,
`ε (c • u) = σ c • ε u`, is a module over the skew polynomial ring `R[E; σ]`: the skew polynomial
`∑ a_i E ^ i` acts as the operator `∑ a_i ε ^ i`. -/
@[instance_reducible]
def moduleOfSemilinear (ε : N →+ N) (hε : ∀ (c : R) (u : N), ε (c • u) = σ c • ε u) :
    Module (SkewPoly R σ) N where
  smul p u := act ε p.toPoly u
  one_smul u := by
    change act ε (1 : R[X]) u = u
    rw [← Polynomial.monomial_zero_one, act_monomial, one_smul, Function.iterate_zero, id]
  mul_smul p q u := act_skewMul hε p.toPoly q.toPoly u
  smul_zero p := act_zero_right ε p.toPoly
  smul_add p u v := act_add_right ε p.toPoly u v
  add_smul p q u := act_add_left ε p.toPoly q.toPoly u
  zero_smul u := act_zero_left ε u

/-- In a module over the skew polynomial ring in which the skew polynomials act as the operators
of an additive map, the constants act as the scalars. -/
theorem C_smul_of_act [Module (SkewPoly R σ) N] {ε : N →+ N}
    (hact : ∀ (p : SkewPoly R σ) (u : N), p • u = act ε p.toPoly u) (a : R) (u : N) :
    C σ a • u = a • u := by
  rw [hact, toPoly_C, ← Polynomial.monomial_zero_left, act_monomial, Function.iterate_zero, id]

/-- In a module over the skew polynomial ring in which the skew polynomials act as the operators
of an additive map, the powers of the variable act as the iterates of the map. -/
theorem X_pow_smul_of_act [Module (SkewPoly R σ) N] {ε : N →+ N}
    (hact : ∀ (p : SkewPoly R σ) (u : N), p • u = act ε p.toPoly u) (k : ℕ) (u : N) :
    X σ ^ k • u = ε^[k] u := by
  rw [hact, toPoly_X_pow, ← Polynomial.monomial_one_right_eq_X_pow, act_monomial, one_smul]

/-- A map `φ` that is semilinear for an endomorphism `τ` of `R` commuting with `σ`, and that
commutes with `ε`, carries the operator of `p` to the operator of `p^τ`. -/
theorem map_act {ε : N →+ N} {τ : R →+* R} {φ : N →+ N}
    (hφ : ∀ (c : R) (u : N), φ (c • u) = τ c • φ u) (hφε : ∀ u, φ (ε u) = ε (φ u))
    (p : R[X]) (u : N) : φ (act ε p u) = act ε (p.map τ) (φ u) := by
  have hit : ∀ (i : ℕ) (u : N), φ (ε^[i] u) = ε^[i] (φ u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply', hφε, ih, Function.iterate_succ_apply']
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [act_add_left, map_add, hp, hp', Polynomial.map_add, act_add_left]
  | monomial i a => rw [act_monomial, hφ, hit, Polynomial.map_monomial, act_monomial]

end SkewPoly

end QHolonomic.Orthant

end
