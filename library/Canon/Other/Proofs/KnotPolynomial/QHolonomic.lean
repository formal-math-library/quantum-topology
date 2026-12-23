import Canon.Other.Proofs.Skein.QuantumTorus
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# The q-Weyl algebra and q-holonomic functions

The q-Weyl algebra in `r` variables acts on functions of `r` natural numbers with values in a
module. A function is q-holonomic when the annihilator of it is so large that the operators of
degree at most `m` span, modulo the annihilator, a space whose dimension grows at most like
`m ^ r`.
-/

noncomputable section

open LaurentPolynomial SkewMonoidAlgebra

namespace Canon

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The ring endomorphism of polynomials in `r` variables that multiplies the `i`-th variable by
`u i`. -/
def mvPolynomialScale (u : Fin r → R) :
    MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.C (u i) * MvPolynomial.X i

lemma mvPolynomialScale_one (p : MvPolynomial (Fin r) R) :
    mvPolynomialScale (fun _ => (1 : R)) p = p := by
  simp [mvPolynomialScale, MvPolynomial.eval₂_eta]

lemma mvPolynomialScale_mul (u v : Fin r → R) (p : MvPolynomial (Fin r) R) :
    mvPolynomialScale (fun i => u i * v i) p =
      mvPolynomialScale u (mvPolynomialScale v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialScale]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [mvPolynomialScale]
    ring

instance QShift.instMulSemiringActionMvPolynomial (q : Rˣ) (r : ℕ) :
    MulSemiringAction (QShift q (Fin r → ℕ)) (MvPolynomial (Fin r) R) where
  smul g p := mvPolynomialScale (fun i => (q : R) ^ g.exp i) p
  one_smul p := by
    change mvPolynomialScale (fun i => (q : R) ^ (1 : QShift q (Fin r → ℕ)).exp i) p = p
    simp [mvPolynomialScale_one]
  mul_smul g h p := by
    change mvPolynomialScale (fun i => (q : R) ^ (g * h).exp i) p =
      mvPolynomialScale _ (mvPolynomialScale _ p)
    rw [← mvPolynomialScale_mul]
    simp [pow_add]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

lemma QShift.smul_mvPolynomial_def {q : Rˣ} (g : QShift q (Fin r → ℕ))
    (p : MvPolynomial (Fin r) R) :
    g • p = mvPolynomialScale (fun i => (q : R) ^ g.exp i) p := rfl

instance QShift.instSMulCommClassMvPolynomial (q : Rˣ) (r : ℕ) :
    SMulCommClass (QShift q (Fin r → ℕ)) R (MvPolynomial (Fin r) R) where
  smul_comm g c p := by
    simp [smul_mvPolynomial_def, MvPolynomial.smul_eq_C_mul, mvPolynomialScale]

/-- The q-Weyl algebra in `r` variables over `R`: the algebra on `Q i` and `E i` in which the
`Q`'s commute with each other, the `E`'s commute with each other, `E i * Q i = q * Q i * E i` and
`E i * Q j = Q j * E i` for `i ≠ j`. An element is a finite sum of terms `p(Q) * E ^ k` with `p` a
polynomial and `k` a multi-index of natural numbers.


-/
abbrev QWeylAlgebra (R : Type*) [CommRing R] (q : Rˣ) (r : ℕ) : Type _ :=
  SkewAlgebraUnder (MvPolynomial (Fin r) R) (QShift q (Fin r → ℕ))
    (QShift.instMulSemiringActionMvPolynomial q r)

namespace QWeylAlgebra

variable (q : Rˣ)

/-- The element `p(Q) * E ^ k` of the q-Weyl algebra. -/
def term (p : MvPolynomial (Fin r) R) (k : Fin r → ℕ) : QWeylAlgebra R q r :=
  single (QShift.of q k) p

/-- The monomial `Q ^ a * E ^ b` of the q-Weyl algebra. -/
def monomial (a b : Fin r → ℕ) : QWeylAlgebra R q r :=
  term q (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1) b

/-- The multiplication operator `Q i`. -/
def Q (i : Fin r) : QWeylAlgebra R q r := term q (MvPolynomial.X i) 0

/-- The shift operator `E i`. -/
def E (i : Fin r) : QWeylAlgebra R q r := term q 1 (Pi.single i 1)

lemma term_mul_term (p p' : MvPolynomial (Fin r) R) (k l : Fin r → ℕ) :
    term q p k * term q p' l =
      term q (p * mvPolynomialScale (fun i => (q : R) ^ k i) p') (k + l) := by
  rw [term, term, single_mul_single]
  rfl

lemma E_mul_Q (i : Fin r) : E q i * Q q i = (q : R) • (Q q i * E q i) := by
  simp only [E, Q, term_mul_term]
  simp [mvPolynomialScale, term, smul_single, MvPolynomial.smul_eq_C_mul]

lemma E_mul_Q_of_ne {i j : Fin r} (h : i ≠ j) : E q i * Q q j = Q q j * E q i := by
  simp [E, Q, term_mul_term, mvPolynomialScale, h.symm]

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Multiplication of a function by the values `p(q ^ n)` of a polynomial `p`. -/
def mulOperator (q : Rˣ) :
    MvPolynomial (Fin r) R →+* Module.End R ((Fin r → ℕ) → V) where
  toFun p := LinearMap.pi fun n =>
    MvPolynomial.eval (fun i => (q : R) ^ n i) p • LinearMap.proj n
  map_one' := by ext f n; simp
  map_mul' p p' := by ext f n; simp [mul_smul]
  map_zero' := by ext f n; simp
  map_add' p p' := by ext f n; simp [add_smul]

/-- The shift of a function `f` to `n ↦ f (n + k)`. -/
def shiftOperator : QShift q (Fin r → ℕ) →* Module.End R ((Fin r → ℕ) → V) where
  toFun g := LinearMap.funLeft R V fun n => n + g.exp
  map_one' := by ext f n; simp [LinearMap.funLeft]
  map_mul' g h := by ext f n; simp [LinearMap.funLeft, add_assoc]

lemma eval_mvPolynomialScale (n k : Fin r → ℕ) (p : MvPolynomial (Fin r) R) :
    MvPolynomial.eval (fun i => (q : R) ^ n i) (mvPolynomialScale (fun i => (q : R) ^ k i) p) =
      MvPolynomial.eval (fun i => (q : R) ^ (n + k) i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialScale]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [mvPolynomialScale, pow_add]
    ring

/-- The action of the q-Weyl algebra on functions of `r` natural numbers with values in a module:
`(Q i f) n = q ^ (n i) • f n` and `(E i f) n = f (n + e_i)`.

-/
def act : QWeylAlgebra R q r →+* Module.End R ((Fin r → ℕ) → V) :=
  liftNCRingHom (mulOperator q) (shiftOperator q) fun {x g} => by
    ext f n
    simp [mulOperator, shiftOperator, LinearMap.funLeft, QShift.smul_mvPolynomial_def,
      eval_mvPolynomialScale]

lemma act_term (p : MvPolynomial (Fin r) R) (k : Fin r → ℕ) (f : (Fin r → ℕ) → V)
    (n : Fin r → ℕ) :
    act q (term q p k) f n =
      MvPolynomial.eval (fun i => (q : R) ^ n i) p • f (n + k) := by
  change liftNC ((mulOperator q : MvPolynomial (Fin r) R →+* Module.End R ((Fin r → ℕ) → V)) :
    MvPolynomial (Fin r) R →+ Module.End R ((Fin r → ℕ) → V)) (shiftOperator q)
    (single (QShift.of q k) p) f n = _
  rw [liftNC_single]
  rfl

/-- The operators of total degree at most `m` in the `Q`'s and `E`'s.

-/
def filtration (r m : ℕ) : Submodule R (QWeylAlgebra R q r) :=
  Submodule.span R {P | ∃ a b : Fin r → ℕ, ∑ i, a i + ∑ i, b i ≤ m ∧ P = monomial q a b}

end QWeylAlgebra

/-- The recursion ideal of a function `f` of `r` natural numbers: the left ideal of the elements
of the q-Weyl algebra that annihilate `f`.

-/
def recursionIdeal (q : Rˣ) {V : Type*} [AddCommGroup V] [Module R V]
    (f : (Fin r → ℕ) → V) : Ideal (QWeylAlgebra R q r) where
  carrier := {P | QWeylAlgebra.act q P f = 0}
  zero_mem' := by simp
  add_mem' {P P'} hP hP' := by simp_all
  smul_mem' c {P} hP := by simp_all

/-- The variable `q` as a unit of `ℤ[q^±1]`. -/
def laurentVariable : ℤ[T;T⁻¹]ˣ := (isUnit_T 1).unit

/-- The dimension over `ℚ(q)` of the operators of degree at most `m` modulo those that annihilate
`f`, computed as the rank of this `ℤ[q^±1]`-module. -/
def holonomicDimension {V : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V]
    (f : (Fin r → ℕ) → V) (m : ℕ) : ℕ :=
  Module.finrank ℤ[T;T⁻¹] ↥((QWeylAlgebra.filtration laurentVariable r m).map
    ((recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]).mkQ)

/-- A function of `r` natural numbers with values in a `ℤ[q^±1]`-module is q-holonomic if the
operators of degree at most `m` in the q-Weyl algebra, taken modulo the recursion ideal, have
dimension at most a constant times `(m + 1) ^ r` for every `m`.


-/
def IsQHolonomic {V : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V]
    (f : (Fin r → ℕ) → V) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, holonomicDimension f m ≤ C * (m + 1) ^ r

/-- The polynomial `X ^ D - q` over `ℤ[q^±1]`. -/
def rootRelation (D : ℕ+) : Polynomial ℤ[T;T⁻¹] := Polynomial.X ^ (D : ℕ) - Polynomial.C (T 1)

/-- The ring `ℤ[q^(±1/D)]`: the `ℤ[q^±1]`-algebra obtained by adjoining a `D`-th root of `q`.

-/
def RootLaurent (D : ℕ+) : Type :=
  AdjoinRoot (rootRelation D)

namespace RootLaurent

variable (D : ℕ+)

instance instCommRing : CommRing (RootLaurent D) :=
  inferInstanceAs (CommRing (AdjoinRoot (rootRelation D)))

instance instAlgebra : Algebra ℤ[T;T⁻¹] (RootLaurent D) :=
  inferInstanceAs (Algebra ℤ[T;T⁻¹] (AdjoinRoot (rootRelation D)))

/-- The adjoined `D`-th root of `q`. -/
def root : RootLaurent D := AdjoinRoot.root (rootRelation D)

lemma adjoinRoot_root_pow :
    (AdjoinRoot.root (rootRelation D)) ^ (D : ℕ) = algebraMap ℤ[T;T⁻¹] _ (T 1) := by
  have h := AdjoinRoot.eval₂_root (rootRelation D)
  rwa [rootRelation, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h

lemma isUnit_root : IsUnit (AdjoinRoot.root (rootRelation D)) :=
  (isUnit_pow_iff D.ne_zero).1 (adjoinRoot_root_pow D ▸ (isUnit_T 1).map _)

/-- A Laurent polynomial in the `D`-th root of `q`, as an element of `ℤ[q^(±1/D)]`: the variable
goes to the adjoined root.

-/
def of : ℤ[T;T⁻¹] ≃+* RootLaurent D :=
  RingEquiv.ofRingHom (S := AdjoinRoot (rootRelation D))
    (eval₂ (Int.castRingHom _) (isUnit_root D).unit)
    (AdjoinRoot.lift (eval₂ LaurentPolynomial.C ((isUnit_T (1 : ℤ)).unit ^ (D : ℕ))) (T 1)
      (by simp [rootRelation, T_pow]))
    (by
      refine AdjoinRoot.ringHom_ext (IsLocalization.ringHom_ext
        (Submonoid.powers (Polynomial.X : Polynomial ℤ)) (Polynomial.ringHom_ext
          (fun c => by simp) ?_)) ?_
      · simp [algebraMap_eq_toLaurent, adjoinRoot_root_pow]
      · simp)
    (by
      refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ))
        (Polynomial.ringHom_ext (fun c => by simp) ?_)
      simp [algebraMap_eq_toLaurent])

lemma root_pow : root D ^ (D : ℕ) = algebraMap ℤ[T;T⁻¹] (RootLaurent D) (T 1) :=
  adjoinRoot_root_pow D

@[simp] lemma of_variable : of D (T 1) = root D :=
  (eval₂_T (Int.castRingHom (AdjoinRoot (rootRelation D))) (isUnit_root D).unit 1).trans
    ((congrArg Units.val (zpow_one _)).trans (IsUnit.unit_spec _))

end RootLaurent

end Canon
