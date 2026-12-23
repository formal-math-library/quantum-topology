import Canon.Other.Proofs.FiniteType.Wheeling.ModifiedBernoulli
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Lie algebras with an orthonormal basis over a commutative ring

A Lie algebra over a commutative ring with a finite basis that is orthonormal for an invariant
form is given by totally antisymmetric structure constants with the Jacobi identity. This is the
algebraic setting in which the wheeling theorem is proved.

## Main definitions

* `Canon.FiniteType.Weil.MetrisedConstants`: the structure constants.
* `Canon.FiniteType.Weil.MetrisedConstants.Env`: the enveloping algebra.
* `Canon.FiniteType.Weil.MetrisedConstants.sym`: symmetrisation from polynomials.
* `Canon.FiniteType.Weil.MetrisedConstants.duflo`: the operator `exp (∑ bₙ tr ((ad ∂) ^ n))`.
-/

noncomputable section

namespace Canon.FiniteType.Weil

open MvPolynomial

/-- Structure constants `f a b c = ⟨[a, b], c⟩` of a Lie algebra with an orthonormal basis `β`
for an invariant symmetric form: totally antisymmetric, with the Jacobi identity. -/
structure MetrisedConstants (R : Type*) (β : Type*) [CommRing R] [Fintype β] where
  /-- The coefficient of the basis vector `c` in the bracket of `a` and `b`. -/
  f : β → β → β → R
  swap_left : ∀ a b c, f b a c = -f a b c
  swap_right : ∀ a b c, f a c b = -f a b c
  jacobi : ∀ a b c d, ∑ x, (f a b x * f x c d + f b c x * f x a d + f c a x * f x b d) = 0

namespace MetrisedConstants

variable {R β : Type*} [CommRing R] [Fintype β] (g : MetrisedConstants R β)

/-- The structure constants carried along a ring homomorphism. -/
def map {R' : Type*} [CommRing R'] (φ : R →+* R') : MetrisedConstants R' β where
  f a b c := φ (g.f a b c)
  swap_left a b c := by rw [g.swap_left a b c, map_neg]
  swap_right a b c := by rw [g.swap_right a b c, map_neg]
  jacobi a b c d := by
    simp_rw [← map_mul, ← map_add, ← map_sum, g.jacobi, map_zero]

/-- The relations `a b = b a + [a, b]` among the generators. -/
inductive EnvRel : FreeAlgebra R β → FreeAlgebra R β → Prop
  | comm (a b : β) : EnvRel (FreeAlgebra.ι R a * FreeAlgebra.ι R b)
      (FreeAlgebra.ι R b * FreeAlgebra.ι R a + ∑ c, g.f a b c • FreeAlgebra.ι R c)

/-- The enveloping algebra. -/
abbrev Env : Type _ := RingQuot g.EnvRel

/-- The generator of the enveloping algebra at a basis vector. -/
def gen (a : β) : g.Env := RingQuot.mkAlgHom R g.EnvRel (FreeAlgebra.ι R a)

/-- The commutation relation in the enveloping algebra. -/
theorem gen_mul_gen (a b : β) : g.gen a * g.gen b = g.gen b * g.gen a + ∑ c, g.f a b c • g.gen c :=
    by
  simp only [gen, ← map_mul, ← map_smul, ← map_sum, ← map_add]
  exact RingQuot.mkAlgHom_rel R (EnvRel.comm a b)

/-- A family satisfying the commutation relations gives a map out of the enveloping algebra. -/
def envLift {A : Type*} [Ring A] [Algebra R A] (y : β → A)
    (h : ∀ a b, y a * y b = y b * y a + ∑ c, g.f a b c • y c) : g.Env →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R y, by rintro _ _ ⟨a, b⟩; simp [h a b]⟩

/-- The map out of the enveloping algebra at a generator. -/
@[simp]
theorem envLift_gen {A : Type*} [Ring A] [Algebra R A] (y : β → A)
    (h : ∀ a b, y a * y b = y b * y a + ∑ c, g.f a b c • y c) (a : β) :
    g.envLift y h (g.gen a) = y a := by
  simp [envLift, gen]

/-- The adjoint action of a basis vector on polynomials, the derivation with `b ↦ [a, b]`. -/
def act (a : β) : Derivation R (MvPolynomial β R) (MvPolynomial β R) :=
  mkDerivation R fun b => ∑ c, g.f a b c • X c

/-- The matrix of the bracket with a basis vector. -/
def ad (a : β) : Matrix β β R := Matrix.of fun c b => g.f a b c

/-- The structure constants vanish on equal first arguments. -/
theorem f_self [Algebra ℚ R] (a c : β) : g.f a a c = 0 := by
  have h : (2 : R) * g.f a a c = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.1 (g.swap_left a a c)
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  calc g.f a a c = algebraMap ℚ R (1 / 2) * 2 * g.f a a c := by rw [h2, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

variable [DecidableEq β] [Algebra ℚ R]

/-- Symmetrisation in degree `n`: `(1/n) ∑ₐ a · (symmetrisation of ∂ₐ)`; zero in other degrees. -/
def symLevel : ℕ → MvPolynomial β R →ₗ[R] g.Env
  | 0 => (lcoeff R (0 : β →₀ ℕ)).smulRight (1 : g.Env)
  | n + 1 => algebraMap ℚ R (1 / (n + 1)) •
      ∑ a, LinearMap.mulLeft R (g.gen a) ∘ₗ symLevel n ∘ₗ (pderiv a).toLinearMap

/-- The symmetrisation from polynomials to the enveloping algebra. -/
def sym : MvPolynomial β R →ₗ[R] g.Env :=
  (basisMonomials β R).constr R fun m => g.symLevel m.degree (monomial m 1)

/-- The derivative along a word. -/
def wordDeriv {n : ℕ} (w : Fin n → β) : Module.End R (MvPolynomial β R) :=
  (List.ofFn fun i => (pderiv (w i)).toLinearMap).prod

/-- The constant coefficient operator of `x ↦ tr ((ad x) ^ n)`. -/
def wheelOp (n : ℕ) : Module.End R (MvPolynomial β R) :=
  ∑ w : Fin n → β, (List.ofFn fun i => g.ad (w i)).prod.trace • wordDeriv w

/-- The operator `∑ bₙ tr ((ad ∂) ^ n)` with the modified Bernoulli numbers. -/
def wheelsLog : Module.End R (MvPolynomial β R) :=
  (basisMonomials β R).constr R fun m => ∑ n ∈ Finset.range (m.degree + 1),
    algebraMap ℚ R (modifiedBernoulli n) • g.wheelOp n (monomial m 1)

/-- The operator `exp (∑ bₙ tr ((ad ∂) ^ n))`, on each monomial a finite sum. -/
def duflo : Module.End R (MvPolynomial β R) :=
  (basisMonomials β R).constr R fun m => ∑ j ∈ Finset.range (m.degree + 1),
    algebraMap ℚ R (1 / (Nat.factorial j : ℚ)) • (g.wheelsLog ^ j) (monomial m 1)

end MetrisedConstants

end Canon.FiniteType.Weil
