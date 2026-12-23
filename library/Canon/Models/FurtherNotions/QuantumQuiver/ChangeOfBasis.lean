/-
The action of the group GL_d on the representations of a doubled quiver, and its derivative.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Change of basis in the representations of a quiver

The group `GL_d` acts on the representations of the double of a quiver by change of basis at every
vertex, and so on functions.  The derivative of this action along a one-parameter group is the
derivation of its generator.

## Main definitions

* `FurtherNotions.changeOfBasis g X`: the representation `g • X`.
* `FurtherNotions.value X f`: the value of a function at a representation.
* `FurtherNotions.expGL B`: the exponential of a matrix.
-/

open MvPolynomial

noncomputable section

namespace FurtherNotions

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius SourceTargetQuiver

universe u v

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The action of `GL_d` on the representations of the double of `Q`: the linear map of an arrow
`s → t` goes to `g_t L g_s⁻¹`.  The matrix `X x` has its rows indexed at `s`, so it is the transpose
of this linear map. -/
def changeOfBasis (g : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ) (X : Q.MatrixFamily d ℂ) :
    Q.MatrixFamily d ℂ := fun x =>
  ((g (Q.doubledTarget x)).1 * (X x).transpose * (g (Q.doubledSource x))⁻¹.1).transpose

/-- The unit of `GL_d` acts as the identity. -/
theorem changeOfBasis_one (X : Q.MatrixFamily d ℂ) : changeOfBasis 1 X = X := by
  funext x
  simp [changeOfBasis]

/-- A product in `GL_d` acts as its second factor followed by its first. -/
theorem changeOfBasis_mul (g h : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ)
    (X : Q.MatrixFamily d ℂ) : changeOfBasis (g * h) X = changeOfBasis g (changeOfBasis h X) := by
  funext x
  simp [changeOfBasis, Matrix.mul_assoc, mul_inv_rev]

/-- The value of a function on the space of representations. -/
def value (X : Q.MatrixFamily d ℂ) : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval fun e : Q.Entry d => X e.1 e.2.1 e.2.2

/-- The value of a coordinate function at a representation is the matrix entry it names. -/
theorem value_gen (X : Q.MatrixFamily d ℂ) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    value X (QuiverCoordinateRing.gen ℂ Q d x i j) = X x i j :=
  MvPolynomial.aeval_X _ (⟨x, (i, j)⟩ : Q.Entry d)

/-- The exponential of a matrix, as an element of `GL_n`. -/
def expGL {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := NormedSpace.exp B
  inv := NormedSpace.exp (-B)
  val_inv := by rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl B)),
    add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl B)),
    neg_add_cancel, NormedSpace.exp_zero]

/-- The exponential of the zero matrix is the unit matrix. -/
theorem expGL_zero {n : ℕ} : expGL (0 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Units.ext NormedSpace.exp_zero

open scoped Matrix.Norms.Operator in
/-- The derivative at zero of an entry of `exp (t B)`. -/
theorem hasDerivAt_exp_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun t : ℂ => NormedSpace.exp (t • B) i j) (B i j) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) B 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h

/-- The derivative at zero of an entry of `exp (-t B) • X`. -/
theorem hasDerivAt_changeOfBasis (B : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ)
    (X : Q.MatrixFamily d ℂ) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    HasDerivAt (fun t : ℂ => changeOfBasis (fun v => expGL (t • B v))⁻¹ X x i j)
      (((B (Q.doubledSource x)).transpose * X x - X x * (B (Q.doubledTarget x)).transpose) i j)
      0 := by
  have h1 : ∀ a b, HasDerivAt (fun t : ℂ => NormedSpace.exp (-(t • B (Q.doubledTarget x))) a b)
      (-B (Q.doubledTarget x) a b) 0 := fun a b => by
    simpa using hasDerivAt_exp_apply (-B (Q.doubledTarget x)) a b
  have h2 := hasDerivAt_exp_apply (B (Q.doubledSource x))
  have h3 : (fun t : ℂ => changeOfBasis (fun v => expGL (t • B v))⁻¹ X x i j) = fun t : ℂ =>
      ∑ b, (∑ a, NormedSpace.exp (-(t • B (Q.doubledTarget x))) j a * X x b a) *
        NormedSpace.exp (t • B (Q.doubledSource x)) b i := by
    funext t
    rfl
  rw [h3]
  have h4 := HasDerivAt.fun_sum (u := Finset.univ) (x := (0 : ℂ)) fun b _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (h1 j a).mul_const (X x b a)).mul (h2 b i)
  refine h4.congr_deriv ?_
  simp [Matrix.mul_apply, Matrix.one_apply, Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [neg_add_eq_sub]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The derivative at zero of `t ↦ f (exp (-t B) • X)`. -/
theorem hasDerivAt_value (B : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ) (X : Q.MatrixFamily d ℂ)
    (f : QuiverCoordinateRing ℂ Q d) :
    HasDerivAt (fun t : ℂ => value (changeOfBasis (fun v => expGL (t • B v))⁻¹ X) f)
      (value X (familyDerivation B f)) 0 := by
  have h0 : changeOfBasis (fun v => expGL ((0 : ℂ) • B v))⁻¹ X = X := by
    have e : (fun v => expGL ((0 : ℂ) • B v))⁻¹ = 1 := by
      funext v
      simp [expGL_zero]
    rw [e, changeOfBasis_one]
  change HasDerivAt (fun t : ℂ => aeval (fun e : Q.Entry d =>
    changeOfBasis (fun v => expGL (t • B v))⁻¹ X e.1 e.2.1 e.2.2) (f : MvPolynomial (Q.Entry d) ℂ))
      (aeval (fun e : Q.Entry d => X e.1 e.2.1 e.2.2) (familyDerivation B f)) 0
  induction f using MvPolynomial.induction_on with
  | C a =>
    have e : familyDerivation B (C a : MvPolynomial (Q.Entry d) ℂ) = 0 :=
      Derivation.map_algebraMap _ a
    simpa [e] using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p e hp =>
    have h1 := hasDerivAt_changeOfBasis B X e.1 e.2.1 e.2.2
    have h2 := hp.mul h1
    rw [h0] at h2
    have h3 : aeval (fun e : Q.Entry d => X e.1 e.2.1 e.2.2)
          (familyDerivation B (MvPolynomial.X e)) =
        ((B (Q.doubledSource e.1)).transpose * X e.1 -
          X e.1 * (B (Q.doubledTarget e.1)).transpose) e.2.1 e.2.2 := by
      rw [familyDerivation, mkDerivation_X, bracketWith_apply]
      simp [Matrix.mul_apply, constMatrix, coordMatrix]
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h3, aeval_X]
    simp only [map_mul, aeval_X]
    refine h2.congr_deriv ?_
    ring

end FurtherNotions

end
