import Canon.Lemmas.MainEquivalence.Coefficients.CoefficientOperators
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.RingHom.Smooth

/-!
# One variable of a ring of polynomials

A ring of polynomials in `n + 1` variables is one in any of these variables over the ring of
polynomials in the others.

## Main definitions and results

* `DerivedGeometry.exists_algEquiv_succAbove`: one of the variables.
* `DerivedGeometry.weightField`: the vector field with given weights on the variables.
-/

noncomputable section

open MvPolynomial (X rename)

namespace DerivedGeometry

/-- The powers of a variable, and the derivative along it. -/
theorem exists_monomialBasis_of_algEquiv {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    (e : Polynomial S ≃ₐ[S] B) : ∃ b : Module.Basis ℕ S B, IsMonomialBasis b ∧
      b 1 = e Polynomial.X ∧ ∃ D : Derivation S B B, D (b 1) = 1 := by
  let b := (Polynomial.basisMonomials S).map e.toLinearEquiv
  have hb (i : ℕ) : b i = e (Polynomial.monomial i 1) := by simp [b]
  have h₁ : b 1 = e Polynomial.X := by rw [hb, Polynomial.monomial_one_one_eq_X]
  refine ⟨b, ⟨by simp [hb], fun m n => ?_⟩, h₁, Derivation.mk' (e.toLinearMap ∘ₗ
    (Polynomial.derivative : Polynomial S →ₗ[S] _) ∘ₗ e.symm.toLinearMap) fun x y => ?_, ?_⟩
  · rw [hb, hb, hb, ← map_mul, Polynomial.monomial_mul_monomial, one_mul]
  · simp
    ring
  · simp [h₁]

variable (k : Type*) [CommRing k] {n : ℕ} (i : Fin (n + 1))

/-- The vector field with given weights on the variables. -/
def weightField {σ : Type*} (c : σ → ℤ) :
    Derivation k (MvPolynomial σ k) (MvPolynomial σ k) :=
  MvPolynomial.mkDerivation k fun j => c j • X j

theorem weightField_X {σ : Type*} (c : σ → ℤ) (j : σ) : weightField k c (X j) = c j • X j :=
  MvPolynomial.mkDerivation_X k _ j

/-- Vector fields with given weights and changes of the variables. -/
theorem weightField_rename {σ τ : Type*} (c : τ → ℤ) (f : σ → τ) (p : MvPolynomial σ k) :
    weightField k c (rename f p) = rename f (weightField k (c ∘ f) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [weightField]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, MvPolynomial.rename_X, weightField_X,
      weightField_X]
    simp

/-- A ring of polynomials is one in one of the variables over the ring of polynomials in the
others. -/
theorem exists_algEquiv_succAbove :
    letI := (rename (R := k) i.succAbove).toAlgebra
    ∃ e : Polynomial (MvPolynomial (Fin n) k) ≃ₐ[MvPolynomial (Fin n) k]
      MvPolynomial (Fin (n + 1)) k, e Polynomial.X = X i := by
  let := (rename (R := k) i.succAbove).toAlgebra
  let t := (MvPolynomial.renameEquiv k (finSuccEquiv' i)).trans
    (MvPolynomial.optionEquivLeft k (Fin n))
  have h : t.symm.toAlgHom.comp Polynomial.CAlgHom = rename (R := k) i.succAbove :=
    MvPolynomial.algHom_ext fun j => t.symm_apply_eq.2 (by simp [t])
  exact ⟨{ t.symm with commutes' := AlgHom.congr_fun h }, t.symm_apply_eq.2 (by simp [t])⟩

/-- Rings of polynomials are smooth over those in fewer variables. -/
theorem smooth_rename_first (n : ℕ) :
    (rename (R := k) fun _ : Fin 1 => (0 : Fin (n + 1))).toRingHom.Smooth := by
  induction n with
  | zero =>
    have h : rename (R := k) (fun _ : Fin 1 => (0 : Fin (0 + 1))) = AlgHom.id k _ :=
      MvPolynomial.algHom_ext fun j => by rw [Fin.fin_one_eq_zero j]; simp
    rw [h]
    exact .of_bijective Function.bijective_id
  | succ n ih =>
    let := (rename (R := k) (Fin.last (n + 1)).succAbove).toAlgebra
    obtain ⟨e, -⟩ := exists_algEquiv_succAbove k (Fin.last (n + 1))
    have : Algebra.Smooth (MvPolynomial (Fin (n + 1)) k)
        (Polynomial (MvPolynomial (Fin (n + 1)) k)) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth (MvPolynomial (Fin (n + 1)) k) (MvPolynomial (Fin (n + 2)) k) :=
      .of_equiv e
    have h : rename (R := k) (fun _ : Fin 1 => (0 : Fin (n + 2))) =
        (rename (Fin.last (n + 1)).succAbove).comp (rename fun _ => 0) :=
      MvPolynomial.algHom_ext fun j => by simp
    rw [h]
    exact ih.comp (RingHom.smooth_algebraMap.2 this)

end DerivedGeometry

end
