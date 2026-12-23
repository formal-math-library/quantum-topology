/-
Derivations of a field acting on the coefficients of rational functions.
-/
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Derivations and transcendental extensions

A derivation of a field extends to the field of rational functions in some variables over it, by its
action on the coefficients.

## Main results

* `StatementNotions.SurfaceRelations.exists_derivation_fractionRing`: the extension.
-/

noncomputable section

open MvPolynomial TrivSqZeroExt

namespace StatementNotions.SurfaceRelations

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

/-- The ring homomorphism `p ↦ p + D(p) ε` to the dual numbers over polynomials. -/
def coefficientDual (D : Derivation k K K) :
    MvPolynomial σ K →+* TrivSqZeroExt (MvPolynomial σ K) (MvPolynomial σ K) :=
  eval₂Hom
    { toFun := fun a => inl (C a) + inr (C (D a))
      map_one' := by simp
      map_mul' := fun a b => by
        ext1
        · simp
        · simp [mul_comm, add_comm]
      map_zero' := by simp
      map_add' := fun a b => by ext1 <;> simp }
    fun i => inl (X i)

theorem fst_coefficientDual (D : Derivation k K K) (p : MvPolynomial σ K) :
    (coefficientDual D p).fst = p := by
  have h : ((fstHom K _ _ : TrivSqZeroExt (MvPolynomial σ K) (MvPolynomial σ K) →ₐ[K]
      MvPolynomial σ K) : _ →+* MvPolynomial σ K).comp (coefficientDual D) = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [coefficientDual]) fun i => by
      simp [coefficientDual]
  exact RingHom.congr_fun h p

/-- A derivation of a field acts on the coefficients of polynomials. -/
def coefficientDerivation (D : Derivation k K K) :
    Derivation k (MvPolynomial σ K) (MvPolynomial σ K) :=
  Derivation.mk'
    { toFun := fun p => (coefficientDual D p).snd
      map_add' := fun p q => by simp
      map_smul' := fun r p => by
        have h : (coefficientDual D (C (algebraMap k K r) : MvPolynomial σ K)).snd = 0 := by
          simp [coefficientDual]
        rw [← algebraMap_smul K r p, MvPolynomial.smul_eq_C_mul, map_mul, snd_mul, h,
          fst_coefficientDual]
        simp [← MvPolynomial.smul_eq_C_mul] }
    fun p q => by
      change (coefficientDual D (p * q)).snd =
        p • (coefficientDual D q).snd + q • (coefficientDual D p).snd
      rw [map_mul, snd_mul, fst_coefficientDual, fst_coefficientDual]
      simp [mul_comm]

theorem coefficientDerivation_C (D : Derivation k K K) (a : K) :
    coefficientDerivation D (C a : MvPolynomial σ K) = C (D a) := by
  change (coefficientDual D (C a : MvPolynomial σ K)).snd = _
  simp [coefficientDual]

/-- **A derivation of a field extends** to the rational functions over it. -/
theorem exists_derivation_fractionRing (D : Derivation k K K) :
    ∃ D' : Derivation k (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K)),
      ∀ a, D' (algebraMap K _ a) = algebraMap K _ (D a) := by
  refine ⟨(coefficientDerivation (σ := σ) D).fractionRing _, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K), Derivation.fractionRing_algebraMap,
    MvPolynomial.algebraMap_eq, coefficientDerivation_C, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

end StatementNotions.SurfaceRelations

end
