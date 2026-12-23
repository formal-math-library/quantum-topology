import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ComponentInequality
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink

/-!
# The dimension of the components of a characteristic variety

The componentwise Bernstein inequality for a ground field in any universe.
-/

universe u

namespace DifferentialFrame

variable {K D : Type*} {R : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  [Field K] [CharZero K] [Algebra K R]

/-- **Componentwise Bernstein inequality** over a field in any universe. -/
theorem le_ringKrullDim_quotient [Algebra.FiniteType K R] (hΦ : Φ.IsCoordinate K)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} (hG : G.IsGood)
    {P : Ideal (MvPolynomial (Fin n) R)}
    (hP : P ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) R ⧸ P) := by
  have : Nontrivial R := by
    by_contra! h
    exact hP.1.1.ne_top (Subsingleton.elim _ _)
  have : Small.{u} K := small_of_injective (algebraMap K R).injective
  let e : Shrink.{u} K →+* K := (Shrink.ringEquiv K).toRingHom
  let : Algebra (Shrink.{u} K) R := ((algebraMap K R).comp e).toAlgebra
  have : CharZero (Shrink.{u} K) := (RingHom.charZero_iff e.injective).2 inferInstance
  have : Algebra.FiniteType (Shrink.{u} K) R := RingHom.FiniteType.comp
    (RingHom.finiteType_algebraMap.2 inferInstance)
    (RingHom.FiniteType.of_surjective e (Shrink.ringEquiv K).surjective)
  exact Φ.le_ringKrullDim_quotient_of_mem_minimalPrimes (k := Shrink.{u} K)
    ⟨fun i c => hΦ.der_algebraMap i (e c), hΦ.span_eq_top⟩ hreg hdim hG hP

end DifferentialFrame
