/-
Étale neighbourhoods of the zeros of a smooth coordinate.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Germs
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Neighbourhood
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Étale neighbourhoods of the zeros of a coordinate

Let `R` be étale over `B[X]`, so that `X` is a coordinate of `R` over `B`. The zeros of `X` in `R`
are étale over `B`, and they have a common étale neighbourhood in `R` and in the line over them.

## Main results

* `EtaleCohomology.exists_neighbourhood_polynomial`: the common neighbourhood.
* `EtaleCohomology.exists_neighbourhood_algHom`: strictly local rings over `R` are over it.
-/

universe u

open Polynomial TensorProduct

namespace StatementNotions.EtaleCohomology

attribute [local instance] Polynomial.algebra Algebra.TensorProduct.rightAlgebra

/-- Étale algebras stay étale over polynomials. -/
lemma etale_polynomial (B D : Type u) [CommRing B] [CommRing D] [Algebra B D] [Algebra.Etale B D] :
    Algebra.Etale B[X] D[X] :=
  .of_equiv (Algebra.IsPushout.equiv B B[X] D D[X])

/-- Étale algebras stay étale after base change, as algebras over the right factor. -/
lemma etale_right (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] [Algebra.Etale A B] : Algebra.Etale C (B ⊗[A] C) :=
  .of_equiv (A := C ⊗[A] B)
    { Algebra.TensorProduct.comm A C B with
      commutes' c := by simp [Algebra.TensorProduct.right_algebraMap_apply] }

/-- Let `R` be étale over `B[X]` and `D` étale over `B` and the zeros of `X` in `R`. Then an étale
neighbourhood of these zeros is one of the zeros of `X` in `D[X]`. -/
theorem exists_neighbourhood_polynomial {B R D : Type u} [CommRing B] [CommRing R] [CommRing D]
    [Algebra B[X] R] [Algebra.Etale B[X] R] [Algebra B D] [Algebra.Etale B D] (π : R →+* D)
    (hπ : ∀ p, π (algebraMap B[X] R p) = algebraMap B D (p.eval 0)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra D[X] E) (_ : Algebra R E)
      (s : E →ₐ[D[X]] D[X] ⧸ Ideal.span {(X : D[X])}),
      Algebra.Etale D[X] E ∧ Algebra.Etale R E ∧
      (∀ p : B[X], algebraMap D[X] E (p.map (algebraMap B D)) =
        algebraMap R E (algebraMap B[X] R p)) ∧
      (∀ b : E, ∃ a : D[X], algebraMap D[X] E X ∣ b - algebraMap D[X] E a) ∧
      ∀ r, s (algebraMap R E r) = Ideal.Quotient.mk _ (C (π r)) := by
  have := etale_polynomial B D
  let E₁ := D[X] ⊗[B[X]] R
  have : Algebra.Etale R E₁ := etale_right B[X] D[X] R
  let q : D →+* D[X] ⧸ Ideal.span {(X : D[X])} := (Ideal.Quotient.mk _).comp C
  have hX (p : B[X]) : Ideal.Quotient.mk (Ideal.span {(X : D[X])}) (algebraMap B[X] D[X] p) =
      q (π (algebraMap B[X] R p)) := by
    rw [hπ]
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_dvd_iff.2 ?_))
    simp [coeff_zero_eq_eval_zero, eval_map]
  obtain ⟨φ, hφ, hφ'⟩ := exists_ringHom_tensorProduct (A := B[X]) (Ideal.Quotient.mk _) (q.comp π)
    (RingHom.ext hX)
  let t : E₁ →ₐ[D[X]] D[X] ⧸ Ideal.span {(X : D[X])} := ⟨φ, hφ⟩
  obtain ⟨g, s, hs, h⟩ := exists_etale_neighbourhood_of_algHom t
  have hc (p : B[X]) : algebraMap D[X] E₁ (p.map (algebraMap B D)) =
      algebraMap R E₁ (algebraMap B[X] R p) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B[X] D[X] E₁]
    rfl
  exact ⟨Localization.Away g, inferInstance, inferInstance, inferInstance, s, .comp _ E₁ _,
    .comp R E₁ _, fun p ↦ by
      rw [IsScalarTower.algebraMap_apply D[X] E₁, hc, ← IsScalarTower.algebraMap_apply], h,
    fun r ↦ (hs _).trans (hφ' r)⟩

/-- An étale algebra has a map to a strictly local ring if it has a point over the closed point. -/
lemma exists_algHom_of_point {R E T L : Type u} [CommRing R] [CommRing E] [CommRing T] [Field L]
    [Algebra R E] [Algebra.Etale R E] [Algebra R T] [IsLocalRing T] [HasEtaleSections T]
    (φ : E →+* L) (ψ : T →+* L) [IsLocalHom ψ]
    (h : φ.comp (algebraMap R E) = ψ.comp (algebraMap R T)) : Nonempty (E →ₐ[R] T) := by
  obtain ⟨χ, hχ, hχ'⟩ := exists_ringHom_tensorProduct ψ φ h.symm
  have := RingHom.ker_isPrime χ
  have : (RingHom.ker χ).LiesOver (IsLocalRing.maximalIdeal T) := ⟨by
    ext t
    rw [Ideal.mem_comap, RingHom.mem_ker, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self_apply, hχ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← isUnit_map_iff ψ, isUnit_iff_ne_zero, not_not]⟩
  obtain ⟨σ, -⟩ := HasEtaleSections.exists_algHom_comap_eq T (T ⊗[R] E) (RingHom.ker χ)
  exact ⟨(σ.restrictScalars R).comp Algebra.TensorProduct.includeRight⟩

/-- Let `R` be étale over `B[X]`, and let `T` be a strictly local `R`-algebra in which `X` is not
invertible. Then the closed point of `T` lies on an étale neighbourhood of the zeros of `X` in `R`
that is also one in a line. -/
theorem exists_neighbourhood_algHom {B R T : Type u} [CommRing B] [CommRing R] [CommRing T]
    [Algebra B[X] R] [Algebra.Etale B[X] R] [Algebra R T] [IsLocalRing T] [HasEtaleSections T]
    (hT : algebraMap R T (algebraMap B[X] R X) ∈ IsLocalRing.maximalIdeal T) :
    ∃ (D E : Type u) (_ : CommRing D) (_ : CommRing E) (_ : Algebra B D) (_ : Algebra D[X] E)
      (_ : Algebra R E) (_ : E →ₐ[D[X]] D[X] ⧸ Ideal.span {(X : D[X])}) (_ : E →ₐ[R] T),
      Algebra.Etale D[X] E ∧
      (∀ p : B[X], algebraMap D[X] E (p.map (algebraMap B D)) =
        algebraMap R E (algebraMap B[X] R p)) ∧
      ∀ b : E, ∃ a : D[X], algebraMap D[X] E X ∣ b - algebraMap D[X] E a := by
  let : Algebra B[X] B := (evalRingHom 0).toAlgebra
  let D := B ⊗[B[X]] R
  let π : R →+* D := (Algebra.TensorProduct.includeRight : R →ₐ[B[X]] D)
  let ψ := IsLocalRing.residue T
  obtain ⟨δ, -, hδ⟩ := exists_ringHom_tensorProduct (A := B[X])
    (((ψ.comp (algebraMap R T)).comp (algebraMap B[X] R)).comp C) (ψ.comp (algebraMap R T)) (by
      refine ringHom_ext (fun b ↦ ?_) ?_
      · simp [RingHom.algebraMap_toAlgebra]
      · simpa [RingHom.algebraMap_toAlgebra] using ((IsLocalRing.residue_eq_zero_iff _).2 hT).symm)
  obtain ⟨E, _, _, _, s, _, _, h₁, h₂, h₃⟩ := exists_neighbourhood_polynomial (D := D) π fun p ↦
    (Algebra.TensorProduct.tmul_one_eq_one_tmul p).symm
  let φ : E →+* IsLocalRing.ResidueField T :=
    (Ideal.Quotient.lift _ (δ.comp (evalRingHom 0)) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
      simp).comp s.toRingHom
  obtain ⟨σ⟩ := exists_algHom_of_point (R := R) φ ψ (RingHom.ext fun r ↦ by simp [φ, h₃, π, hδ])
  exact ⟨D, E, _, _, _, _, _, s, σ, ‹_›, h₁, h₂⟩

end StatementNotions.EtaleCohomology
