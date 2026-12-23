/-
Étale algebras over a quotient ring lift locally.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Lifting étale algebras along quotients

Every étale algebra `S` over a quotient `A ⧸ I` lifts to an étale algebra over `A` near each of its
prime ideals.

## Main results

* `EtaleCohomology.exists_etale_algHom_quotient`
-/

universe u

open Polynomial

namespace StatementNotions.EtaleCohomology

/-- A standard étale pair over a quotient ring lifts. -/
theorem exists_standardEtalePair_lift {A : Type u} [CommRing A] (I : Ideal A)
    (P : StandardEtalePair (A ⧸ I)) : ∃ (P' : StandardEtalePair A) (n : ℕ),
      P'.f.map (Ideal.Quotient.mk I) = P.f ∧ P'.g.map (Ideal.Quotient.mk I) = P.g ^ (n + 1) := by
  have hsurj : Function.Surjective (mapRingHom (Ideal.Quotient.mk I)) :=
    map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨f, hf, -, hf'⟩ := lifts_and_natDegree_eq_and_monic (f := Ideal.Quotient.mk I) (hsurj P.f)
    P.monic_f
  obtain ⟨g, hg⟩ := hsurj P.g
  obtain ⟨p₁, p₂, n, h⟩ := P.cond
  obtain ⟨p₁, rfl⟩ := hsurj p₁
  obtain ⟨p₂, rfl⟩ := hsurj p₂
  have hcond : derivative f * (g * p₁) + f * (g * p₂) = (g * (derivative f * p₁ + f * p₂)) ^ 1 := by
    ring
  refine ⟨⟨f, hf', _, _, _, 1, hcond⟩, n, hf, ?_⟩
  change mapRingHom (Ideal.Quotient.mk I) (g * (derivative f * p₁ + f * p₂)) = _
  rw [pow_succ', ← h, map_mul, hg, map_add, map_mul, map_mul, ← hf, derivative_map]
  rfl

/-- An étale algebra over a quotient ring lifts to an étale algebra near every prime ideal. -/
theorem exists_etale_algHom_quotient {A : Type u} [CommRing A] (I : Ideal A) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra (A ⧸ I) S] [IsScalarTower A (A ⧸ I) S]
    [Algebra.Etale (A ⧸ I) S] (Q : PrimeSpectrum S) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (P : PrimeSpectrum B),
      P.comap (algebraMap A B) = Q.comap (algebraMap A S) ∧
        Nonempty (S →ₐ[A] B ⧸ I.map (algebraMap A B)) := by
  obtain ⟨r, hr, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A ⧸ I) Q.asIdeal
  obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨P', n, hf, hg⟩ := exists_standardEtalePair_lift I P.P
  have hasMap_iff {T : Type u} [CommRing T] [Algebra A T] [Algebra (A ⧸ I) T]
      [IsScalarTower A (A ⧸ I) T] (x : T) : P'.HasMap x ↔ P.P.HasMap x := by
    have h (p : A[X]) : aeval x (p.map (Ideal.Quotient.mk I)) = aeval x p :=
      aeval_map_algebraMap (A ⧸ I) x p
    rw [StandardEtalePair.HasMap, StandardEtalePair.HasMap, ← hf, h, ← h P'.g, hg, map_pow,
      isUnit_pow_succ_iff]
  have : IsScalarTower A (A ⧸ I) (Localization.Away r) := inferInstance
  let φ : P'.Ring →ₐ[A] Localization.Away r := P'.lift P.x ((hasMap_iff _).2 P.hasMap)
  let B := P'.Ring
  let : Algebra (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map).toAlgebra
  have : IsScalarTower A (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := .of_algebraMap_eq' rfl
  let x : B ⧸ I.map (algebraMap A B) := Ideal.Quotient.mk _ P'.X
  have hx : P.P.HasMap x :=
    (hasMap_iff x).1 (P'.hasMap_X.map (Ideal.Quotient.mkₐ A (I.map (algebraMap A B))))
  obtain ⟨Q', hQ'⟩ : Q ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away r))) := by
    rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
  refine ⟨B, inferInstance, inferInstance, inferInstance, Q'.comap φ.toRingHom, ?_,
    ⟨(((P.P.lift x hx).comp P.equivRing.toAlgHom).comp
      (IsScalarTower.toAlgHom (A ⧸ I) S (Localization.Away r))).restrictScalars A⟩⟩
  rw [← hQ', ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
    ← IsScalarTower.algebraMap_eq]
  exact congr_arg (PrimeSpectrum.comap · Q') φ.comp_algebraMap

end StatementNotions.EtaleCohomology
