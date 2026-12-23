import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.Truncation
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex

/-!
# Complexes with coefficients in a finite extension

Let `E` be a finite extension of the `ℓ`-adic numbers. The constructible complexes with coefficients
in `E` are the constructible complexes with coefficients in the ring of integers, after an extension
of scalars. In this category all idempotents split: every direct summand of a complex has a lattice.

## Main results

* `WebsterWilliamson.Adic.constructibleComplex_iff`: the constructible complexes in terms of their
  cohomology sheaves.
* `WebsterWilliamson.Adic.essSurj_of`: the idempotents split.
-/

open CategoryTheory DerivedCategory Limits Idempotents TensorProduct
open Supplements.WebsterWilliamson Supplements.ModuleSystem

noncomputable section

namespace WebsterWilliamson

namespace ScalarExtension

variable {R A C : Type*} [CommRing R] [IsDomain R] [Field A] [Algebra R A] [IsFractionRing R A]
  [Category* C] [Preadditive C] [Linear R C]

/-- A map after an extension of scalars to the fraction field comes from a map, up to a denominator.
-/
theorem exists_smul_eq_map {X Y : C}
    (f : (of R A C ⋙ toKaroubi _).obj X ⟶ (of R A C ⋙ toKaroubi _).obj Y) :
    ∃ (a : Aˣ) (g : X ⟶ Y), a • f = (of R A C ⋙ toKaroubi _).map g := by
  obtain ⟨⟨g, r⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
    (TensorProduct.mk R A (X ⟶ Y) 1) f.f
  exact ⟨.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r.2), g,
    Karoubi.hom_ext _ _ ((algebraMap_smul (M := A ⊗[R] (X ⟶ Y)) A (r : R) f.f).trans h)⟩

end ScalarExtension

namespace Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

theorem constructibleComplex_iff {K : Plus (ModuleSystem S F E)} : constructibleComplex S F E K ↔
    (cohomologyProperty (Supplements.WebsterWilliamson.nullModule S F E)).leftOrthogonal K ∧
      cohomologyProperty (constructibleModule S F E) K ∧ ∃ b : ℤ, K.IsLE b :=
  ⟨fun h ↦ ⟨leftOrthogonal_of_triangEnvelope h, (triangEnvelope_iff.1 h).1,
    exists_isLE_of_triangEnvelope h⟩, fun ⟨h, h', _, hb⟩ ↦ triangEnvelope_of_leftOrthogonal h h' hb⟩

variable {A : Type*} [Field A] [CharZero A] [Algebra (IntegerRing E) A]
  [IsFractionRing (IntegerRing E) A] [Algebra.IsAlgebraic (IntegerRing E) A]

theorem essSurj_of :
    (ScalarExtension.of (IntegerRing E) A (constructibleComplex S F E).FullSubcategory ⋙
      toKaroubi _).EssSurj where
  mem_essImage X := by
    have : (constructibleComplex S F E).IsClosedUnderIsomorphisms :=
      inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
    refine essImage_of_retract (P := Supplements.WebsterWilliamson.nullModule S F E)
      (Q := constructibleModule S F E) (V := torsionFreeSheaf S F E) (D := constructibleComplex S F E) (ℓ := ℓ) (k := A)
      (fun X hX ↦ ⟨(isConstructible_iff.1 hX.1).1, leftOrthogonal_of_torsionFreeSheaf hX⟩)
      (fun H hH ↦ ?_) (fun _ ↦ constructibleComplex_iff) _ ?_
      ScalarExtension.exists_smul_eq_map X.retract
    · obtain ⟨N, T, X, a, e, w, hS, hX, hN⟩ :=
        exists_torsion_subobject (isConstructible_of_topCohomology hH)
      exact ⟨N, T, X, a, e, w, hS, hX, ObjectProperty.hom_ext _ hN, fun hT ↦
        exists_torsion_resolution (isConstructible_of_topCohomology hT) hN⟩
    · intro X N hN
      let G := ScalarExtension.of (IntegerRing E) A (constructibleComplex S F E).FullSubcategory ⋙
        toKaroubi _
      have h : (ℓ ^ N : A) • 𝟙 (G.obj X) = 0 := by
        rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← G.map_id, ← G.map_nsmul, hN, G.map_zero]
      exact (IsZero.iff_id_eq_zero _).2 ((smul_eq_zero.1 h).resolve_left
        (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)))

end Adic

end WebsterWilliamson
