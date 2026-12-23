/-
Smooth algebras have coordinates and projective modules have bases locally.
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorEquiv
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Coordinates and bases on an open cover

* `SatakeTheory.CoarseFunctor.Presentation.exists_finset_coordinates`: a smooth algebra has a finite
  cover by principal open sets with coordinates over which a given projective module is free.
-/

universe u

open TensorProduct DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Presentation

/-- A projective module has a basis near each prime. -/
theorem exists_notMem_free {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] (p : Ideal A) [p.IsPrime] :
    ∃ g ∉ p, ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B g) →
      Module.Free B (B ⊗[A] M) := by
  have := Module.finitePresentation_of_projective A M
  have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨g, hg, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) (Localization.AtPrime p)
  refine ⟨g, hg, fun B _ _ hu ↦ ?_⟩
  let : Algebra (Localization.Away g) B := (IsLocalization.Away.lift g hu).toAlgebra
  have : IsScalarTower A (Localization.Away g) B :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq g hu a).symm
  have : Module.Free (Localization.Away g) (Localization.Away g ⊗[A] M) :=
    .of_equiv (IsLocalizedModule.isBaseChange (.powers g) (Localization.Away g)
      (LocalizedModule.mkLinearMap (.powers g) M)).equiv.symm
  exact .of_equiv (AlgebraTensorModule.cancelBaseChange A (Localization.Away g) B B M)

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- A smooth algebra has coordinates on small principal open neighbourhoods of each prime. -/
theorem exists_mul_coordinates [Algebra.Smooth k A] (p : Ideal A) [p.IsPrime] (g : A) :
    ∃ f ∉ p, ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
      [IsLocalization.Away (f * g) B], ∃ n : ℕ, Nonempty (CoordinateSystem k B (Fin n)) := by
  obtain ⟨f, hf, hcoord⟩ := exists_coordinateSystem_away (k := k) p
  refine ⟨f, hf, fun B _ _ _ _ _ ↦ ?_⟩
  let B' := Localization.Away (algebraMap A (Localization.Away f) g)
  have : IsLocalization.Away (f * g) B' := .mul' (Localization.Away f) B' f g
  obtain ⟨n, ⟨c⟩⟩ := hcoord (Localization.Away f)
  exact ⟨n, (c.localization (.powers (algebraMap A _ g)) B').nonempty_of_algEquiv
    ((IsLocalization.algEquiv (.powers (f * g)) B' B).restrictScalars k)⟩

/-- **A smooth algebra has a finite cover by principal open sets with coordinates, over which a
given projective module is free.** -/
theorem exists_finset_coordinates [Algebra.Smooth k A] (M : Type*) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ g ∈ s, ∀ (B : Type u) [CommRing B]
      [Algebra A B] [Algebra k B] [IsScalarTower k A B] [IsLocalization.Away g B],
      (∃ n : ℕ, Nonempty (CoordinateSystem k B (Fin n))) ∧ Module.Free B (B ⊗[A] M) := by
  let S : Set A := {g | ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [IsLocalization.Away g B],
    (∃ n : ℕ, Nonempty (CoordinateSystem k B (Fin n))) ∧ Module.Free B (B ⊗[A] M)}
  have hS : Ideal.span S = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hSp⟩ := Ideal.exists_le_maximal _ h
    have := hp.isPrime
    obtain ⟨g, hg, hfree⟩ := exists_notMem_free M p
    obtain ⟨f, hf, hcoord⟩ := exists_mul_coordinates (k := k) p g
    refine (hp.isPrime.mem_or_mem (hSp (Ideal.subset_span fun B _ _ _ _ _ ↦
      ⟨hcoord B, hfree B ?_⟩) : f * g ∈ p)).elim hf hg
    exact isUnit_of_mul_isUnit_right (map_mul (algebraMap A B) f g ▸
      IsLocalization.Away.algebraMap_isUnit (f * g))
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite S).1 hS
  exact ⟨s, hs', fun g hg ↦ hs hg⟩

end SatakeTheory.CoarseFunctor.Presentation
