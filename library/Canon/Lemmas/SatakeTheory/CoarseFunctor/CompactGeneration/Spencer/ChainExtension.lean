import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Bounded chain complexes of finite projective modules as cochain complexes

A chain complex of modules in natural degrees gives a cochain complex in degrees at most zero. If
its terms are finite projective, so are those of the cochain complex, and bounds are kept.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.finite_extend`,
  `SatakeTheory.CoarseFunctor.Spencer.projective_extend`,
  `SatakeTheory.CoarseFunctor.Spencer.isStrictlyGE_extend`
-/

universe u

open CategoryTheory Limits ComplexShape

namespace SatakeTheory.CoarseFunctor.Spencer

variable {S : Type u} [Ring S] (X : ChainComplex (ModuleCat.{u} S) ℕ)

/-- Finite terms stay finite. -/
instance finite_extend [∀ p, Module.Finite S (X.X p)] (i : ℤ) :
    Module.Finite S ((X.extend embeddingDownNat).X i) := by
  rcases lt_or_ge 0 i with hi | hi
  · have := ModuleCat.subsingleton_of_isZero (CochainComplex.isZero_of_isStrictlyLE
      (X.extend embeddingDownNat) 0 i hi)
    infer_instance
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -p := ⟨(-i).toNat, by omega⟩
    exact Module.Finite.equiv (X.extendXIso embeddingDownNat rfl).symm.toLinearEquiv

/-- Projective terms stay projective. -/
instance projective_extend [∀ p, Projective (X.X p)] (i : ℤ) :
    Module.Projective S ((X.extend embeddingDownNat).X i) := by
  rcases lt_or_ge 0 i with hi | hi
  · have := ModuleCat.subsingleton_of_isZero (CochainComplex.isZero_of_isStrictlyLE
      (X.extend embeddingDownNat) 0 i hi)
    infer_instance
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -p := ⟨(-i).toNat, by omega⟩
    have : Module.Projective S (X.X p) := (IsProjective.iff_projective _).2 inferInstance
    exact Module.Projective.of_equiv (X.extendXIso embeddingDownNat rfl).symm.toLinearEquiv

variable {X}

/-- Bounds are kept. -/
theorem isStrictlyGE_extend {r : ℕ} (hr : ∀ p, r < p → IsZero (X.X p)) :
    CochainComplex.IsStrictlyGE (X.extend embeddingDownNat) (-r) := by
  refine (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => ?_
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -p := ⟨(-i).toNat, by omega⟩
  exact (hr p (by omega)).of_iso (X.extendXIso embeddingDownNat rfl)

end SatakeTheory.CoarseFunctor.Spencer
