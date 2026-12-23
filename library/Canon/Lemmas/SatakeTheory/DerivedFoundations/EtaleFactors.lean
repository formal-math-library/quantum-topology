import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Etale

/-!
# The factors of a finite product of rings are étale

A projection of a finite product of rings is the localisation at an idempotent, so it is étale,
and a map into a finite product is étale when its components are.

## Main results

* `SatakeTheory.DerivedFoundations.etale_factor`, `etale_of_factors`.
-/

universe u

namespace SatakeTheory.DerivedFoundations

/-- A projection of a finite product of rings is étale. -/
theorem etale_factor {ι : Type*} {R : Type u} [CommRing R] {S : ι → Type u} [∀ i, CommRing (S i)]
    (φ : ∀ i, R →+* S i) (hφ : Function.Bijective fun r i ↦ φ i r) (i : ι) : (φ i).Etale := by
  classical
  obtain ⟨e, he, he'⟩ := RingHom.exists_apply_eq_one φ hφ i
  let := (φ i).toAlgebra
  have ha : ∀ x, algebraMap R (S i) x = φ i x := fun _ ↦ rfl
  have : IsLocalization.Away e (S i) := IsLocalization.away_of_isIdempotentElem_of_mul
    (hφ.1 (funext fun j ↦ by obtain rfl | hj := eq_or_ne j i <;> simp [*]))
    (fun x y ↦ ⟨fun h ↦ hφ.1 (funext fun j ↦ by
        obtain rfl | hj := eq_or_ne j i
        · simpa [he, ha] using h
        · simp [he' j hj]), fun h ↦ by
      simpa [he, ha] using congrArg (φ i) h⟩)
    (RingHom.surjective_of_bijective_pi φ hφ i)
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway e)

/-- A map into a finite product of rings is étale when its components are. -/
theorem etale_of_factors {ι : Type} [Finite ι] {R : Type u} [CommRing R] {S : ι → Type u}
    [∀ i, CommRing (S i)] {ψ : R →+* ∀ i, S i} (h : ∀ i, ((Pi.evalRingHom S i).comp ψ).Etale) :
    ψ.Etale := by
  have := Fintype.ofFinite ι
  let := fun i ↦ ((Pi.evalRingHom S i).comp ψ).toAlgebra
  have : ∀ i, Algebra.Etale R (S i) := h
  exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale R (∀ i, S i))

end SatakeTheory.DerivedFoundations
