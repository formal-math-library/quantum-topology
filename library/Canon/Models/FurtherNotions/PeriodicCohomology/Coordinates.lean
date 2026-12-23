/-
Coordinates of the formal group of weakly periodic singular cohomology.
-/
import Canon.Lemmas.ComplementaryLemmas.Landweber.NoCoordinate
import Canon.Models.FurtherNotions.PeriodicCohomology.Mobius

/-!
# Coordinates of the formal group of weakly periodic singular cohomology

Let `A` be weakly periodic singular cohomology with coefficients in a ring split by weights.  The
additive formal group of the line `A⁻²(pt)` has a coordinate with the additive formal group law over
every local ring, so in particular over every field.  It has a coordinate over `A⁰(pt)` only if `A`
is periodic.  So the formal group of the theory twisted by the Möbius bundle has no coordinate.

## Main results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights.hasCoordinateLaw_of_isLocalRing`.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.isPeriodic_of_hasCoordinateLaw`.
* `ComplementaryLemmas.PeriodicCohomology.not_hasCoordinateLaw_mobius`.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

namespace RingWeights

variable {R : Type} [CommRing R] (p : RingWeights R) (hp : (1 : R) ∈
    AddSubgroup.closure {a | ∃ r s, p.part (-1) r = r ∧ p.part 1 s = s ∧ r * s = a})

include hp

/-- **Coordinates over local rings.**  Over every local ring the formal group has a coordinate with
the additive formal group law. -/
theorem hasCoordinateLaw_of_isLocalRing {S : Type} [CommRing S] [IsLocalRing S]
    (φ : p.theory.coeff 0 →+* S) : HasCoordinateLaw (CommRingCat.ofHom φ)
      (Landweber.nilpotentHomFunctor (.of (p.theory.coeff 0)) (p.theory.self.coeff (-2)))
        ⟨FormalGroup.𝔾ₐ⟩ := by
  let _ := φ.toAlgebra
  have := (p.isWeaklyTwoPeriodic hp).1
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (Module.free_of_flat_of_isLocalRing (R := S)
      (P := S ⊗[p.theory.coeff 0] p.theory.self.coeff (-2)))
  exact Landweber.hasCoordinateLaw_nilpotentHomFunctor _ e

/-- **No coordinate.**  If the formal group has a coordinate over `A⁰(pt)`, then the theory is
periodic. -/
theorem isPeriodic_of_hasCoordinateLaw {F : FormalGroup.FGL (p.theory.coeff 0)}
    (h : HasCoordinateLaw (𝟙 (CommRingCat.of (p.theory.coeff 0)))
      (Landweber.nilpotentHomFunctor (.of (p.theory.coeff 0)) (p.theory.self.coeff (-2))) F) :
    p.theory.IsPeriodic :=
  have := (p.isWeaklyTwoPeriodic hp).1
  isPeriodic_of_free (p.isWeaklyTwoPeriodic hp) (Landweber.free_of_hasCoordinateLaw h)

end RingWeights

/-- The formal group of the theory twisted by the Möbius bundle has no coordinate. -/
theorem not_hasCoordinateLaw_mobius (F : FormalGroup.FGL (mobius.theory.coeff 0)) :
    ¬HasCoordinateLaw (𝟙 (CommRingCat.of (mobius.theory.coeff 0)))
      (Landweber.nilpotentHomFunctor (.of (mobius.theory.coeff 0)) (mobius.theory.self.coeff (-2)))
        F := fun h =>
  not_isPeriodic_mobius (mobius.isPeriodic_of_hasCoordinateLaw one_mem_closure_mobius h)

end ComplementaryLemmas.PeriodicCohomology
