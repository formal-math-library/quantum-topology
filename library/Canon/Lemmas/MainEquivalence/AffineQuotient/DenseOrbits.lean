import Canon.MainEquivalence.OpenOrbit

/-!
# Functions on an open orbit

## Main result

* `MainEquivalence.IsOpenOrbit.injective_orbitMap`: functions on an integral affine scheme are
  determined by their values on an open orbit.
-/

noncomputable section

universe u

open HopfAlgebra SatakeTheory.DerivedFoundations

namespace MainEquivalence

variable {k H R P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [IsDomain R]
  [Algebra k R] [CommRing P] [HopfAlgebra k P] {c : AffineCoaction k H R} {v : R →ₐ[k] k}
  {π : H →ₐc[k] P} {I : Ideal R}

/-- **Functions on an integral scheme** are determined on an open orbit. -/
theorem IsOpenOrbit.injective_orbitMap (hv : IsOpenOrbit c v π I) (hI : I ≠ ⊥) :
    Function.Injective (orbitMap c v) := by
  obtain ⟨Q, hQ⟩ := hv.mem_range (q := ⟨⊥, Ideal.isPrime_bot⟩) fun h => hI (le_bot_iff.1 h)
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  have h : r ∈ (PrimeSpectrum.comap (orbitMap c v).toRingHom Q).asIdeal :=
    (congrArg (· ∈ Q.asIdeal) hr).mpr Q.asIdeal.zero_mem
  rwa [hQ] at h

end MainEquivalence

end
