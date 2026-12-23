import Canon.DerivedGeometry.SchemePoints
import Canon.DerivedGeometry.ZariskiTopology
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardModel

/-!
# Zariski covers as faithfully flat étale maps

Elements generating the unit ideal of `H₀(A)` give a map `A → E` that is faithfully flat and
étale on `H₀`, with `H₀(E)` the product of the localisations: descent along étale maps includes
descent along Zariski covers.

## Main results

* `PrimeSpectrum.comap_pi_away_surjective`, `Module.FaithfullyFlat.pi_away`: the product of the
  localisations is faithfully flat.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SatakeTheory.RankOne

/-- The primes of the localisations at generators of the unit ideal cover the primes. -/
theorem PrimeSpectrum.comap_pi_away_surjective {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤) :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap R (∀ i, Localization.Away (f i)))) := fun p ↦ by
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
    by_contra h
    push Not at h
    exact p.isPrime.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h)))
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (f i)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f i)) (f i)]
    exact hi
  obtain ⟨q, rfl⟩ := hp
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i ↦ Localization.Away (f i)) i) q,
    PrimeSpectrum.ext rfl⟩

/-- The product of the localisations at generators of the unit ideal is faithfully flat. -/
theorem Module.FaithfullyFlat.pi_away {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤) :
    Module.FaithfullyFlat R (∀ i, Localization.Away (f i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Module.Flat R (∀ i, Localization.Away (f i)) :=
    Module.Flat.of_linearEquiv DFinsupp.linearEquivFunOnFintype.symm
  exact .of_comap_surjective (PrimeSpectrum.comap_pi_away_surjective f hf)

end SatakeTheory.RankOne
