import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ComparedWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RepresentedDerived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RegularSections

/-!
# Hypercohomology and maps from the regular sheaf

The regular sheaf represents the global sections over the algebraic closure. So the derived functor
of the global sections is given by the maps from the regular sheaf.

## Main results

* `WebsterWilliamson.nonempty_hypercohomology_partOfWeight_iso`: the two descriptions of the parts
  of given weight.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] (ℓ : ℕ) [Fact ℓ.Prime] (j : ℤ)

instance (R : Type) [CommRing R] : (pushforward S F R).Linear R where
  map_smul _ _ := rfl

/-- **The two descriptions of the weights of hypercohomology.** The derived functor of the global
sections has the same parts of given weight as the maps from the regular sheaf. -/
theorem nonempty_hypercohomology_partOfWeight_iso (K : Type) [Field K] [Algebra ℤ_[ℓ] K]
    [CharZero K] (v : ℤ) :
    Nonempty (derivedPushforward S F ℤ_[ℓ] j ⋙ partOfWeight K (Nat.card k) v ≅
      regularWeightCohomology S F ℓ K j v) :=
  letI := HasDerivedCategory.standard (Rep.{1} ℤ_[ℓ] (Multiplicative ℤ))
  let ⟨e, he, he'⟩ := exists_shiftedHom_linearEquiv (G := pushforward S F ℤ_[ℓ])
    (e := regularSection S F ℓ) bijective_map_regularSection rfl map_valueEnd_regularSection
  nonempty_partOfWeight_iso_weightCohomology K v e he he'

end WebsterWilliamson
