import Canon.NumberTheory.ClassFieldTheory.Reciprocity
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Algebraic.Integral

noncomputable section

open NumberField IsDedekindDomain

namespace NumberField.ArtinReciprocityMap

variable {E : Type*} [Field E] [NumberField E]

/-- Characterisation (the defining formula (59)): `art_E(α) = rec_E(α)⁻¹`.
Catalogue: nt-not-langlands-normalisation-art-e-of-the-artin-reciprocity-map. -/
theorem art_apply (r : ArtinReciprocityMap E) (α : (AdeleRing (𝓞 E) E)ˣ) :
    r.art α = (r.reciprocity α)⁻¹ :=
  map_inv r.reciprocity α

/-- Characterisation (Langlands normalisation): `art_E` sends a uniformiser at `v` (and `1`
elsewhere) to the inverse of the arithmetic Frobenius, i.e. `art_E(α)⁻¹` acts on `L` by
`x ↦ x ^ N(v)` modulo every prime of `𝓞 L` over `v` unramified over `E`.
Catalogue: nt-not-langlands-normalisation-art-e-of-the-artin-reciprocity-map. -/
theorem art_uniformizer_inv (r : ArtinReciprocityMap E)
    (L : IntermediateField E ↥(maximalAbelianExtension E (AlgebraicClosure E)))
    [FiniteDimensional E L] [Normal E L] (v : HeightOneSpectrum (𝓞 E))
    (α : (AdeleRing (𝓞 E) E)ˣ) (hinf : (α : AdeleRing (𝓞 E) E).1 = 1)
    (hw : ∀ w, w ≠ v → (α : AdeleRing (𝓞 E) E).2 w = 1)
    (hv : Valued.v ((α : AdeleRing (𝓞 E) E).2 v) = WithZero.exp (-1 : ℤ))
    (P : Ideal (𝓞 L)) (hP : P.IsPrime) (hPv : P.LiesOver v.asIdeal)
    (he : P.ramificationIdx (𝓞 E) = 1) (x : 𝓞 L) :
    ∃ y ∈ P, ((r.art α)⁻¹).restrictNormal L (x : L) =
      (x : L) ^ Nat.card (𝓞 E ⧸ v.asIdeal) + (y : L) := by
  rw [art_apply, inv_inv]
  exact r.reciprocity_uniformizer L v α hinf hw hv P hP hPv he x

/-- Characterisation: `art_E` is trivial on the principal idèles `E^×`, so it factors through the
idèle class group.
Catalogue: nt-not-langlands-normalisation-art-e-of-the-artin-reciprocity-map. -/
theorem art_principal (r : ArtinReciprocityMap E) (x : Eˣ) :
    r.art (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom x) = 1 := by
  rw [art_apply, r.reciprocity_principal, inv_one]

/-- Characterisation: `art_E` is continuous and surjective, like `rec_E`.
Catalogue: nt-not-langlands-normalisation-art-e-of-the-artin-reciprocity-map. -/
theorem art_continuous_surjective (r : ArtinReciprocityMap E) :
    Continuous r.art ∧ Function.Surjective r.art := by
  refine ⟨?_, fun g => ?_⟩
  · have : (r.art : (AdeleRing (𝓞 E) E)ˣ → _) = fun α => (r.reciprocity α)⁻¹ :=
      funext (art_apply r)
    rw [this]
    exact r.continuous_reciprocity.inv
  · obtain ⟨α, hα⟩ := r.surjective_reciprocity g⁻¹
    exact ⟨α, by rw [art_apply, hα, inv_inv]⟩

/-- Test (`art_ℚ(χ(σ)) = σ`, with the cyclotomic character `χ` replaced by its defining property
`ζ^σ = ζ^{χ(σ)}`), stated and not proved: for a finite unit idèle `α` of `ℚ` (component `1` at
`∞`, a unit at every finite place) congruent to `a ∈ ℤ` modulo `N` at every finite place, `art_ℚ(α)`
acts on each primitive `N`-th root of unity `ζ ∈ ℚ^ab` as `ζ ↦ ζ ^ a`. The proof needs
principal-idèle triviality, the Frobenius law at primes `ℓ ∤ N` (with the ramification and
residue-field computations in `ℚ(ζ_N)`), continuity to kill the real component and to pass from
uniformisers to arbitrary units (Dirichlet's theorem on primes in progressions).
Catalogue: nt-not-langlands-normalisation-art-e-of-the-artin-reciprocity-map. -/
def ArtRatApplyPrimitiveRoot : Prop :=
  ∀ (r : ArtinReciprocityMap ℚ) (α : (AdeleRing (𝓞 ℚ) ℚ)ˣ),
    (α : AdeleRing (𝓞 ℚ) ℚ).1 = 1 →
    (∀ v : HeightOneSpectrum (𝓞 ℚ), Valued.v ((α : AdeleRing (𝓞 ℚ) ℚ).2 v) = 1) →
    ∀ (N : ℕ) [NeZero N] (a : ℤ),
    (∀ v : HeightOneSpectrum (𝓞 ℚ),
      Valued.v ((α : AdeleRing (𝓞 ℚ) ℚ).2 v - (a : v.adicCompletion ℚ)) ≤
        Valued.v ((N : v.adicCompletion ℚ))) →
    ∀ ζ : ↥(maximalAbelianExtension ℚ (AlgebraicClosure ℚ)), IsPrimitiveRoot ζ N →
    r.art α ζ = ζ ^ a

end NumberField.ArtinReciprocityMap

end
