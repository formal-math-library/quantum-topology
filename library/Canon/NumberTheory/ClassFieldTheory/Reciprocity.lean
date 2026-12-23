import Canon.NumberTheory.ClassFieldTheory.Reciprocity.MaximalAbelianExtension
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.RamificationInertia.Ramification

noncomputable section

open NumberField IsDedekindDomain

namespace NumberField

variable (E : Type*) [Field E] [NumberField E]

/-- A global reciprocity (Artin) map for the number field `E`, arithmetic normalisation: a
continuous surjective homomorphism `rec_E` from the idèles `𝔸_E^×` to `Gal(E^ab/E)`
(`E^ab` inside `AlgebraicClosure E`) that is trivial on the principal idèles `E^×` and satisfies
the Frobenius law: for a finite normal `L / E` inside `E^ab`, a finite place `v` of `E`, and an
idèle `α` equal to `1` at every infinite place and every finite place `w ≠ v` and a uniformiser at
`v`, the restriction of `rec_E(α)` to `L` acts as the arithmetic Frobenius at each prime `P` of
`𝓞 L` over `v` unramified over `E`: `rec_E(α) x ≡ x ^ N(v) (mod P)` for `x ∈ 𝓞 L`. These laws
transcribe Milne CFT, Summary V.5.10 (catalogue nt-thm-artin-reciprocity-law-4); by that theorem
such a map exists and is unique, and `art_E` is defined from it.
See more: milne-intro-shimura-varieties, p. 107, formula (59).
See more: clay-harmonic-analysis-trace-formula, equation (51), p. 341.
See more: clay-harmonic-analysis-trace-formula, equation (51), p. 341.
Catalogue: nt-not-langlands-normalisation-art-e-of-the-artin-reciprocity-map. -/
structure ArtinReciprocityMap where
  /-- The reciprocity map `rec_E : 𝔸_E^× → Gal(E^ab/E)`. -/
  reciprocity : (AdeleRing (𝓞 E) E)ˣ →* Gal(↥(maximalAbelianExtension E (AlgebraicClosure E))/E)
  /-- `rec_E` is continuous (idèle topology, Krull topology). -/
  continuous_reciprocity : Continuous reciprocity
  /-- `rec_E` is surjective. -/
  surjective_reciprocity : Function.Surjective reciprocity
  /-- `rec_E` is trivial on the principal idèles `E^×`. -/
  reciprocity_principal : ∀ x : Eˣ,
    reciprocity (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom x) = 1
  /-- Frobenius law: a uniformiser at `v` (and `1` elsewhere) acts on `L` as the arithmetic
  Frobenius at every prime of `𝓞 L` over `v` unramified over `E`. -/
  reciprocity_uniformizer :
    ∀ (L : IntermediateField E ↥(maximalAbelianExtension E (AlgebraicClosure E)))
      [FiniteDimensional E L] [Normal E L] (v : HeightOneSpectrum (𝓞 E))
      (α : (AdeleRing (𝓞 E) E)ˣ),
      (α : AdeleRing (𝓞 E) E).1 = 1 → (∀ w, w ≠ v → (α : AdeleRing (𝓞 E) E).2 w = 1) →
      Valued.v ((α : AdeleRing (𝓞 E) E).2 v) = WithZero.exp (-1 : ℤ) →
      ∀ (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver v.asIdeal → P.ramificationIdx (𝓞 E) = 1 →
      ∀ x : 𝓞 L, ∃ y ∈ P,
        (reciprocity α).restrictNormal L (x : L) = (x : L) ^ Nat.card (𝓞 E ⧸ v.asIdeal) + (y : L)

namespace ArtinReciprocityMap

variable {E}

/-- Langlands' normalisation `art_E` of the Artin reciprocity map: the reciprocal of the
reciprocity map, `art_E(α) = rec_E(α)⁻¹` for `α ∈ 𝔸_E^×`. It sends a uniformiser at an unramified
prime to the geometric Frobenius; for `E = ℚ` it is the inverse of the cyclotomic character
`χ : Gal(ℚ^ab/ℚ) → Ẑ^×` composed with `Ẑ^× ⊆ 𝔸_ℚ^×`.
See more: milne-intro-shimura-varieties, p. 107, formula (59).
See more: clay-harmonic-analysis-trace-formula, equation (51), p. 341.
See more: clay-harmonic-analysis-trace-formula, equation (51), p. 341.
Catalogue: nt-not-langlands-normalisation-art-e-of-the-artin-reciprocity-map. -/
def art (r : ArtinReciprocityMap E) :
    (AdeleRing (𝓞 E) E)ˣ →* Gal(↥(maximalAbelianExtension E (AlgebraicClosure E))/E) :=
  r.reciprocity.comp invMonoidHom

end ArtinReciprocityMap

end NumberField

end
