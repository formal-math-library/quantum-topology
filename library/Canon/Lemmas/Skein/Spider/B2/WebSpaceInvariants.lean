/-
The web spaces of the B2 spider are the spaces of invariants.
-/
import Canon.Lemmas.Skein.Spider.B2.SpiderMorphism
import Canon.Lemmas.Skein.Spider.B2.Uniqueness

/-!
# Web spaces and invariants

Every interpretation of the B2 spider identifies the web space of a word with the invariants of the
tensor product of the word.

## Main results

* `Skein.B2.SpiderFunctor.exists_webSpace_equiv`.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.B2

variable {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- **Webs are invariants.**  An interpretation of the B2 spider identifies the web space of `s`
with the invariants of `V(s)`: a linear isomorphism takes each web to its invariant tensor. -/
theorem SpiderFunctor.exists_webSpace_equiv (Φ : SpiderFunctor q) (s : List signature.Colour) :
    ∃ T : (𝟙_ (Spider q) ⟶ ⟨s⟩) ≃ₗ[K] (𝟙_ _ ⟶ tensorWord (strandRep q) s),
      ∀ w : extendedSignature.WebClass [] s, T (expandClass q w) = Φ.invariant w := by
  obtain ⟨_, _⟩ := Φ.full_and_faithful
  refine ⟨LinearEquiv.ofBijective
    { toFun := PlanarWebCategory.tensorOf Φ.functor Φ.strandIso (s := s)
      map_add' := fun u v => by simp [PlanarWebCategory.tensorOf, Φ.functor.map_add]
      map_smul' := fun r u => by simp [PlanarWebCategory.tensorOf, Φ.functor.map_smul] }
    (((Functor.Monoidal.εIso Φ.functor).symm.homCongr
      (PlanarWebCategory.wordIso Φ.functor Φ.strandIso s)).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful Φ.functor).map_bijective _ _)), fun _ => rfl⟩

end Skein.B2
