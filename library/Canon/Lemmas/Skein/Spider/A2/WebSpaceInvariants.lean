/-
The web spaces of the A2 spider are the spaces of invariants.
-/
import Canon.Lemmas.Skein.Spider.A2.Uniqueness

/-!
# Web spaces and invariants

Every interpretation of the A2 spider identifies the web space of a word with the invariants of the
tensor product of the word.

## Main results

* `Skein.A2.SpiderFunctor.bijective_invariant`.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.A2

variable {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- **Webs are invariants**: an interpretation of the A2 spider identifies the web space of `s` with
the invariants of `V_s`. -/
theorem SpiderFunctor.bijective_invariant (Φ : SpiderFunctor q) (s : List signature.Colour) :
    Function.Bijective fun u : 𝟙_ (Spider q) ⟶ ⟨s⟩ => Φ.invariant u := by
  obtain ⟨_, _⟩ := Φ.full_and_faithful
  exact ((Functor.Monoidal.εIso Φ.functor).symm.homCongr
    (PlanarWebCategory.wordIso Φ.functor Φ.strandIso s)).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful Φ.functor).map_bijective (⟨[]⟩ : Spider q) ⟨s⟩)

end Skein.A2
