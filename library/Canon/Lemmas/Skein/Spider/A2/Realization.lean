/-
The state sum as an interpretation of the A2 spider.
-/
import Canon.Lemmas.Skein.Spider.A2.StateFunctor
import Canon.Skein.Spider.A2Functor

/-!
# The interpretation of the A2 spider

The state-sum functor, with the modules of the ends identified with those of the signs, is an
interpretation of the spider in representations.

## Main definitions

* `Skein.A2Layers.interpretation`: the interpretation.
-/

noncomputable section

namespace Skein.A2Layers

open CategoryTheory MonoidalCategory QuantumGroup PlanarWebSignature

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The module of a colour is that of its end. -/
theorem repOf_upOf (c : A2.signature.Colour) : repOf q (upOf c) = A2.strandRep q c := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact (if_pos rfl).symm
  · exact (if_neg (by decide)).symm

/-- The quantum state sum as an interpretation of the spider. -/
def interpretation : A2.SpiderFunctor q :=
  { functor := stateFunctor q
    monoidal := StrandRealization.functorMonoidal _ _
    additive := StrandRealization.functor_additive _ _
    linear := StrandRealization.functor_linear _ _
    strandIso := fun c => colourIso q c ≪≫ eqToIso (repOf_upOf q c)
    map_vertex_ne_zero := map_vertex_ne_zero q }

end Skein.A2Layers
