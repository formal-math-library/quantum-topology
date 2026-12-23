import Canon.Published3.OpenClosed.Generators
import Canon.Published3.OpenClosed.KnowledgeableFrobenius

/-!
# Planar generators are the generators of `2Cob^ext`

`OpenClosedWord.PlanarGenerators` asks for ten morphisms of the open-closed cobordism category that
are surfaces of genus zero with the boundary of the standard generators. A connected surface is
determined by its genus and its boundary, so there is exactly one such family, the official
generators `Published3.OpenClosed.generatorHom`; and the knowledgeable Frobenius object which it
gives is the official one.

## Main results

* `Published3.Links.PlanarGenerators.eq_planarGenerators`: uniqueness.
* `Published3.Links.PlanarGenerators.hom_eq_generatorHom`: the ten morphisms.
* `Published3.Links.PlanarGenerators.knowledgeable_eq`,
  `Published3.Links.PlanarGenerators.frobeniusInterval_eq`,
  `Published3.Links.PlanarGenerators.frobeniusCircle_eq`: the Frobenius objects.
-/

open CategoryTheory OpenClosedWord Published3.OpenClosed

noncomputable section

namespace Published3.Links.PlanarGenerators

/-- The morphism that planar generators give to each of the ten symbols. -/
def hom (G : PlanarGenerators) :
    ∀ g : OpenClosedGenerator, (⟨g.sourceSeq⟩ : OpenClosedWord) ⟶ ⟨g.targetSeq⟩
  | .mulClosed => G.mulC
  | .comulClosed => G.comulC
  | .unitClosed => G.oneC
  | .counitClosed => G.counitC
  | .mulOpen => G.mulA
  | .comulOpen => G.comulA
  | .unitOpen => G.oneA
  | .counitOpen => G.counitA
  | .zipper => G.ι
  | .cozipper => G.ιStar

/-- **There is only one family of planar generators.** -/
theorem eq_planarGenerators (G : PlanarGenerators) : G = planarGenerators := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := G
  obtain rfl := h₁.eq planarGenerators.isPlanar_mulA
  obtain rfl := h₂.eq planarGenerators.isPlanar_oneA
  obtain rfl := h₃.eq planarGenerators.isPlanar_comulA
  obtain rfl := h₄.eq planarGenerators.isPlanar_counitA
  obtain rfl := h₅.eq planarGenerators.isPlanar_mulC
  obtain rfl := h₆.eq planarGenerators.isPlanar_oneC
  obtain rfl := h₇.eq planarGenerators.isPlanar_comulC
  obtain rfl := h₈.eq planarGenerators.isPlanar_counitC
  obtain rfl := h₉.eq planarGenerators.isPlanar_ι
  obtain rfl := h₁₀.eq planarGenerators.isPlanar_ιStar
  rfl

/-- **Planar generators are the generators of `2Cob^ext`.** -/
theorem hom_eq_generatorHom (G : PlanarGenerators) : hom G = generatorHom := by
  rw [eq_planarGenerators G]
  funext g
  cases g <;> rfl

/-- **The knowledgeable Frobenius object** of planar generators is the official one. -/
theorem knowledgeable_eq (G : PlanarGenerators) : G.knowledgeable = knowledgeableFrobenius := by
  rw [eq_planarGenerators G]
  rfl

/-- **The Frobenius object of the interval** is that of the official knowledgeable Frobenius
object. -/
theorem frobeniusInterval_eq (G : PlanarGenerators) :
    G.frobeniusInterval = knowledgeableFrobenius.frobA := by
  rw [eq_planarGenerators G]
  rfl

/-- **The Frobenius object of the circle** is that of the official knowledgeable Frobenius
object. -/
theorem frobeniusCircle_eq (G : PlanarGenerators) :
    G.frobeniusCircle = knowledgeableFrobenius.frobC := by
  rw [eq_planarGenerators G]
  rfl

end Published3.Links.PlanarGenerators
