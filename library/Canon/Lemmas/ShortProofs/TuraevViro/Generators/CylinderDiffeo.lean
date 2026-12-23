/-
The values of the associator, the braiding and the twist of the circle are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.CylinderCells
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.CoherenceDiffeo

/-!
# The three generators are classes of diffeomorphisms

For the data of the circle the values of the generators `α`, `β` and `θ` are classes of mapping
cylinders of diffeomorphisms; hence so are the values of all paragraphs in these generators.

## Main results

* `ShortProofs.TuraevViroExtended.isDiffeoClass_cylinderCell`.
-/

open CategoryTheory Bicategory BordismB BordismPresentation BordismPresentation.Model
open ShortProofs.TuraevViroExtended.Pieces

namespace ShortProofs.TuraevViroExtended

/-- The value of the associator, of the braiding or of the twist for the data of the circle is the
class of a diffeomorphism. -/
theorem isDiffeoClass_cylinderCell {I : BuildInput} (hI : I.IsCircleInput)
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    (c : CylinderCell f g) : IsDiffeoClass (dataHom₂ I.data c.1) := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, ⟨τ, τ', ⟨ψ, hψ, -⟩, -⟩, -, -, hβ, hθ⟩ := hI.circleCells
  obtain ⟨f', c', ψ', -, hψ', -⟩ := hβ
  obtain ⟨ψ'', hψ'', -⟩ := hθ
  obtain ⟨x, hx⟩ := c
  cases hx with
  | alpha => exact IsDiffeoClass.of_isMappingCylinder hψ
  | beta => exact IsDiffeoClass.of_isMappingCylinder hψ'
  | theta => exact IsDiffeoClass.of_isMappingCylinder hψ''

end ShortProofs.TuraevViroExtended
