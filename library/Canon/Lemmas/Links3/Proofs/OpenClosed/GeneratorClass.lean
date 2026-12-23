/-
The class of the ten generators of the open-closed cobordism category.
-/
import Canon.Lemmas.Links3.Proofs.OpenClosed.PlanarGenerators
import Canon.Lemmas.OpenClosedTFT.Transformation.Generation

/-!
# The class of the ten generators

`OpenClosedWord.PlanarGenerators.generators` lists ten morphisms of the open-closed cobordism
category one by one.  They are the morphisms of the official family of generators
`Published3.OpenClosed.generatorHom`.

## Main results

* `Published3.Links.PlanarGenerators.generators_eq`
-/

open CategoryTheory OpenClosedWord Published3.OpenClosed

namespace Published3.Links.PlanarGenerators

/-- **The class of the generators** of `2Cob^ext` consists of the morphisms of the official
family. -/
theorem generators_eq (G : PlanarGenerators) :
    G.generators = MorphismProperty.ofHoms generatorHom := by
  rw [← hom_eq_generatorHom G]
  ext X Y f
  constructor
  · have h (g : OpenClosedGenerator) : MorphismProperty.ofHoms (hom G) (hom G g) := .mk g
    rintro (_ | _)
    exacts [h .mulOpen, h .unitOpen, h .comulOpen, h .counitOpen, h .mulClosed, h .unitClosed,
      h .comulClosed, h .counitClosed, h .zipper, h .cozipper]
  · rintro ⟨g⟩
    cases g
    exacts [.mulC, .comulC, .oneC, .counitC, .mulA, .comulA, .oneA, .counitA, .zipper, .cozipper]

end Published3.Links.PlanarGenerators
