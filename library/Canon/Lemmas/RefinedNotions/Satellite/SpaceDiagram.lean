/-
Diagrams of framed links in space, by the diagrams of their cables.
-/
import Canon.Diagram.Presents
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Knot.SphereMirror
import Canon.Lemmas.Lasagna.GlTwo.Framing.Number
import Canon.Lemmas.RefinedNotions.Satellite.CableCode
import Canon.Lemmas.RefinedNotions.Satellite.SlicedCode

/-!
# Diagrams of framed links in space

A framed link in space is given by a tube of its components, and its cables are the parallels in the
tube.  A diagram of the framed link is one whose cables are diagrams of these cables.

## Main definitions

* `RefinedNotions.DrawsMirror`: a diagram of the mirror image of a framed link in space.
-/

open FoamCat FoamCat.KirbyColour Diagram Diagram.Sliced
open scoped Manifold

namespace RefinedNotions

variable {r : ℕ}

/-- The diagram of the cable of `T` in which the component `i` becomes `m i` parallels, read as the
rows of a sliced link diagram. -/
noncomputable abbrev cablePD (T : FramedTangle r [] []) (m : Fin r → ℕ) : PD :=
  toPD (slicedWord 0 ((cabledDiagram T.layers m).map PlanarPiece.ofLayer))

/-- `T` is **a diagram of the mirror image of the framed link** with the tube `Θ`: for all numbers
`m` of parallels the cable of `T`, with the directions of its parallels, is a diagram of the mirror
image of the cable along `Θ`, and its writhe is minus the framing number of that cable. -/
def DrawsMirror (T : FramedTangle r [] []) {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (Θ : Knot.Tube K) : Prop :=
  ∀ m : Fin r → ℕ, ∃ o : (cablePD T m).Orientation,
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (Finset.univ.filter fun c => (cablePD T m).sign o c = ε).card =
        crossingCount ε (cabledDiagram T.layers m)) ∧
    (cablePD T m).IsDiagramOfSphere o (alternatingCable Θ m).toSphere.sphereMirror ∧
    (crossingCount 1 (cabledDiagram T.layers m) : ℤ) -
        crossingCount (-1) (cabledDiagram T.layers m) =
      -Lasagna.GlTwo.framingNumber (framedCable Θ m)

end RefinedNotions
