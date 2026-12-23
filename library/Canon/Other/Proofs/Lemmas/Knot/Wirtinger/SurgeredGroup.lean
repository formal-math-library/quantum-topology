import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.UpperProduct

/-!
# The Wirtinger group of a diagram with all components but one surgered

The longitude of a component of a diagram, read from a visit on it, is the product of the upper
arcs at the lower visits of the component, each with the sign of its crossing and the later ones
on the left; the framed longitude corrects it by a power of the meridian from the writhe of the
component to a given framing. For a diagram without free circles, the surgered group kills the
framed longitudes of all components but one in the Wirtinger group.

## Main definitions

* `Canon.LinkDiagram.framedLongitude`
* `Canon.LinkDiagram.IsSurgeredGroup`
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram) {G H : Type*} [Group G] [Group H]

/-- The longitude of framing `f` of the component through the visit `v`, read from the arc that
leaves it. -/
def framedLongitude (g : Fin D.numCrossings × Fin 4 → G) (f : D.Component → ℤ)
    (v : Fin D.numCrossings × Bool) : G :=
  g (v.1, D.outSlot v.1 v.2) ^ (f (D.componentAt v) - D.selfWrithe (D.componentAt v)) *
    D.upperProduct g v (Function.minimalPeriod D.nextVisit v)

theorem map_framedLongitude (φ : G →* H) (g : Fin D.numCrossings × Fin 4 → G)
    (f : D.Component → ℤ) (v : Fin D.numCrossings × Bool) :
    φ (D.framedLongitude g f v) = D.framedLongitude (fun x => φ (g x)) f v := by
  rw [framedLongitude, framedLongitude, map_mul, map_zpow, map_upperProduct]

/-- The labelling `g` makes `G` the Wirtinger group of the diagram with the longitudes of framing
`f` of the components other than `K` killed. -/
structure IsSurgeredGroup (K : D.Component) (f : D.Component → ℤ)
    (g : Fin D.numCrossings × Fin 4 → G) : Prop where
  labelling : D.IsWirtingerLabelling g
  generates : Subgroup.closure (Set.range g) = ⊤
  longitude : ∀ v, D.componentAt v ≠ K → D.framedLongitude g f v = 1
  lift : ∀ (H : Type) [Group H] (h : Fin D.numCrossings × Fin 4 → H),
    D.IsWirtingerLabelling h → (∀ v, D.componentAt v ≠ K → D.framedLongitude h f v = 1) →
      ∃ φ : G →* H, ∀ x, φ (g x) = h x

end Canon.LinkDiagram

end
