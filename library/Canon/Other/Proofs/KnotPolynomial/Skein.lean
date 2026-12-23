import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy

/-!
# Skein triples and skein quadruples of links

The invariants of links that are characterised by skein relations are functions of the types,
oriented or not, of links with at least one component. Their relations are imposed on triples of
oriented links, and on quadruples of links without orientation, that have diagrams differing at one
crossing only.
-/

noncomputable section

namespace Canon

/-- The number of components of a link type.
-/
def LinkType.numComponents : LinkType → ℕ :=
  Quotient.lift Link.numComponents fun _ _ h => Fin.equiv_iff_eq.mp (h.elim fun e _ => ⟨e⟩)

/-- The set of types of oriented links with at least one component.
-/
def NonemptyLinkType : Type := {T : LinkType // T.numComponents ≠ 0}

namespace NonemptyLinkType

/-- The type of a link with at least one component: its class up to ambient isotopy.
-/
def of (L : Link) (h : L.numComponents ≠ 0) : NonemptyLinkType := ⟨Quotient.mk _ L, h⟩

theorem of_eq_of_isIsotopic {L L' : Link} {h : L.numComponents ≠ 0} {h' : L'.numComponents ≠ 0}
    (hL : L.IsIsotopic L') : of L h = of L' h' :=
  Subtype.ext (Quotient.sound hL)

end NonemptyLinkType

/-- Unoriented isotopy as a setoid on links. -/
def Link.unorientedIsotopySetoid : Setoid Link :=
  ⟨Link.IsIsotopicUnoriented, Link.isIsotopicUnoriented_refl, Link.IsIsotopicUnoriented.symm,
    Link.IsIsotopicUnoriented.trans⟩

/-- The set of types of links without orientation and with at least one component: nonempty links
up to ambient isotopy and reversal of components.
-/
def NonemptyUnorientedLinkType : Type :=
  {T : Quotient Link.unorientedIsotopySetoid //
    Quotient.lift Link.numComponents (fun _ _ h => Link.IsIsotopicUnoriented.numComponents_eq h)
      T ≠ 0}

/-- The type of a link with at least one component when orientations are forgotten.
-/
def NonemptyUnorientedLinkType.of (L : Link) (h : L.numComponents ≠ 0) :
    NonemptyUnorientedLinkType :=
  ⟨Quotient.mk _ L, h⟩

namespace Link

/-- A skein triple of oriented links: the three have diagrams that agree away from one crossing,
which is positive for the first link, negative for the second and smoothed as the orientation
allows for the third.
-/
def IsSkeinTriple (Lp Lm L₀ : Link) : Prop :=
  ∃ Dp Dm D₀ : LinkDiagram,
    LinkDiagram.IsSkeinTriple Dp Dm D₀ ∧
      Dp.Represents Lp ∧ Dm.Represents Lm ∧ D₀.Represents L₀

/-- A skein quadruple of links without orientation: one diagram gives, at one of its crossings,
the first link as it stands, the second with the crossing switched, and the third and fourth with
the crossing smoothed by `A` and by `B`.

-/
def IsSkeinQuadruple (L₁ L₂ LA LB : Link) : Prop :=
  ∃ (D : UnorientedDiagram) (c : Fin D.numCrossings),
    D.Represents L₁ ∧ (D.switchCrossing c).Represents L₂ ∧
      (D.smooth c false).Represents LA ∧ (D.smooth c true).Represents LB

end Link

end Canon
