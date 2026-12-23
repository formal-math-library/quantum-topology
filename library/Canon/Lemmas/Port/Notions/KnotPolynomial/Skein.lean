import Canon.Lemmas.Port.Notions.Knot.Diagram.Smoothing
import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Canon.Lemmas.Port.Knot.LinkIsotopy

/-!
# Skein triples and skein quadruples of links

The invariants of links that are characterised by skein relations are functions of the types,
oriented or not, of links with at least one component. Their relations are imposed on triples of
oriented links, and on quadruples of links without orientation, that have diagrams differing at one
crossing only.
-/

noncomputable section

namespace Port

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

namespace Link

/-- A skein triple of oriented links: the three have diagrams that agree away from one crossing,
which is positive for the first link, negative for the second and smoothed as the orientation
allows for the third.
-/
def IsSkeinTriple (Lp Lm L₀ : Link) : Prop :=
  ∃ Dp Dm D₀ : LinkDiagram,
    LinkDiagram.IsSkeinTriple Dp Dm D₀ ∧
      Dp.Represents Lp ∧ Dm.Represents Lm ∧ D₀.Represents L₀

end Link

end Port
