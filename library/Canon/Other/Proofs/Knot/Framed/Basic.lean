import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Framed.Framing
import Canon.Other.Proofs.Lemmas.Knot.Framing

/-!
# Framed links

Links with a framing of each component, up to ambient isotopy and deformation of the framings.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A framed link: a link with a framing of each component.
-/
structure SpatialFramedLink extends Link where
  /-- The framing of each component. -/
  framing : Fin numComponents → ℝ → EuclideanSpace ℝ (Fin 3)
  isFraming : ∀ i, IsFraming (curve i) (framing i)

namespace SpatialFramedLink

/-- A framed knot: a framed link with one component.
-/
def IsKnot (F : SpatialFramedLink) : Prop := F.toLink.IsKnot

/-- An ambient isotopy carries component `i` of `F` onto component `e i` of `G`, respecting the
directions, and its differential carries each framing to one equivalent to that of the image. -/
def IsIsotopicVia (F G : SpatialFramedLink)
    (e : Fin F.numComponents ≃ Fin G.numComponents) : Prop :=
  ∃ (ψ : AmbientIsotopy) (h : Fin F.numComponents → CircleReparam),
    (∀ i t, ψ.toFun 1 (F.curve i t) = G.curve (e i) ((h i).toFun t)) ∧
    ∀ i, AreFramingsHomotopic (fun t => G.curve (e i) ((h i).toFun t))
      (fun t => fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t))
      (fun t => G.framing (e i) ((h i).toFun t))

/-- Isotopy of oriented framed links with unnumbered components: an ambient isotopy carries one
link onto the other, respecting the directions, and its differential carries each framing to one
equivalent to that of the image component.

-/
def IsIsotopic (F G : SpatialFramedLink) : Prop :=
  ∃ e, F.IsIsotopicVia G e

/-- The framed link with the components singled out by `r` run backwards, each keeping its
framing vectors.
-/
def reverseComponents (F : SpatialFramedLink) (r : Fin F.numComponents → Bool) : SpatialFramedLink where
  toLink := F.toLink.reverseComponents r
  framing i t := if r i then F.framing i (-t) else F.framing i t
  isFraming i := by
    show IsFraming (fun t => if r i then F.curve i (-t) else F.curve i t) _
    cases r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact F.isFraming i
    · exact (F.isFraming i).comp contDiff_neg
        (fun t => ⟨-1, by push_cast; ring⟩) (F.smooth i)

/-- Isotopy of unoriented framed links: the links become isotopic as oriented framed links once
some components are reversed.
-/
def IsIsotopicUnoriented (F G : SpatialFramedLink) : Prop :=
  ∃ r : Fin F.numComponents → Bool, (F.reverseComponents r).IsIsotopic G

end SpatialFramedLink

end Canon
