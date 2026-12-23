import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.StandardForms.AssociatorIndependence.DegreeOne

/-!
# Associator independence for framed links, without evenness

Two group-like associators, even or not, give the same integral on a diagram of a framed link and
the same normalised integral on any two diagrams of it: an associator has no term of degree one,
which is all that the framing lift asks besides group-likeness.

## Main results

* `StandardForms.AssociatorIndependence.combinatorialIntegral_eq`
* `StandardForms.AssociatorIndependence.normalizedCombinatorialIntegral_eq`
* `StandardForms.AssociatorIndependence.humpValue_eq`
-/

open scoped Manifold
open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open Kontsevich (ParenthesizedDiagram)

attribute [local instance 2000] chartedSpaceSelf

namespace StandardForms.AssociatorIndependence

variable {K : Type*} [Field K] [CharZero K] {Φ Φ' : CompletedChordAlgebra K (Fin 3)} {k : ℕ}

/-- Two group-like associators give the same integral on a diagram of a framed link. -/
theorem combinatorialIntegral_eq (hΦ : IsAssociator K Φ) (hg : IsGroupLike Φ)
    (hΦ' : IsAssociator K Φ') (hg' : IsGroupLike Φ')
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {D : ParenthesizedDiagram k}
    (hD : D.Presents L) : D.combinatorialIntegral Φ = D.combinatorialIntegral Φ' :=
  (hD.combinatorialIntegral_eq hΦ (component_one_eq_zero hΦ) hg.isComulSquare hΦ'
    (component_one_eq_zero hΦ') hg'.isComulSquare).1

/-- Two group-like associators give the same normalised integral on any two diagrams of a framed
link. -/
theorem normalizedCombinatorialIntegral_eq (hΦ : IsAssociator K Φ) (hg : IsGroupLike Φ)
    (hΦ' : IsAssociator K Φ') (hg' : IsGroupLike Φ')
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {D D' : ParenthesizedDiagram k}
    (hD : D.Presents L) (hD' : D'.Presents L) :
    D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' :=
  (hD.combinatorialIntegral_eq hΦ (component_one_eq_zero hΦ) hg.isComulSquare hΦ'
    (component_one_eq_zero hΦ') hg'.isComulSquare).2.trans <|
    hD.normalized_eq_of_isotopicB hD' (Knot.Link.IsotopicB.refl _) rfl hΦ'
      (component_one_eq_zero hΦ') hg'.isComulSquare

/-- Two group-like associators give the same value at the hump. -/
theorem humpValue_eq (hΦ : IsAssociator K Φ) (hg : IsGroupLike Φ)
    (hΦ' : IsAssociator K Φ') (hg' : IsGroupLike Φ') :
    ParenthesizedDiagram.humpValue Φ = ParenthesizedDiagram.humpValue Φ' :=
  ParenthesizedDiagram.hump.combinatorialIntegral_eq_of_toReduced_eq hΦ.component_zero
    (component_one_eq_zero hΦ) hg.isComulSquare hΦ'.component_zero (component_one_eq_zero hΦ')
    hg'.isComulSquare (ParenthesizedDiagram.toReduced_humpValue_eq hΦ' hΦ)

end StandardForms.AssociatorIndependence
