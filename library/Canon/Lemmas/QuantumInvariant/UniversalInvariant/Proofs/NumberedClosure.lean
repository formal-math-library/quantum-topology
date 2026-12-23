/-
One framed link as the closure of a bottom tangle and of a braid, with its numbered components.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Lemmas.Checks.BottomTangle.Proofs.LinkClosure
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum

/-!
# A link as the closure of a bottom tangle and of a braid

A framed link in the 3-sphere may be given as the closure of a bottom tangle word and as the closure
of a braid word. Then one framed link in space is a labelled closure of the braid and has the
closure of the bottom tangle, its strands numbered by the arcs, as a numbered diagram, and the
slots of the braid have the numbers of their components.

## Main result

* `Diagram.Sliced.IsClosureLink.exists_isNumberedDiagram_isLabelledClosure`
-/

noncomputable section

open scoped Manifold
open Canon Canon.SlicedTangle Canon.BottomTangleDiagram

namespace Diagram.Sliced

/-- A framed link that is the closure of a bottom tangle word and the closure of a braid word
comes from a framed link `F` in space that is a labelled closure of the braid and of which the
closure of the bottom tangle, its strands numbered by the arcs, is a numbered diagram. The slot `p`
of the braid has the number of the component of `p`. -/
theorem IsClosureLink.exists_isNumberedDiagram_isLabelledClosure {w : List (List Elementary)}
    {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n L) {m : ℕ} {u : List (Fin (m - 1) × Bool)}
    {e : Fin n → ReshetikhinTuraev.Component u} (hu : Braid.IsFramedClosure u L e) :
    ∃ (v : List (Slice (Fin n) (NoCoupon (Fin n)))) (F : SpatialFramedLink)
      (σ : Fin n ≃ Fin F.numComponents)
      (d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [])
      (l : Fin m → Fin F.numComponents),
      IsPath (pairEnds _root_.id) v [] ∧
        v.map (Slice.colourStrands fun _ => ()) = hw.1.toDiagram.diagram.slices ∧
        d.IsNumberedDiagram ∧ d.slices = colouredArcs σ 0 ++ v.map (Slice.colourStrands σ) ∧
        BraidGroup.IsLabelledClosure (BraidGroup.ofWord u) F l ∧
        ∀ p, e (σ.symm (l p)) = ReshetikhinTuraev.Component.mk u p := by
  obtain ⟨hfr, o, D, comp, par, L', hm, ⟨L₁, hiso₁, hD⟩, hiso, hd⟩ := hw.2
  obtain ⟨v, hv, hrec, hlk, hnum⟩ := Checks.BottomTangle.exists_isNumberedDiagram_closure hw.1 hm hD
    (fun d i _ hi => (hd d).1 i (Or.inl hi)) fun d hout => (hd d).2.1 hout
  obtain ⟨L₀, φ, hφ, l, hiso₀, hl, hle, hfr₀⟩ := hu.exists_isLabelledClosure
  set F₁ : SpatialFramedLink := L₁.toPeriodOne.blackboard hD.isGeneric_toPeriodOne.immersed with hF₁
  let F₀ : SpatialFramedLink := ⟨L₀.toPeriodOne, φ, hφ⟩
  have h₁ : Knot.Link.ofPeriodOne L₁.toPeriodOne (Equiv.refl (Fin n)) = L₁ :=
    Knot.Link.ofPeriodOne_toPeriodOne L₁
  have h₀ : Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl (Fin n)) = L₀ :=
    Knot.Link.ofPeriodOne_toPeriodOne L₀
  have hvia : F₁.IsIsotopicVia F₀ (Equiv.refl (Fin n)) :=
    Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink (F := F₁) (G := F₀)
      (a := Equiv.refl (Fin n)) (b := Equiv.refl (Fin n)) (by
        show (Knot.Link.ofPeriodOne L₁.toPeriodOne (Equiv.refl (Fin n))).toSphere.IsotopicB
          (Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl (Fin n))).toSphere
        rw [h₁, h₀]
        exact ((hiso.trans hiso₁.toSphere).symm.trans hiso₀)) fun i => by
        have h : labelCrossings (colouredArcs _root_.id 0 ++ v) (i, i) = F₁.linkingMatrix i i :=
          hnum.labelCrossings_eq i i
        rw [labelCrossings_append, labelCrossings_colouredArcs, zero_add, hlk, ← hfr, ← hfr₀] at h
        exact (framingNumber_eq_linkingMatrix F₁ i).trans h.symm
  refine ⟨v, F₀, Equiv.refl (Fin n), _, l, hv, hrec, hnum.colourStrands_of_isIsotopicVia hvia, ?_,
    hl, hle⟩
  exact (List.map_append ..).trans
    (congrArg (· ++ _) (colourStrands_colouredArcs _ _root_.id (0 : Fin n → ℤ)))

end Diagram.Sliced

end
