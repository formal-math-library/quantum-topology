/-
The closures of a bottom tangle with curls as closures of braids.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Lemmas.Checks.BottomTangle.Proofs.LinkClosure

/-!
# The closures of a bottom tangle with curls as closures of braids

Let a framed link in the 3-sphere be the closure of a bottom tangle, and let its framings be changed
by `f`. If the new framed link is the closure of a braid word, it comes from a labelled closure of
the braid in space that is drawn by the closure of the tangle with `f i` curls on the arc `i`.

## Main result

* `Diagram.Sliced.IsClosureLink.exists_representsFramed_isLabelledClosure`
-/

noncomputable section

open scoped Manifold
open Canon Canon.SlicedTangle Canon.BottomTangleDiagram

namespace Diagram.Sliced

/-- The closure of a bottom tangle with curls `f` draws the link of the closure without curls, the
framings changed by `f`: every braid of which that framed link is the closure has a labelled closure
that is drawn. -/
theorem IsClosureLink.exists_representsFramed_isLabelledClosure {w : List (List Elementary)}
    {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n L) (f : Fin n → ℤ) {m : ℕ} {u : List (Fin (m - 1) × Bool)}
    {e : Fin n → ReshetikhinTuraev.Component u}
    (hu : Braid.IsFramedClosure u ⟨L.toLink, fun i => L.framing i + f i⟩ e) :
    ∃ (F : SpatialFramedLink) (l : Fin m → Fin F.numComponents),
      (hw.1.toDiagram.framedClosure f).linkDiagram.RepresentsFramed F ∧
        BraidGroup.IsLabelledClosure (BraidGroup.ofWord u) F l := by
  obtain ⟨hfr, o, D, comp, par, L', hm, ⟨L₁, hiso₁, hD⟩, hiso, hd⟩ := hw.2
  obtain ⟨v, hv, hrec, hlk, hnum⟩ := Checks.BottomTangle.exists_isNumberedDiagram_closure hw.1 hm hD
    (fun d i _ hi => (hd d).1 i (Or.inl hi)) fun d hout => (hd d).2.1 hout
  obtain ⟨L₀, φ₀, hφ₀, l, hiso₀, hl, -, hfr₀⟩ := hu.exists_isLabelledClosure
  set G : SpatialFramedLink := L₁.toPeriodOne.blackboard hD.isGeneric_toPeriodOne.immersed with hG
  obtain ⟨φ, hφ, hn, hrep⟩ := hw.1.toDiagram.exists_representsFramed_framedClosure hv hrec
    (G := G) (τ := Equiv.refl _) hnum (congrArg (colouredArcs _root_.id 0 ++ ·)
      ((List.map_congr_left fun x _ => colourStrands_id x).trans (List.map_id v)).symm) f
  refine ⟨⟨L₀.toPeriodOne, φ₀, hφ₀⟩, l, hrep.of_isIsotopic ?_, hl⟩
  have h₁ : Knot.Link.ofPeriodOne L₁.toPeriodOne (Equiv.refl (Fin n)) = L₁ :=
    Knot.Link.ofPeriodOne_toPeriodOne L₁
  have h₀ : Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl (Fin n)) = L₀ :=
    Knot.Link.ofPeriodOne_toPeriodOne L₀
  refine (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink (F := ⟨L₁.toPeriodOne, φ, hφ⟩)
    (G := ⟨L₀.toPeriodOne, φ₀, hφ₀⟩) (a := Equiv.refl (Fin n)) (b := Equiv.refl (Fin n)) (by
      show (Knot.Link.ofPeriodOne L₁.toPeriodOne (Equiv.refl (Fin n))).toSphere.IsotopicB
        (Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl (Fin n))).toSphere
      rw [h₁, h₀]
      exact (hiso.trans hiso₁.toSphere).symm.trans hiso₀) fun i => ?_).isIsotopic
  have h : labelCrossings (colouredArcs _root_.id 0 ++ v) (i, i) = G.linkingMatrix i i :=
    hnum.labelCrossings_eq i i
  rw [labelCrossings_append, labelCrossings_colouredArcs, zero_add, hlk, ← hfr] at h
  refine (hn i).trans (.trans ?_ (hfr₀ i).symm)
  exact congrArg (· + f i) ((framingNumber_eq_linkingMatrix G i).trans h.symm)

end Diagram.Sliced

end
