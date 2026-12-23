import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateLabels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepJoins

/-!
# The labels of the surfaces of edges and steps

Labels of the ends extend over the surface of an edge or of a step exactly if they are constant on
the circles that the formal surface links.

## Main results

* `ClarkMorrisonWalker.IsPointSurface.isLabelledBy_iff`;
* `ClarkMorrisonWalker.IsCarried.isLabelledBy_iff`,
  `ClarkMorrisonWalker.BandStrands.isLabelledBy_saddle_iff`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {E : Type} [Fintype E]
  {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)}

/-- If the classes of the points are those of linked circles, labels extend over a surface on
common points exactly if cells on linked circles have one label. -/
theorem IsPointSurface.isLabelledBy_iff
    {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')} {j : Setoid E}
    {w : E → ℤ} (h : IsPointSurface Y p q j w)
    (L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop)
    (hj : ∀ e e' z z', j e e' → IsEndAt p q e z → IsEndAt p q e' z' →
      Cobordism.linkClass L (endCircle hD hD' z) = Cobordism.linkClass L (endCircle hD hD' z'))
    (hL : ∀ C C', L C C' → ∃ e e' P Q, j e e' ∧ p e = some P ∧ q e' = some Q ∧
      closedCircleOf hD B P = C ∧ closedCircleOf hD' B' Q = C')
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool)
    (b : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' → Bool) :
    Y.IsLabelledBy a b ↔ ∀ c c', Cobordism.linkClass L (cellCircle hD hD' (B := B) (B' := B') c) =
      Cobordism.linkClass L (cellCircle hD hD' c') →
        Sum.elim (cellLabel a) (cellLabel b) c = Sum.elim (cellLabel a) (cellLabel b) c' := by
  set lab := Sum.elim (cellLabel a) (cellLabel b)
  have hat : ∀ l : Y.Seam → Bool, (∀ m, l (Y.seamOf (inl m)) = a (inr m)) →
      (∀ m, l (Y.seamOf (inr m)) = b (inr m)) →
      ∀ c, atomLabel a b l (endAtom B B' Y.seamOf c) = lab c := by
    rintro l ha hb ((_ | ⟨m, s⟩) | (_ | ⟨m, s⟩))
    exacts [rfl, ha m, rfl, hb m]
  constructor
  · rintro ⟨l, hl, ha, hb⟩ c c' hc
    exact (hat l ha hb c).symm.trans ((Setoid.ker_def.1 (h.rel_of_linkClass_eq L hL
      (Setoid.ker (atomLabel a b l)) hl (fun _ => rfl) hc)).trans (hat l ha hb c'))
  · intro hlab
    obtain ⟨G, hG, hseam, hcell⟩ := h.exists_circleLabel L hj
    let F : Finset (Atom (stateSmoothing hD B) (stateSmoothing hD' B')) → Bool := fun K =>
      decide (∃ c, Cobordism.linkClass L (cellCircle hD hD' c) = K ∧ lab c = true)
    have hF : ∀ c, F (G (endAtom B B' Y.seamOf c)) = lab c := fun c => by
      rw [hcell]
      refine Bool.eq_iff_iff.2 ⟨fun e => ?_, fun e => decide_eq_true ⟨c, rfl, e⟩⟩
      obtain ⟨c', hc', e'⟩ := of_decide_eq_true e
      exact (hlab _ _ hc').symm.trans e'
    have key : ∀ x, atomLabel a b (fun z => F (G (inr (inr (z, true))))) x = F (G x) := by
      rintro (C | C | ⟨z, s⟩)
      · exact (hF (inl (inl C))).symm
      · exact (hF (inr (inl C))).symm
      · cases s
        · exact congrArg F (hseam z)
        · rfl
    exact ⟨_, fun R hR x hx y hy => (key x).trans ((congrArg F (hG R hR x hx y hy)).trans
      (key y).symm), fun m => hF (inl (inr (m, true))), fun m => hF (inr (inr (m, true)))⟩

/-- Labels extend over a surface along carried points exactly if cells on circles linked by them
have one label. -/
theorem IsCarried.isLabelledBy_iff {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    {slot : Fin D.numCrossings × Fin 4 → E} (h : IsCarried σ p q slot)
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ p e = some P ∧ q e = some Q)
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hR : ∀ P Q, R P Q ↔ ∃ e, p e = some P ∧ q e = some Q)
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool)
    (b : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' → Bool) :
    (stateSurface (isSeamPairing_crossingMate σ B B') join).IsLabelledBy a b ↔
      ∀ c c', Cobordism.linkClass (circleLink hD hD' R) (cellCircle hD hD' (B := B) (B' := B') c) =
          Cobordism.linkClass (circleLink hD hD' R) (cellCircle hD hD' c') →
        Sum.elim (cellLabel a) (cellLabel b) c = Sum.elim (cellLabel a) (cellLabel b) c' :=
  (h.isPointSurface B B' hjoin).isLabelledBy_iff _
    (fun _ _ _ _ he => h.linkClass_eq_of_carriedStrands R
      (fun e P Q hP hQ => (hR P Q).2 ⟨e, hP, hQ⟩) he)
    (fun _ _ ⟨P, Q, hPQ, hC, hC'⟩ =>
      ((hR P Q).1 hPQ).elim fun e he => ⟨e, e, P, Q, Setoid.refl' _ _, he.1, he.2, hC, hC'⟩)
    a b

namespace BandStrands

variable {band : D.SaddleBand} {hS : (ofLinkDiagram (D.saddle band)).IsPlanar}

/-- Labels extend over the surface of a saddle exactly if cells on circles linked by it have one
label. -/
theorem isLabelledBy_saddle_iff
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool)
    (b : (disorientedSmoothing (D.saddle band) B).Circle ⊕ StateMark (D.saddle band) B → Bool) :
    (stateSurface (isSeamPairing_crossingMate (D := D) (D' := D.saddle band) (Equiv.refl _) B B)
      (MovieStep.saddleJoin band)).IsLabelledBy a b ↔
      ∀ c c', Cobordism.linkClass (circleLink hD hS (bandLink band))
            (cellCircle hD hS (B := B) (B' := B) c) =
          Cobordism.linkClass (circleLink hD hS (bandLink band)) (cellCircle hD hS c') →
        Sum.elim (cellLabel a) (cellLabel b) c = Sum.elim (cellLabel a) (cellLabel b) c' :=
  (isPointSurface_saddle band B).isLabelledBy_iff _
    (fun _ _ _ _ he => linkClass_eq_of_joined he) (fun _ _ h => exists_joined_of_saddle h) a b

end BandStrands

end Canon.ClarkMorrisonWalker

end
