import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointSurface

/-!
# What a surface on common points joins

Regions and seams of a surface on common points lead from one cell at an end to another exactly if
the circles of the two states through these cells are joined by links that are equivalent to the
classes of the points.

## Main definitions

* `ClarkMorrisonWalker.cellCircle`: the circle, of either state, through a cell at an end.

## Main results

* `ClarkMorrisonWalker.IsPointSurface.exists_circleLabel`: joined cells have linked circles;
* `ClarkMorrisonWalker.IsPointSurface.rel_of_linkClass_eq`: linked circles have joined cells.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (hD : (ofLinkDiagram D).IsPlanar)
  (hD' : (ofLinkDiagram D').IsPlanar) {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- The circle, of either state, through a circle or a side of a mark at an end. -/
def cellCircle :
    ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
      ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool) →
    Atom (stateSmoothing hD B) (stateSmoothing hD' B') :=
  Sum.elim (inl ∘ stateCircle hD) (inr ∘ inl ∘ stateCircle hD')

/-- The circle, of either state, through a point at an end. -/
def endCircle : EndPoint D D' → Atom (stateSmoothing hD B) (stateSmoothing hD' B') :=
  Sum.elim (inl ∘ closedCircleOf hD B) (inr ∘ inl ∘ closedCircleOf hD' B')

variable {hD hD'}

/-- A cell lies on the circle of each of its points. -/
theorem cellCircle_eq {z : EndPoint D D'}
    {c : ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
      ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool)}
    (h : EndLiesOn B B' z c) : cellCircle hD hD' c = endCircle hD hD' z := by
  rcases z with P | P <;> rcases c with c | c <;> simp only [EndLiesOn] at h
  · exact congrArg inl (stateCircle_eq h)
  · exact congrArg (inr ∘ inl) (stateCircle_eq h)

namespace IsPointSurface

variable {E : Type} [Fintype E]
  {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {j : Setoid E} {w : E → ℤ}
  (h : IsPointSurface Y p q j w)
  (L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop)
include h

/-- If joined points have linked circles, the regions may be labelled by classes of linked
circles, alike on both sides of each seam and as the circle at each cell. -/
theorem exists_circleLabel
    (hj : ∀ e e' z z', j e e' → IsEndAt p q e z → IsEndAt p q e' z' →
      Cobordism.linkClass L (endCircle hD hD' z) = Cobordism.linkClass L (endCircle hD hD' z')) :
    ∃ G : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B') Y.Seam →
        Finset (Atom (stateSmoothing hD B) (stateSmoothing hD' B')),
      (∀ R ∈ Y.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary, G a = G b) ∧
      (∀ z, G (inr (inr (z, true))) = G (inr (inr (z, false)))) ∧
      ∀ c, G (endAtom B B' Y.seamOf c) = Cobordism.linkClass L (cellCircle hD hD' c) := by
  obtain ⟨M, hM, hreg⟩ := h.exists_label
  let g : Quotient j → Finset (Atom (stateSmoothing hD B) (stateSmoothing hD' B')) := fun K =>
    if hK : ∃ ez : E × EndPoint D D', Quotient.mk j ez.1 = K ∧ IsEndAt p q ez.1 ez.2 then
      Cobordism.linkClass L (endCircle hD hD' hK.choose.2) else ∅
  have hg : ∀ e z, IsEndAt p q e z →
      g (Quotient.mk j e) = Cobordism.linkClass L (endCircle hD hD' z) := by
    intro e z hz
    have hK : ∃ ez : E × EndPoint D D', Quotient.mk j ez.1 = Quotient.mk j e ∧
        IsEndAt p q ez.1 ez.2 := ⟨(e, z), rfl, hz⟩
    simp only [g, dif_pos hK]
    exact hj _ e _ z (Quotient.exact hK.choose_spec.1) hK.choose_spec.2 hz
  have hcell : ∀ c, g (M (endAtom B B' Y.seamOf c)) =
      Cobordism.linkClass L (cellCircle hD hD' c) := by
    have key : ∀ e z c, IsEndAt p q e z → EndLiesOn B B' z c →
        g (M (endAtom B B' Y.seamOf c)) = Cobordism.linkClass L (cellCircle hD hD' c) := by
      intro e z c hz hc
      rw [hM e _ ⟨z, c, hz, hc, rfl⟩, hg e z hz, cellCircle_eq hc]
    rintro (c | c) <;> obtain ⟨P, hP⟩ := exists_point c
    · obtain ⟨e, he⟩ := h.exists_lower P
      exact key e (inl P) (inl c) he hP
    · obtain ⟨e, he⟩ := h.exists_upper P
      exact key e (inr P) (inr c) he hP
  refine ⟨g ∘ M, fun R hR a ha b hb => ?_, fun z => ?_, hcell⟩
  · obtain ⟨a₀, rfl⟩ := mem_labelComponents.1 (hreg ▸ hR)
    exact congrArg g ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  · obtain ⟨m | m, rfl⟩ := h.seamOf_surjective z
    · exact (hcell (inl (inr (m, true)))).trans ((congrArg (fun C => Cobordism.linkClass L (inl C))
        (stateCircle_mark_not (hD := hD) m true).symm).trans (hcell (inl (inr (m, false)))).symm)
    · exact (hcell (inr (inr (m, true)))).trans ((congrArg
        (fun C => Cobordism.linkClass L (inr (inl C)))
        (stateCircle_mark_not (hD := hD') m true).symm).trans (hcell (inr (inr (m, false)))).symm)

/-- If linked circles have joined points, regions and seams join the cells of linked circles. -/
theorem rel_of_linkClass_eq
    (hL : ∀ C C', L C C' → ∃ e e' P Q, j e e' ∧ p e = some P ∧ q e' = some Q ∧
      closedCircleOf hD B P = C ∧ closedCircleOf hD' B' Q = C')
    (r : Setoid (SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B') Y.Seam))
    (hregion : ∀ R ∈ Y.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary, r a b)
    (hseam : ∀ z, r (inr (inr (z, true))) (inr (inr (z, false))))
    {c c' : ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
      ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool)}
    (hc : Cobordism.linkClass L (cellCircle hD hD' c) =
      Cobordism.linkClass L (cellCircle hD hD' c')) :
    r (endAtom B B' Y.seamOf c) (endAtom B B' Y.seamOf c') := by
  obtain ⟨M, hM, hreg⟩ := h.exists_label
  have hsame : ∀ a b, M a = M b → r a b := fun a b e => by
    refine hregion _ (hreg ▸ mem_labelComponents.2 ⟨b, rfl⟩) a ?_ b ?_ <;> simp [e]
  have hinterval : ∀ x, r (sideAtom Y.seamOf x)
      (sideAtom Y.seamOf (boundaryInterval (disorientedSmoothing D B)
        (disorientedSmoothing D' B') x)) := fun x => by
    obtain ⟨R, hR, ha⟩ := Multiset.countP_pos.1
      ((Y.countP_eq_one (sideAtom Y.seamOf x)).symm ▸ Nat.one_pos :)
    exact hregion R hR _ ha _ (Finset.mem_filter.1
      ((Y.isRegion R hR).1 x (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))).2
  let cellOf : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → Quotient r := fun a =>
    Quotient.mk r (endAtom B B' Y.seamOf (Sum.elim
      (fun C => inl (exists_liesOn B (surjInv (closedCircleOf_surjective hD) C)).choose)
      (Sum.elim (fun C => inr (exists_liesOn B' (surjInv (closedCircleOf_surjective hD') C)).choose)
        Fin.elim0) a))
  have hcellOf : ∀ c, cellOf (cellCircle hD hD' c) = Quotient.mk r (endAtom B B' Y.seamOf c) := by
    rintro (c | c) <;> refine Quotient.sound ?_
    · refine rel_of_stateCircle_eq (hD := hD)
        (Setoid.comap (fun a => endAtom B B' Y.seamOf (inl a)) r)
        (fun y => hinterval (inl y.1, y.2)) (fun m => hseam _) ?_
      exact (stateCircle_eq (exists_liesOn B _).choose_spec).trans (surjInv_eq _ _)
    · refine rel_of_stateCircle_eq (hD := hD')
        (Setoid.comap (fun a => endAtom B B' Y.seamOf (inr a)) r)
        (fun y => hinterval (inr y.1, y.2)) (fun m => hseam _) ?_
      exact (stateCircle_eq (exists_liesOn B' _).choose_spec).trans (surjInv_eq _ _)
  have hlink : ∀ C C', L C C' → cellOf (inl C) = cellOf (inr (inl C')) := by
    intro C C' hCC
    obtain ⟨e, e', P, Q, hee, hP, hQ, rfl, rfl⟩ := hL C C' hCC
    obtain ⟨d, hd⟩ := exists_liesOn B P
    obtain ⟨d', hd'⟩ := exists_liesOn B' Q
    have e₁ := hcellOf (inl d)
    have e₂ := hcellOf (inr d')
    simp only [cellCircle, Sum.elim_inl, Sum.elim_inr, comp_apply, stateCircle_eq hd,
      stateCircle_eq hd'] at e₁ e₂
    refine e₁.trans (Eq.trans (Quotient.sound (hsame _ _ ?_)) e₂.symm)
    exact (hM e _ ⟨inl P, inl d, hP, hd, rfl⟩).trans
      ((Quotient.sound hee).trans (hM e' _ ⟨inr Q, inr d', hQ, hd', rfl⟩).symm)
  refine Quotient.exact ((hcellOf c).symm.trans (Eq.trans ?_ (hcellOf c')))
  exact Cobordism.label_eq_of_mem_linkClass L hlink ((Cobordism.linkClass_eq_iff L).1 hc)

end IsPointSurface

end Canon.ClarkMorrisonWalker

end
