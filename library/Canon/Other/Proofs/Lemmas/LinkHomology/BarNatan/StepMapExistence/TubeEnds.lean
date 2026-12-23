import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FourTube
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# Tubes carried along maps of states

A tube at two marked points of a state, a handle if their circles agree, passes a surface that
links the points to two others. So a matrix of such surfaces carries tubes at a pair of points to
tubes at another pair. By the four tube relation the handle at a point less the tube to a second
is the negative of the handle at the second less that tube.

## Main definitions

* `LinkHomology.tubeEnd`, `LinkHomology.tubeMatrix`, `LinkHomology.handleMinusTube`;
* `LinkHomology.CarriesPair`.

## Main results

* `LinkHomology.handleMinusTube_swap`, `LinkHomology.tubeEnd_comp_pointSurface`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable (k : Type*) [CommRing k] {D E H : LinkDiagram}
  (hD : (ofLinkDiagram D).IsPlanar) (hE : (ofLinkDiagram E).IsPlanar)
  {hH : (ofLinkDiagram H).IsPlanar}

/-- The product of a state with a tube between the circles through two points. -/
def tubeEnd (B : Finset (Fin D.numCrossings)) (p q : MarkedPoint D.toUnorientedDiagram) :
    StateHom k hD hD B B :=
  UndottedCob.ofCobordism
    ((Cobordism.id (stateSmoothing hD B)).addTube (inl (closedCircleOf hD B p))
      (inl (closedCircleOf hD B q)))
    (Cobordism.isUndotted_addTube (Cobordism.isUndotted_id _) _ _)

/-- The tube at two points in every state. -/
def tubeMatrix (p q : MarkedPoint D.toUnorientedDiagram) : allStates k hD ⟶ allStates k hD :=
  Mat_.diagonal fun B => tubeEnd k hD B p q

/-- The handle at the first point less the tube to the second, in every state. -/
def handleMinusTube (p q : MarkedPoint D.toUnorientedDiagram) : allStates k hD ⟶ allStates k hD :=
  Mat_.diagonal fun B => tubeEnd k hD B p p - tubeEnd k hD B p q

variable {k hD hE}

theorem tubeEnd_comm (B : Finset (Fin D.numCrossings)) (p q : MarkedPoint D.toUnorientedDiagram) :
    tubeEnd k hD B p q = tubeEnd k hD B q p :=
  Subtype.ext (congrArg (localClass _) (Cobordism.addTube_comm _ _))

/-- Points on the same circles give the same tube. -/
theorem tubeEnd_congr {B : Finset (Fin D.numCrossings)}
    {p p' q q' : MarkedPoint D.toUnorientedDiagram} (hp : markedCircle p B = markedCircle p' B)
    (hq : markedCircle q B = markedCircle q' B) : tubeEnd k hD B p q = tubeEnd k hD B p' q' := by
  unfold tubeEnd
  simp only [(closedCircleOf_eq_iff_markedCircle hD _ _).2 hp,
    (closedCircleOf_eq_iff_markedCircle hD _ _).2 hq]

/-- The four tube relation at two points taken twice. -/
theorem tubeMatrix_four (p q : MarkedPoint D.toUnorientedDiagram) :
    tubeMatrix k hD p p + tubeMatrix k hD q q = tubeMatrix k hD p q + tubeMatrix k hD p q := by
  refine (Mat_.diagonal_add _ _).trans (Eq.trans ?_ (Mat_.diagonal_add _ _).symm)
  refine congrArg Mat_.diagonal (funext fun B => Subtype.ext ?_)
  exact localClass_four_tube _ _ _ _ _

theorem handleMinusTube_eq (p q : MarkedPoint D.toUnorientedDiagram) :
    handleMinusTube k hD p q = tubeMatrix k hD p p - tubeMatrix k hD p q :=
  (Mat_.diagonal_sub _ _).symm

theorem handleMinusTube_self (p q : MarkedPoint D.toUnorientedDiagram)
    (B : Finset (Fin D.numCrossings)) :
    handleMinusTube k hD p q B B = tubeEnd k hD B p p - tubeEnd k hD B p q :=
  Mat_.diagonal_self (X := fun B => (⟨stateSmoothing hD B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hD B⟩) _ B

theorem handleMinusTube_of_ne (p q : MarkedPoint D.toUnorientedDiagram)
    {B C : Finset (Fin D.numCrossings)} (h : B ≠ C) : handleMinusTube k hD p q B C = 0 :=
  Mat_.diagonal_of_ne (X := fun B => (⟨stateSmoothing hD B⟩ : UndottedCob k 0))
    (Y := fun B => ⟨stateSmoothing hD B⟩) _ h

/-- The handle less the tube changes its sign when the points change places. -/
theorem handleMinusTube_swap (p q : MarkedPoint D.toUnorientedDiagram) :
    handleMinusTube k hD p q = -handleMinusTube k hD q p := by
  have h : tubeMatrix k hD q p = tubeMatrix k hD p q :=
    congrArg Mat_.diagonal (funext fun B => tubeEnd_comm B q p)
  rw [handleMinusTube_eq, handleMinusTube_eq, h, neg_sub, sub_eq_sub_iff_add_eq_add]
  exact tubeMatrix_four p q

/-- A surface that links two points to two others carries the tube at the first two to that at
the others. -/
theorem tubeEnd_comp_pointSurface {B : Finset (Fin D.numCrossings)}
    {C : Finset (Fin E.numCrossings)}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint E.toUnorientedDiagram → Prop}
    {p q : MarkedPoint D.toUnorientedDiagram} {p' q' : MarkedPoint E.toUnorientedDiagram}
    (hp : ∃ x y, R x y ∧ markedCircle x B = markedCircle p B ∧ markedCircle y C = markedCircle p' C)
    (hq : ∃ x y, R x y ∧ markedCircle x B = markedCircle q B ∧
      markedCircle y C = markedCircle q' C) :
    tubeEnd k hD B p q ≫ pointSurface k hD hE B C R =
      pointSurface k hD hE B C R ≫ tubeEnd k hE C p' q' := by
  classical
  have hsame : ∀ {X : Smoothing 0} (c : X.Circle),
      SameComponent (Cobordism.id X).components (inl c : Atom X X) (inr (inl c)) :=
    fun c => Cobordism.sameComponent_id _ c
  let L : (stateSmoothing hD B).Circle → (stateSmoothing hE C).Circle → Prop :=
    fun X Y => ∃ x y, R x y ∧ closedCircleOf hD B x = X ∧ closedCircleOf hE C y = Y
  set g := Cobordism.spanned L (Sum.elim (fun _ => 0) (Sum.elim (fun Y => ((∅ : Finset _).filter
    fun y => closedCircleOf hE C y = Y).card) fun _ => 0)) with hg
  have hlink : ∀ {p p'}, (∃ x y, R x y ∧ markedCircle x B = markedCircle p B ∧
      markedCircle y C = markedCircle p' C) →
      SameComponent g.components (inl (closedCircleOf hD B p))
        (inr (inl (closedCircleOf hE C p'))) := by
    rintro p p' ⟨x, y, h, hx, hy⟩
    refine ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      (inl (closedCircleOf hD B p)))), (Cobordism.mem_linkClass _).2 (.refl _), ?_⟩
    exact (Cobordism.mem_linkClass _).2 (.rel _ _ ⟨_, _, rfl, rfl, x, y, h,
      (closedCircleOf_eq_iff_markedCircle hD _ _).2 hx,
      (closedCircleOf_eq_iff_markedCircle hE _ _).2 hy⟩)
  refine (UndottedCob.ofCobordism_comp _ _ _ _).trans
    (Eq.trans ?_ (UndottedCob.ofCobordism_comp _ _ _ _).symm)
  refine Subtype.ext (congrArg (localClass _) ?_)
  show ((Cobordism.id _).addTube _ _).comp g = g.comp ((Cobordism.id _).addTube _ _)
  rw [Cobordism.addTube_comp g (a' := inl (closedCircleOf hD B p))
      (b' := inl (closedCircleOf hD B q))
          (Cobordism.joined_lower _ (Cobordism.sameComponent_self _ _))
      (Cobordism.joined_lower _ (Cobordism.sameComponent_self _ _)), Cobordism.id_comp,
    Cobordism.addTube_congr (hsame (closedCircleOf hE C p')) (hsame (closedCircleOf hE C q')),
    Cobordism.comp_addTube g (a' := inr (inl (closedCircleOf hE C p')))
      (b' := inr (inl (closedCircleOf hE C q')))
      (Cobordism.joined_upper _ (Cobordism.sameComponent_self _ _))
      (Cobordism.joined_upper _ (Cobordism.sameComponent_self _ _)), Cobordism.comp_id]
  exact Cobordism.addTube_congr (hlink hp) (hlink hq)

variable (F : allStates k hD ⟶ allStates k hE)

/-- The matrix carries the tubes at a pair of points to those at another pair. -/
structure CarriesPair (p q : MarkedPoint D.toUnorientedDiagram)
    (p' q' : MarkedPoint E.toUnorientedDiagram) : Prop where
  /-- The handle at the first point. -/
  first : tubeMatrix k hD p p ≫ F = F ≫ tubeMatrix k hE p' p'
  /-- The tube between the two. -/
  tube : tubeMatrix k hD p q ≫ F = F ≫ tubeMatrix k hE p' q'
  /-- The handle at the second point. -/
  second : tubeMatrix k hD q q ≫ F = F ≫ tubeMatrix k hE q' q'

variable {F}

/-- The entries decide whether a matrix carries a pair. -/
theorem carriesPair_of_entries {p q : MarkedPoint D.toUnorientedDiagram}
    {p' q' : MarkedPoint E.toUnorientedDiagram}
    (h : ∀ B C, tubeEnd k hD B p p ≫ F B C = (F B C ≫ tubeEnd k hE C p' p' : StateHom k hD hE B C) ∧
      tubeEnd k hD B p q ≫ F B C = (F B C ≫ tubeEnd k hE C p' q' : StateHom k hD hE B C) ∧
      tubeEnd k hD B q q ≫ F B C = (F B C ≫ tubeEnd k hE C q' q' : StateHom k hD hE B C)) :
    CarriesPair F p q p' q' := by
  classical
  have key : ∀ (α : ∀ B, StateHom k hD hD B B) (β : ∀ C, StateHom k hE hE C C),
      (∀ B C, α B ≫ F B C = (F B C ≫ β C : StateHom k hD hE B C)) →
      (Mat_.diagonal α : allStates k hD ⟶ allStates k hD) ≫ F = F ≫ Mat_.diagonal β :=
    fun α β e => Mat_.hom_ext _ _ fun B C => (Mat_.diagonal_comp α F B C).trans
      ((e B C).trans (Mat_.comp_diagonal β F B C).symm)
  exact ⟨key _ _ fun B C => (h B C).1, key _ _ fun B C => (h B C).2.1, key _ _ fun B C =>
      (h B C).2.2⟩

end Canon.LinkHomology

end
