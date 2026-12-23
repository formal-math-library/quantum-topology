import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MatchedBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap

/-!
# Identified blocks of states

Points that follow the circles from every state of one diagram to the states of a block of another
identify all states of the first with that block, by renaming cylinders that commute with the
edges.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
  {B C : Finset (Fin D.numCrossings)} {B' C' : Finset (Fin D'.numCrossings)}

/-- The circles through two points agree exactly when those of the diagram do. -/
theorem closedCircleOf_eq_iff_markedCircle (p q : MarkedPoint D.toUnorientedDiagram) :
    closedCircleOf hD B p = closedCircleOf hD B q ↔ markedCircle p B = markedCircle q B :=
  closedCircleOf_eq_iff hD p q

/-- Points that agree on circles and reach all of them give the renaming of the circles. -/
theorem exists_circleEquiv_of_agree (ha : CirclesAgree φ B B')
    (hs : ∀ q, ∃ p, markedCircle q B' = markedCircle (φ p) B') :
    ∃ ε : (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' B').Circle,
      ∀ p, ε (closedCircleOf hD B p) = closedCircleOf hD' B' (φ p) := by
  let f : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle := fun c =>
    closedCircleOf hD' B' (φ (Function.surjInv (closedCircleOf_surjective hD) c))
  have hf : ∀ p, f (closedCircleOf hD B p) = closedCircleOf hD' B' (φ p) := fun p => by
    refine (closedCircleOf_eq_iff_markedCircle hD' _ _).2 ((ha _ _).2 ?_)
    exact (closedCircleOf_eq_iff_markedCircle hD _ _).1
      (Function.surjInv_eq (closedCircleOf_surjective hD) _)
  refine ⟨Equiv.ofBijective f ⟨fun c c' e => ?_, fun d => ?_⟩, hf⟩
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD c
    obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD c'
    exact (closedCircleOf_eq_iff_markedCircle hD _ _).2 ((ha p q).1
      ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 ((hf p).symm.trans (e.trans (hf q)))))
  · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD' d
    obtain ⟨p, hp⟩ := hs q
    exact ⟨_, (hf p).trans ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hp.symm)⟩

/-- Renamings that follow points carry the saddle of an edge to that of an edge. -/
theorem relabel_comp_stateSaddle_of_agree (h : B ⋖ C) (h' : B' ⋖ C')
    (ε : (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' B').Circle)
    (hε : ∀ p, ε (closedCircleOf hD B p) = closedCircleOf hD' B' (φ p))
    (ε₁ : (stateSmoothing hD C).Circle ≃ (stateSmoothing hD' C').Circle)
    (hε₁ : ∀ p, ε₁ (closedCircleOf hD C p) = closedCircleOf hD' C' (φ p))
    (hs : ∀ q, ∃ p, markedCircle q B' = markedCircle (φ p) B' ∧
      markedCircle q C' = markedCircle (φ p) C')
    (hm : (stateSmoothing hD' B').matching = (stateSmoothing hD B).matching)
    (hm₁ : (stateSmoothing hD' C').matching = (stateSmoothing hD C).matching) :
    (Cobordism.relabel ε hm).comp (stateSaddle hD' h') =
      (stateSaddle hD h).comp (Cobordism.relabel ε₁ hm₁) := by
  classical
  refine Cobordism.relabel_comp_eq _ _ _ _ _ _ ?_
  refine (spanned_components_stateSaddle hD' h').symm.trans
    ((Cobordism.spanned_components_map _ _ _ _ (fun X Y => ?_) _ _ fun a => ?_).trans
      (congrArg (Multiset.map _) (spanned_components_stateSaddle hD h)))
  · constructor
    · rintro ⟨q, _, rfl, hX, hY⟩
      obtain ⟨p, hp, hp₁⟩ := hs q
      exact ⟨p, p, rfl,
        ε.injective ((hε p).trans
          (((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hp).symm.trans hX)),
        ε₁.injective ((hε₁ p).trans
          (((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hp₁).symm.trans hY))⟩
    · rintro ⟨p, _, rfl, rfl, rfl⟩
      exact ⟨φ p, _, rfl, (hε p).symm, (hε₁ p).symm⟩
  · rcases a with a | a | a <;> rfl

variable {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings}
  {o' : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings}
  {σ : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings)}
  {τ : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings)}

/-- The state that extends a local state of a diagram by an outer one. -/
abbrev extendedState (o : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings)
    (σ : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings)) (B : Finset O) :
    Finset (Fin D.numCrossings) :=
  (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram.joinState o σ B

variable (φ) (o o' σ τ) in
/-- Points that follow the circles from one block of states to another, alike at all outer
states, reaching every circle. -/
structure FollowsBlock : Prop where
  outer : ∀ i, o i ∉ σ
  outer' : ∀ i, o' i ∉ τ
  agree : ∀ B, CirclesAgree φ (extendedState o σ B) (extendedState o' τ B)
  cover : ∀ q, ∃ p, ∀ B, markedCircle q (extendedState o' τ B) =
    markedCircle (φ p) (extendedState o' τ B)

namespace FollowsBlock

variable (h : FollowsBlock φ o o' σ τ)

/-- The renaming of the circles of one state of the blocks. -/
def circleEquiv (B : Finset O) :
    (stateSmoothing hD (extendedState o σ B)).Circle ≃
      (stateSmoothing hD' (extendedState o' τ B)).Circle :=
  (exists_circleEquiv_of_agree hD hD' (h.agree B) fun q =>
    (h.cover q).imp fun _ hp => hp B).choose

omit [Fintype O] [LinearOrder O] in
theorem circleEquiv_closedCircleOf (B : Finset O) (p : MarkedPoint D.toUnorientedDiagram) :
    h.circleEquiv hD hD' B (closedCircleOf hD (extendedState o σ B) p) =
      closedCircleOf hD' (extendedState o' τ B) (φ p) :=
  (exists_circleEquiv_of_agree hD hD' (h.agree B) fun q =>
    (h.cover q).imp fun _ hp => hp B).choose_spec p

/-- The renaming cylinders of one state of the blocks. -/
def iso (B : Finset O) :
    (⟨stateSmoothing hD (extendedState o σ B)⟩ : UndottedCob k 0) ≅
      ⟨stateSmoothing hD' (extendedState o' τ B)⟩ :=
  UndottedCob.relabelIso (h.circleEquiv hD hD' B) (Cobordism.matching_eq_of_isEmpty _ _)

omit [Fintype O] [LinearOrder O] in
/-- The renaming cylinders are the surface of the points. -/
theorem iso_hom_eq_pointSurface (B : Finset O) :
    (h.iso k hD hD' B).hom =
      pointSurface k hD hD' (extendedState o σ B) (extendedState o' τ B) fun p q => q = φ p :=
  (pointSurface_eq_relabel k hD hD' φ _ _ (h.circleEquiv_closedCircleOf hD hD' B)).symm

/-- The renaming cylinders of the blocks. -/
def blockIso : blockStates o k hD σ ≅ blockStates o' k hD' τ :=
  Mat_.diagonalIso fun B => h.iso k hD hD' B

/-- The renaming cylinders commute with the edges of the blocks. -/
theorem blockEntry_comp_blockIso :
    blockEntry o k hD σ σ ≫ (h.blockIso k hD hD').hom =
      (h.blockIso k hD hD').hom ≫ blockEntry o' k hD' τ τ := by
  refine blockEntry_comp_diagonal h.outer h.outer' fun B i hi => ?_
  refine (UndottedCob.ofCobordism_comp _ _ (isUndotted_stateSaddle hD _)
    (UndottedCob.isUndotted_relabel _ _)).trans (Eq.trans ?_
    (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
      (isUndotted_stateSaddle hD' _)).symm)
  refine Subtype.ext (congrArg (localClass _) (relabel_comp_stateSaddle_of_agree hD hD'
    (joinState_covBy_insert h.outer hi) (joinState_covBy_insert h.outer' hi) _
    (h.circleEquiv_closedCircleOf hD hD' B) _
    (h.circleEquiv_closedCircleOf hD hD' (insert i B))
    (fun q => (h.cover q).imp fun p hp => ⟨hp _, hp _⟩) _ _).symm)

end FollowsBlock

end Canon.LinkHomology
