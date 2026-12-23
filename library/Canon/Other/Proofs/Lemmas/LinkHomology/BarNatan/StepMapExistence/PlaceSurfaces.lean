import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ExtendedSpanned
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.PlaceMatch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleInvariance

/-!
# Matched states as surfaces of linked points, and rows of blocks listed in layers

The isomorphism of states matched by maps of places is the surface that links each point to its
image. A map into one block of one layer, put among all states, has its entries at the states of
that block, with the sign of the block.
-/

noncomputable section

namespace CategoryTheory.Mat_

open Limits

/-- The rows of a map out of a formal direct sum, restricted to one summand. -/
theorem sigmaBicone_ι_comp_apply {C : Type*} [Category C] [Preadditive C] {κ : Type} [Fintype κ]
    [DecidableEq κ] (F : κ → Mat_ C) {N : Mat_ C} (G : (sigmaBicone F).pt ⟶ N) (a : κ)
    (i : (F a).ι) (j : N.ι) : ((sigmaBicone F).ι a ≫ G) i j = G ⟨a, i⟩ j := by
  refine (comp_apply_of_unique_left ((sigmaBicone F).ι a) G ⟨a, i⟩ fun z hz =>
    dif_neg (Ne.symm hz)).trans ?_
  refine (congrArg (· ≫ G ⟨a, i⟩ j) (dif_pos rfl)).trans ?_
  exact (congrArg (· ≫ G ⟨a, i⟩ j) (Category.comp_id _)).trans (Category.id_comp _)

end CategoryTheory.Mat_

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan CategoryTheory

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {κ : Type} [Fintype κ] [DecidableEq κ] {k : Type*} [CommRing k]

omit [Fintype O] in
/-- Outer crossings that come first in their order carry no sign. -/
theorem blockSign_eq_zero {σ : Finset (Fin D.numCrossings)} (ho : StrictMono o)
    (hlt : ∀ i, ∀ x ∈ σ, o i < x) (B : Finset O) : blockSign o σ B = 0 := by
  have h₁ : ((B ×ˢ B).filter fun x => x.1 < x.2 ∧ o x.2 < o x.1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm (ho h.1) h.2
  have h₂ : ((B ×ˢ σ).filter fun x => x.2 < o x.1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx h => lt_asymm (hlt x.1 _ (Finset.mem_product.1 hx).2) h
  simp [blockSign, h₁, h₂]

variable {hD : D.IsPlanar} {L : Bool → κ → Finset (Fin D.numCrossings)}
  (h : Function.Bijective fun x : (_ : Bool) × (_ : κ) × Finset O =>
    D.joinState o (L x.1 x.2.1) x.2.2) {j : Bool} {q : κ} {X : Finset O → UndottedCob k b}
  (φ : ∀ B, X B ⟶ ⟨stateSmoothing hD (D.joinState o (L j q) B)⟩) (B : Finset O)

/-- The entry of a map into one block of one layer at the state of that block. -/
theorem diagonal_comp_layer_ι (hB : blockSign o (L j q) B = 0) :
    (Mat_.diagonal φ ≫ (layerStates o k hD (L j)).ι q ≫ (layeredSplitting k hD h).ι j) B
      (D.joinState o (L j q) B) = φ B := by
  refine (Mat_.diagonal_comp φ _ B _).trans ?_
  refine (congrArg (φ B ≫ ·) ?_).trans (Category.comp_id (φ B))
  refine (Mat_.sigmaBicone_ι_comp_apply _ ((layeredSplitting k hD h).ι j) q B _).trans ?_
  refine (dif_pos rfl).trans ?_
  simp only [negOnePowIso, hB, pow_zero]
  exact (congrArg (fun f => f ≫ eqToHom _) (one_smul k _)).trans (Category.id_comp _)

/-- A map into one block of one layer has no entries at other states. -/
theorem diagonal_comp_layer_ι_of_ne {S : Finset (Fin D.numCrossings)}
    (hS : D.joinState o (L j q) B ≠ S) :
    (Mat_.diagonal φ ≫ (layerStates o k hD (L j)).ι q ≫ (layeredSplitting k hD h).ι j) B S = 0 := by
  refine (Mat_.diagonal_comp φ
    ((layerStates o k hD (L j)).ι q ≫ (layeredSplitting k hD h).ι j) B S).trans ?_
  refine (congrArg (φ B ≫ ·) ?_).trans Limits.comp_zero
  refine (Mat_.sigmaBicone_ι_comp_apply _ ((layeredSplitting k hD h).ι j) q B S).trans ?_
  refine dif_neg ?_
  exact hS

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- Surfaces whose links join the same circles are equal. -/
theorem pointSurface_congr {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {R R' : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (h : ∀ p q, R p q → ∃ p' q', R' p' q' ∧ closedCircleOf hD B p' = closedCircleOf hD B p ∧
      closedCircleOf hD' B' q' = closedCircleOf hD' B' q)
    (h' : ∀ p q, R' p q → ∃ p' q', R p' q' ∧ closedCircleOf hD B p' = closedCircleOf hD B p ∧
      closedCircleOf hD' B' q' = closedCircleOf hD' B' q) :
    pointSurface k hD hD' B B' R = pointSurface k hD hD' B B' R' := by
  unfold pointSurface
  congr 2
  funext C C'
  refine propext ⟨?_, ?_⟩ <;> rintro ⟨p, q, hpq, rfl, rfl⟩
  exacts [h p q hpq, h' p q hpq]

/-- Linking each point with itself is the identity. -/
theorem pointSurface_eq_id (B : Finset (Fin D.numCrossings)) :
    pointSurface k hD hD B B Eq = 𝟙 (⟨stateSmoothing hD B⟩ : UndottedCob k 0) := by
  rw [show (Eq : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop) =
    fun p q => q = id p from funext fun p => funext fun q => propext eq_comm]
  refine (pointSurface_eq_relabel k hD hD id (Equiv.refl _) rfl fun _ => rfl).trans ?_
  exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _))

variable {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings}
  {o' : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings}
  {σ : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings)}
  {σ' : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings)}
  {f : (VirtualTangleDiagram.ofLinkDiagram D).Place → (VirtualTangleDiagram.ofLinkDiagram D').Place}
  {g : (VirtualTangleDiagram.ofLinkDiagram D').Place → (VirtualTangleDiagram.ofLinkDiagram D).Place}

/-- Matched states rename the circles along a map of points that agrees on the circles with the
maps of places. -/
theorem circleEquiv_closedCircleOf (h : PlaceEquiv o o' σ σ' f g) (B : Finset O)
    (φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram)
    (hφ : ∀ x y, f (inl x) = inl y →
      markedCircle (φ (inl x)) (extendedState o' σ' B) =
        markedCircle (inl y) (extendedState o' σ' B))
    (hfree : ∀ j, φ (inr j) = inr (finCongr h.numFreeCircles_eq j))
    (p : MarkedPoint D.toUnorientedDiagram) :
    ((h.localMatch.circleEquiv hD hD' B).trans (Equiv.sumEmpty _ _))
        (closedCircleOf hD (extendedState o σ B) p) =
      closedCircleOf hD' (extendedState o' σ' B) (φ p) := by
  rcases p with x | j
  · obtain ⟨K', e, hK'⟩ := h.circleEquiv_inl hD hD' B
      (x := inl x) (K := ⟨_, mem_circleSet_iff.2 ⟨inl x, rfl, fun i => i.elim0⟩⟩) rfl
    show Equiv.sumEmpty _ _ (h.localMatch.circleEquiv hD hD' B (inl _)) = _
    rw [show h.localMatch.circleEquiv hD hD' B (inl _) = _ from e]
    show inl K' = _
    obtain ⟨y | i, hy⟩ : ∃ y, f (inl x) = y := ⟨_, rfl⟩
    · refine Eq.trans ?_ ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 (hφ x y hy)).symm
      refine congrArg inl (Subtype.ext ?_)
      rw [hK', hy]
    · exact i.elim0
  · show Equiv.sumEmpty _ _ (h.localMatch.circleEquiv hD hD' B (inr j)) = _
    refine (congrArg (Equiv.sumEmpty _ _) (h.circleEquiv_inr hD hD' B j)).trans ?_
    exact (congrArg (closedCircleOf hD' (extendedState o' σ' B)) (hfree j)).symm

/-- States matched by maps of places are identified by the surface of a map of points that agrees
with them on the circles. -/
theorem iso₀_hom_eq_pointSurface (h : PlaceEquiv o o' σ σ' f g) (B : Finset O)
    (φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram)
    (hφ : ∀ x y, f (inl x) = inl y →
      markedCircle (φ (inl x)) (extendedState o' σ' B) =
        markedCircle (inl y) (extendedState o' σ' B))
    (hfree : ∀ j, φ (inr j) = inr (finCongr h.numFreeCircles_eq j)) :
    (h.localMatch.iso₀ (k := k) hD hD' B).hom =
      pointSurface k hD hD' (extendedState o σ B) (extendedState o' σ' B) fun p q => q = φ p :=
  (pointSurface_eq_relabel k hD hD' φ _ _
    (circleEquiv_closedCircleOf hD hD' h B φ hφ hfree)).symm

include hD in
/-- Slots on one path of a local state are on one circle in each of its states. -/
theorem markedCircle_eq_of_local (B : Finset O) {x y : Fin D.numCrossings × Fin 4}
    (h : (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram.localSetoid o σ
      (inl x) (inl y)) :
    markedCircle (inl x) (extendedState o σ B) = markedCircle (inl y) (extendedState o σ B) :=
  (closedCircleOf_eq_iff_markedCircle hD (inl x) (inl y)).1
    (congrArg inl (Subtype.ext (closure_eq_of_stateSetoid (localSetoid_le_stateSetoid B h))))

include hD in
/-- A closed path of a local state is a circle by itself. -/
theorem markedCircle_ne_of_closed (hσ : ∀ i, o i ∉ σ) (B : Finset O)
    {x y : Fin D.numCrossings × Fin 4}
    (hy : ∀ w, ¬(VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram.localSetoid
      o σ (inl y) ((VirtualTangleDiagram.ofLinkDiagram D).outerPlace o w))
    (h : ¬(VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram.localSetoid o σ
      (inl y) (inl x)) :
    markedCircle (inl x) (extendedState o σ B) ≠ markedCircle (inl y) (extendedState o σ B) :=
  fun e => h ((stateSetoid_iff_of_closed hσ B hy).1
    (((VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram.mem_stateClass_iff
      _).1 ((closedCircleOf_inl_eq_iff hD y x).1
        ((closedCircleOf_eq_iff_markedCircle hD (inl y) (inl x)).2 e.symm))))

end Canon.LinkHomology
