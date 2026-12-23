/-
Moves of linked triangulations and of their marks.
-/
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy
import Mathlib.Logic.Relation

/-!
# Moves of linked triangulations and of their marks

The moves of linked triangulations are isotopies and the steps of a relation `R`, the flips and
bubbles. These steps fix every free vertex as a point, so a mark, that is a free vertex, is
carried by the last stage of an isotopy and kept by a step of `R`. Without free vertices the
moves are the steps of `SpineCalculus.IsHMoveConnected`.

## Main definitions

* `SpineCalculus.LinkedTriangulation.IsStepRelation R`: what is asked of the flips and bubbles.
* `SpineCalculus.LinkedTriangulation.Move R`: isotopies and steps of `R`.
* `SpineCalculus.LinkedTriangulation.Marked`: linked triangulations with a free vertex marked.
* `SpineCalculus.LinkedTriangulation.MarkedMove R`: moves with the mark carried along.

## Main statements

* `SpineCalculus.LinkedTriangulation.isHMoveConnected_of_eqvGen`: H-triangulations joined by moves
  without free vertices are connected by H-moves.
-/

open TuraevViro Relation
open scoped unitInterval

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- The properties of flips and bubbles used by the induction: free vertices are kept as points,
the link changes by an ambient isotopy, and without free vertices a step is a chain of H-steps in
either direction. -/
structure IsStepRelation (R : LinkedTriangulation M → LinkedTriangulation M → Prop) : Prop where
  /-- The free vertices are the same points. -/
  isFree_iff : ∀ {X Y}, R X Y → ∀ p, Y.IsFree p ↔ X.IsFree p
  /-- The links are ambient isotopic. -/
  ambientIsotopic : ∀ {X Y}, R X Y → Knot.AmbientIsotopic X.carrier Y.carrier
  /-- Without free vertices a step is a chain of H-steps. -/
  isHStep : ∀ {X Y} (hX : X.level = 0) (hY : Y.level = 0) {L : Set M}, R X Y →
    Knot.AmbientIsotopic L X.carrier →
      ReflTransGen (IsHStep L) ⟨_, X.toHTriangulation hX⟩ ⟨_, Y.toHTriangulation hY⟩
  /-- So is a step read backwards. -/
  isHStep_back : ∀ {X Y} (hX : X.level = 0) (hY : Y.level = 0) {L : Set M}, R Y X →
    Knot.AmbientIsotopic L X.carrier →
      ReflTransGen (IsHStep L) ⟨_, X.toHTriangulation hX⟩ ⟨_, Y.toHTriangulation hY⟩

variable (R : LinkedTriangulation M → LinkedTriangulation M → Prop)

/-- A move: an isotopy or a step of `R`. -/
def Move (X Y : LinkedTriangulation M) : Prop :=
  X.IsIsotopicTo Y ∨ R X Y

/-- A linked triangulation with one of its free vertices marked. -/
structure Marked (M : Type*) [TopologicalSpace M] where
  /-- The linked triangulation. -/
  base : LinkedTriangulation M
  /-- The marked vertex. -/
  mark : M
  /-- The marked vertex is free. -/
  isFree : base.IsFree mark

/-- A move with its effect on the mark: an isotopy carries it by its last stage, a step of `R`
keeps it. -/
def MarkedMove (P Q : Marked M) : Prop :=
  (∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
      Nonempty (Carrying (h 1) P.base Q.base) ∧ h 1 P.mark = Q.mark) ∨
    R P.base Q.base ∧ P.mark = Q.mark

variable {R}

/-- A move with its mark is a move. -/
theorem MarkedMove.move {P Q : Marked M} (h : MarkedMove R P Q) : Move R P.base Q.base :=
  h.imp (fun ⟨g, hc, h0, hC, _⟩ => ⟨g, hc, h0, hC⟩) And.left

/-- Moves for a smaller relation are moves. -/
theorem Move.mono {R' : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (h : ∀ X Y, R X Y → R' X Y) {X Y : LinkedTriangulation M} (hm : Move R X Y) : Move R' X Y :=
  hm.imp id (h X Y)

/-- Marked moves for a smaller relation are marked moves. -/
theorem MarkedMove.mono {R' : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (h : ∀ X Y, R X Y → R' X Y) {P Q : Marked M} (hm : MarkedMove R P Q) : MarkedMove R' P Q :=
  hm.imp id fun hr => ⟨h _ _ hr.1, hr.2⟩

/-- Every positive level has a mark. -/
theorem exists_marked {X : LinkedTriangulation M} (h : 0 < X.level) :
    ∃ P : Marked M, P.base = X := by
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  exact ⟨⟨X, p, hp⟩, rfl⟩

/-- A mark goes forward along a move. -/
theorem exists_markedMove (hR : IsStepRelation R) {P : Marked M} {Y : LinkedTriangulation M}
    (h : Move R P.base Y) : ∃ Q : Marked M, Q.base = Y ∧ MarkedMove R P Q := by
  rcases h with ⟨g, hc, h0, ⟨C⟩⟩ | h
  · exact ⟨⟨Y, g 1 P.mark, C.isFree_apply P.isFree⟩, rfl,
      Or.inl ⟨g, hc, h0, ⟨C⟩, rfl⟩⟩
  · exact ⟨⟨Y, P.mark, (hR.isFree_iff h _).2 P.isFree⟩, rfl, Or.inr ⟨h, rfl⟩⟩

/-- A mark goes back along a move. -/
theorem exists_markedMove_back (hR : IsStepRelation R) {Q : Marked M} {X : LinkedTriangulation M}
    (h : Move R X Q.base) : ∃ P : Marked M, P.base = X ∧ MarkedMove R P Q := by
  rcases h with ⟨g, hc, h0, ⟨C⟩⟩ | h
  · exact ⟨⟨X, (g 1).symm Q.mark, C.symm.isFree_apply Q.isFree⟩, rfl,
      Or.inl ⟨g, hc, h0, ⟨C⟩, (g 1).apply_symm_apply _⟩⟩
  · exact ⟨⟨X, Q.mark, (hR.isFree_iff h _).1 Q.isFree⟩, rfl, Or.inr ⟨h, rfl⟩⟩

/-- Moves keep the level. -/
theorem Move.level_eq (hR : IsStepRelation R) {X Y : LinkedTriangulation M} (h : Move R X Y) :
    X.level = Y.level := by
  rcases h with h | h
  · exact h.level_eq.symm
  · exact congrArg Set.ncard (Set.ext fun p => (hR.isFree_iff h p).symm)

/-- Moves keep the isotopy class of the link. -/
theorem Move.ambientIsotopic (hR : IsStepRelation R) {X Y : LinkedTriangulation M}
    (h : Move R X Y) : Knot.AmbientIsotopic X.carrier Y.carrier :=
  h.elim (fun h => h.ambientIsotopic) hR.ambientIsotopic

/-- Linked triangulations joined by moves have the same level and isotopic links. -/
theorem level_eq_and_ambientIsotopic_of_eqvGen (hR : IsStepRelation R)
    {X Y : LinkedTriangulation M} (h : EqvGen (Move R) X Y) :
    X.level = Y.level ∧ Knot.AmbientIsotopic X.carrier Y.carrier := by
  induction h with
  | rel _ _ h => exact ⟨Move.level_eq hR h, Move.ambientIsotopic hR h⟩
  | refl => exact ⟨rfl, Knot.AmbientIsotopic.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- Moves without free vertices give chains of H-steps in both directions. -/
theorem reflTransGen_isHStep_of_eqvGen (hR : IsStepRelation R) {L : Set M}
    {X Y : LinkedTriangulation M} (h : EqvGen (Move R) X Y) :
    ∀ (hX : X.level = 0) (hY : Y.level = 0), Knot.AmbientIsotopic L X.carrier →
      ReflTransGen (IsHStep L) ⟨_, X.toHTriangulation hX⟩ ⟨_, Y.toHTriangulation hY⟩ ∧
        ReflTransGen (IsHStep L) ⟨_, Y.toHTriangulation hY⟩ ⟨_, X.toHTriangulation hX⟩ := by
  induction h with
  | rel X Y h =>
    intro hX hY hL
    have hL' := hL.trans (Move.ambientIsotopic hR h)
    rcases h with h | h
    · exact ⟨.single ⟨⟨hL, hL'⟩, Or.inl (h.isIsotopic hX hY)⟩,
        .single ⟨⟨hL', hL⟩, Or.inl (h.symm.isIsotopic hY hX)⟩⟩
    · exact ⟨hR.isHStep hX hY h hL, hR.isHStep_back hY hX h hL'⟩
  | refl => exact fun _ _ _ => ⟨.refl, .refl⟩
  | symm X Y h ih =>
    intro hX hY hL
    exact (ih hY hX (hL.trans (level_eq_and_ambientIsotopic_of_eqvGen hR h).2.symm)).symm
  | trans X Y Z h h' ih ih' =>
    intro hX hZ hL
    obtain ⟨hl, hi⟩ := level_eq_and_ambientIsotopic_of_eqvGen hR h
    obtain ⟨h1, h2⟩ := ih hX (hl.symm.trans hX) hL
    obtain ⟨h3, h4⟩ := ih' (hl.symm.trans hX) hZ (hL.trans hi)
    exact ⟨h1.trans h3, h4.trans h2⟩

/-- An H-triangulation is, with its link, that of its linked triangulation. -/
theorem sigma_toHTriangulation_ofHTriangulation {L : Set M} (H : HTriangulation M L)
    (hL : L.Nonempty) :
    (⟨_, (ofHTriangulation H hL).toHTriangulation (level_ofHTriangulation H hL)⟩ :
      Σ L' : Set M, HTriangulation M L') = ⟨L, H⟩ := by
  obtain ⟨tri, qr, edges, two, hu⟩ := H
  subst hu
  rfl

/-- H-triangulations whose linked triangulations are joined by moves are connected by H-moves. -/
theorem isHMoveConnected_of_eqvGen (hR : IsStepRelation R) {L L₁ L₂ : Set M}
    (H₁ : HTriangulation M L₁) (H₂ : HTriangulation M L₂) (h₁ : Knot.AmbientIsotopic L L₁)
    (h₂ : Knot.AmbientIsotopic L L₂) (hne₁ : L₁.Nonempty) (hne₂ : L₂.Nonempty)
    (h : EqvGen (Move R) (ofHTriangulation H₁ hne₁) (ofHTriangulation H₂ hne₂)) :
    IsHMoveConnected L H₁ H₂ := by
  refine ⟨⟨h₁, h₂⟩, ?_⟩
  rw [← sigma_toHTriangulation_ofHTriangulation H₁ hne₁,
    ← sigma_toHTriangulation_ofHTriangulation H₂ hne₂]
  exact (reflTransGen_isHStep_of_eqvGen hR h _ _
    (by rwa [carrier_ofHTriangulation])).1

end SpineCalculus.LinkedTriangulation
