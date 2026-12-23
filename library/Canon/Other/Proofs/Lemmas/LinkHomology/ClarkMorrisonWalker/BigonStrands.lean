import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonCorners
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SeamRegions
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SwitchCount

/-!
# The strands at a second move

A run of the new diagram through the bigon is an edge or a free circle of the old one, so the
points of both ends of a surface of the move stand over strands of the old diagram. When the two
passes are joined, the curves are two copies of each strand, made one where the strand is cut, and
the two sides of the bigon.

## Main results

* `ClarkMorrisonWalker.BigonPoints.baseCurves_eq`;
* `ClarkMorrisonWalker.BigonPoints.pieces_sup_join`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.BigonPoints

open LinkHomology Function Sum Relation UnorientedDiagram ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D') (B : Finset (Fin D.numCrossings))

/-- The run of a point through the bigon. -/
def runClass : MarkedPoint D'.toUnorientedDiagram →
    Quotient (generatedSetoid D'.edge M.runStep) ⊕ Fin D'.numFreeCircles :=
  Sum.map (Quotient.mk _) id

/-- A run reaches only the two ends of one edge of the old diagram, or one free circle. -/
theorem runClass_identify_cases {p p' : MarkedPoint D.toUnorientedDiagram}
    (h : runClass M (M.identify p) = runClass M (M.identify p')) :
    p = p' ∨ ∃ y, p = inl y ∧ p' = inl (D.edge y) := by
  have ha : M.crossingA ∉ ({M.crossingB} : Finset (Fin D'.numCrossings)) := by
    simp [M.crossingA_ne_crossingB]
  have hb : M.crossingB ∈ ({M.crossingB} : Finset (Fin D'.numCrossings)) :=
    Finset.mem_singleton_self _
  have hmixed : ∀ y k, runClass M (M.identify (inl y)) ≠ runClass M (M.identify (inr k)) := by
    intro y k e
    change (inl _ : _ ⊕ _) = runClass M (M.freeCircle k) at e
    rcases hk : M.freeCircle k with x | i <;> rw [hk] at e
    · exact M.isLost_freeCircle hk y (Setoid.symm' _ (Quotient.exact (inl_injective e)))
    · exact inl_ne_inr e
  rcases p with y | k <;> rcases p' with y' | k'
  · have hne : ∀ i : Fin 4, 1 - i ≠ i := by decide
    have hfix : ∀ x, M.runStep x = x ↔
        x ∈ Set.range (Prod.map M.old (id : Fin 4 → Fin 4)) := fun x => by
      refine ⟨fun e => ?_, fun ⟨z, hz⟩ => hz ▸ runStep_old M z⟩
      by_contra hx
      have hn : x.1 ∈ ({M.crossingA, M.crossingB} : Finset _) :=
        not_not.1 (mt (M.isErasure.mem_range_map x).2 hx)
      obtain ⟨i, rfl | rfl⟩ := exists_aSlot M (x := x) (by simpa using hn)
      · rw [(runStep_aSlot M i).1] at e
        exact hne i (add_left_cancel (congrArg Prod.snd e))
      · rw [(runStep_aSlot M i).2, across_aSlot, across_aSlot] at e
        exact hne i (sub_right_injective (congrArg Prod.snd e))
    rcases IsStopAt.eq_or_eq_of_run M.isErasure.map_injective D'.edge_edge D'.edge_ne
      ((M.isStopAt_runStep ha hb).involutive (D'.smoothPartner_involutive _)) hfix
      M.runRel_edge D.edge_ne y y' (Quotient.exact (inl_injective h)) with rfl | rfl
    exacts [.inl rfl, .inr ⟨y, rfl, rfl⟩]
  · exact absurd h (hmixed y k')
  · exact absurd h.symm (hmixed y' k)
  · refine .inl (congrArg inr (M.freeCircle_injective (a₁ := k) (a₂ := k') ?_))
    change runClass M (M.freeCircle k) = runClass M (M.freeCircle k') at h
    show markedCircle (M.freeCircle k) {M.crossingB} = markedCircle (M.freeCircle k') {M.crossingB}
    rcases hk : M.freeCircle k with x | i <;> rcases hk' : M.freeCircle k' with x' | i' <;>
      rw [hk, hk'] at h
    · exact (markedCircle_inl_eq_iff _).2
        ((M.isStopAt_runStep ha hb).le (Quotient.exact (inl_injective h)))
    · exact absurd h inl_ne_inr
    · exact absurd h inr_ne_inl
    · obtain rfl : i = i' := inr_injective h
      rfl

/-- Every point is on the run of an old one. -/
theorem exists_runClass (q : MarkedPoint D'.toUnorientedDiagram) :
    ∃ p, runClass M (M.identify p) = runClass M q := by
  have ha : M.crossingA ∉ ({M.crossingB} : Finset (Fin D'.numCrossings)) := by
    simp [M.crossingA_ne_crossingB]
  have hb : M.crossingB ∈ ({M.crossingB} : Finset (Fin D'.numCrossings)) :=
    Finset.mem_singleton_self _
  obtain ⟨p, hp⟩ := M.exists_identify q
  have hp' := hp _ ha hb
  rcases q with x | i
  · by_cases hx : M.IsLost x
    · refine ⟨p, ?_⟩
      rcases hi : M.identify p with z | j <;> rw [hi] at hp'
      · exact congrArg inl (Quotient.sound (Setoid.symm' _
          ((M.stateSetoid_of_isLost ha hb hx).1 ((markedCircle_inl_eq_iff _).1 hp'))))
      · exact absurd hp'.symm (markedCircle_inr_ne_inl _ _ _)
    · simp only [IsLost, not_forall, not_not] at hx
      obtain ⟨z, hz⟩ := hx
      exact ⟨inl z, congrArg inl (Quotient.sound (Setoid.symm' _ hz))⟩
  · exact ⟨p, by rw [(markedCircle_inr_eq_iff _).1 hp']⟩

/-- A strand of the old diagram, cut at the disoriented crossings of the state. -/
abbrev Strand : Type :=
  Quotient (cutSetoid D (IsDisorientedAt D B))

/-- The strand below a point of the new diagram. -/
def strandBelow (q : MarkedPoint D'.toUnorientedDiagram) : Strand B :=
  Quotient.mk _ (exists_runClass M q).choose

theorem strandBelow_eq {q : MarkedPoint D'.toUnorientedDiagram}
    {p : MarkedPoint D.toUnorientedDiagram} (h : runClass M (M.identify p) = runClass M q) :
    strandBelow M B q = Quotient.mk _ p := by
  rcases runClass_identify_cases M ((exists_runClass M q).choose_spec.trans h.symm) with
    e | ⟨y, ey, ep⟩
  · exact congrArg _ e
  · rw [strandBelow, ey, ep]
    exact Quotient.sound (cutSetoid_edge y)

theorem strandBelow_congr {q q' : MarkedPoint D'.toUnorientedDiagram}
    (h : runClass M q = runClass M q') : strandBelow M B q = strandBelow M B q' :=
  strandBelow_eq M B ((exists_runClass M q').choose_spec.trans h.symm)

theorem strandBelow_identify (p : MarkedPoint D.toUnorientedDiagram) :
    strandBelow M B (M.identify p) = Quotient.mk _ p :=
  strandBelow_eq M B rfl

theorem not_isInnerPoint_old (y : Fin D.numCrossings × Fin 4) :
    ¬M.IsInnerPoint (inl (Prod.map M.old id y)) := by
  rintro ⟨x, hx, hx'⟩
  obtain rfl := inl_injective hx
  exact M.not_isInner_old y.1 y.2 hx'

/-- The entrance beside an end of a side, and every other point itself. -/
def retract : MarkedPoint D'.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  Sum.map (fun x => if M.IsInner x then M.runStep x else x) id

theorem retract_of_not {q : MarkedPoint D'.toUnorientedDiagram} (h : ¬M.IsInnerPoint q) :
    retract M q = q := by
  rcases q with x | i
  · exact congrArg inl (if_neg fun hx => h ⟨x, rfl, hx⟩)
  · rfl

theorem runClass_retract (q : MarkedPoint D'.toUnorientedDiagram) :
    runClass M (retract M q) = runClass M q := by
  rcases q with x | i
  · show (inl (Quotient.mk _ (if M.IsInner x then M.runStep x else x)) : _ ⊕ _) =
      inl (Quotient.mk _ x)
    split
    · exact congrArg inl (Quotient.sound (Setoid.symm' _ (.rel _ _ (.inr rfl))))
    · rfl
  · rfl

theorem not_isInnerPoint_retract (q : MarkedPoint D'.toUnorientedDiagram) :
    ¬M.IsInnerPoint (retract M q) := by
  rintro ⟨z, hz, hz'⟩
  rcases q with x | i
  · simp only [retract, Sum.map_inl, inl.injEq] at hz
    subst hz
    by_cases hx : M.IsInner x
    · rw [if_pos hx] at hz'
      have hnew : x.1 = M.crossingA ∨ x.1 = M.crossingB := by
        rcases hx with rfl | rfl | rfl | rfl <;> simp
      exact ((runStep_new M hnew).2.2 hx).2 hz'
    · rw [if_neg hx] at hz'
      exact hx hz'
  · simp [retract] at hz

/-- Steps of the boundary curves: the oriented arcs where a crossing is uncut, up and down at the
cut ones, and across the bigon at its corners. -/
def crossStep : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) →
    (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)
  | .inl y => if IsDisorientedAt D B y.1 then inr (Prod.map M.old id y)
      else inl (orientedPartner D y)
  | .inr x => if h : ∃ y, Prod.map M.old id y = x then
      if IsDisorientedAt D B h.choose.1 then inl h.choose
      else inr (orientedPartner D' x)
    else inr (across M x)

/-- The same, staying at the entrances. -/
def stopStep (z : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) :=
  if Sum.elim (fun _ => False) (IsEntrance M) z then z else crossStep M B z

theorem crossStep_old (y : Fin D.numCrossings × Fin 4) :
    crossStep M B (inr (Prod.map M.old id y)) = if IsDisorientedAt D B y.1 then inl y
      else inr (Prod.map M.old id (orientedPartner D y)) := by
  have h : ∃ y', Prod.map M.old (id : Fin 4 → Fin 4) y' = Prod.map M.old id y := ⟨y, rfl⟩
  rw [crossStep, dif_pos h, M.isErasure.map_injective h.choose_spec, orientedPartner_old]

theorem crossStep_new {x : Fin D'.numCrossings × Fin 4}
    (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) :
    crossStep M B (inr x) = inr (across M x) := by
  refine dif_neg ?_
  rintro ⟨y, rfl⟩
  exact hx.elim (M.old_ne_crossingA y.1) (M.old_ne_crossingB y.1)

theorem old_or_new (x : Fin D'.numCrossings × Fin 4) :
    (∃ y, Prod.map M.old id y = x) ∨ x.1 = M.crossingA ∨ x.1 = M.crossingB :=
  (eq_old_or_new M x.1).imp_left fun ⟨d, hd⟩ => ⟨(d, x.2), Prod.ext hd rfl⟩

theorem crossStep_involutive : Involutive (crossStep M B) := by
  rintro (y | x)
  · by_cases h : IsDisorientedAt D B y.1
    · rw [crossStep, if_pos h, crossStep_old, if_pos h]
    · have e : crossStep M B (inl y) = inl (orientedPartner D y) := if_neg h
      rw [e, crossStep, if_neg (show ¬IsDisorientedAt D B (orientedPartner D y).1 from h),
        orientedPartner_involutive y]
  · rcases old_or_new M x with ⟨y, rfl⟩ | hx
    · by_cases h : IsDisorientedAt D B y.1
      · rw [crossStep_old, if_pos h, crossStep, if_pos h]
      · rw [crossStep_old, if_neg h, crossStep_old,
          if_neg (show ¬IsDisorientedAt D B (orientedPartner D y).1 from h),
          orientedPartner_involutive y]
    · rw [crossStep_new M B hx, crossStep_new M B (across_new M hx), across_across]

theorem crossStep_ne (z) : crossStep M B z ≠ z := by
  rcases z with y | x
  · by_cases h : IsDisorientedAt D B y.1 <;> simp [crossStep, h, orientedPartner_ne]
  · rcases old_or_new M x with ⟨y, rfl⟩ | hx
    · rw [crossStep_old]
      split_ifs
      · exact inl_ne_inr
      · exact inr_injective.ne (M.isErasure.map_injective.ne (orientedPartner_ne y))
    · rw [crossStep_new M B hx]
      exact inr_injective.ne (across_ne M hx)

/-- The steps change the orientation read against the one of the lower end. -/
theorem colour_crossStep (z) :
    Sum.elim D.isOutgoing (fun x => !D'.isOutgoing x) (crossStep M B z) =
      !Sum.elim D.isOutgoing (fun x => !D'.isOutgoing x) z := by
  rcases z with y | x
  · by_cases h : IsDisorientedAt D B y.1 <;>
      simp [crossStep, h, isOutgoing_old, isOutgoing_orientedPartner]
  · rcases old_or_new M x with ⟨y, rfl⟩ | hx
    · rw [crossStep_old]
      split_ifs <;> simp [isOutgoing_old, isOutgoing_orientedPartner]
    · simp [crossStep_new M B hx, isOutgoing_across M hx]

theorem isStopAt_stopStep : IsStopAt (crossStep M B) (stopStep M B)
    (fun x : {x // IsEntrance M x} => inr x.1) where
  kept x := if_pos x.2
  other z hz := if_neg (by
    rcases z with y | x
    · exact id
    · exact fun h => hz ⟨⟨x, h⟩, rfl⟩)
  map_kept x := ⟨⟨_, isEntrance_across M x.2⟩, (crossStep_new M B x.2.1).symm⟩

/-- The pieces of the boundary curves that edges and steps off the entrances make. -/
def pieceClass : EndPoint D D' →
    Quotient (generatedSetoid (Sum.map D.edge D'.edge) (stopStep M B)) ⊕
      (Fin D.numFreeCircles ⊕ Fin D'.numFreeCircles)
  | .inl (.inl y) => inl (Quotient.mk _ (inl y))
  | .inr (.inl x) => inl (Quotient.mk _ (inr x))
  | .inl (.inr k) => inr (inl k)
  | .inr (.inr k) => inr (inr k)

/-- The pieces, as classes of points. -/
def pieces : Setoid (EndPoint D D') :=
  Setoid.ker (pieceClass M B)

theorem pieces_le {s : Setoid (EndPoint D D')}
    (hf : ∀ u, s (Sum.map inl inl u) (Sum.map inl inl (Sum.map D.edge D'.edge u)))
    (hh : ∀ u, s (Sum.map inl inl u) (Sum.map inl inl (stopStep M B u))) : pieces M B ≤ s := by
  have hle : generatedSetoid (Sum.map D.edge D'.edge) (stopStep M B) ≤
      s.comap (Sum.map inl inl) := Setoid.eqvGen_le (by
    rintro u v (rfl | rfl)
    exacts [hf u, hh u])
  intro z z' h
  change pieceClass M B z = pieceClass M B z' at h
  rcases z with (y | k) | (x | k) <;> rcases z' with (y' | k') | (x' | k') <;>
    simp only [pieceClass, reduceCtorEq, inl.injEq, inr.injEq] at h
  all_goals first | exact hle (Quotient.exact h) | (subst h; exact s.refl _)

theorem pieces_edge (u : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    pieces M B (Sum.map inl inl u) (Sum.map inl inl (Sum.map D.edge D'.edge u)) := by
  have h : generatedSetoid (Sum.map D.edge D'.edge) (stopStep M B) u
      (Sum.map D.edge D'.edge u) := .rel _ _ (.inl rfl)
  rcases u with y | x <;> exact congrArg inl (Quotient.sound h)

theorem pieces_step (u : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    pieces M B (Sum.map inl inl u) (Sum.map inl inl (stopStep M B u)) := by
  have h : generatedSetoid (Sum.map D.edge D'.edge) (stopStep M B) u (stopStep M B u) :=
    .rel _ _ (.inr rfl)
  have key : ∀ v, pieceClass M B (Sum.map inl inl v) = inl (Quotient.mk _ v) := by
    rintro (y | x) <;> rfl
  exact (key u).trans ((congrArg inl (Quotient.sound h)).trans (key _).symm)

theorem pieces_lower {p p' : MarkedPoint D.toUnorientedDiagram}
    (h : cutSetoid D (IsDisorientedAt D B) p p') : pieces M B (inl p) (inl p') := by
  refine (show cutSetoid D (IsDisorientedAt D B) ≤ (pieces M B).comap inl from
    cutSetoid_le_iff.2 ⟨fun x => pieces_edge M B (inl x), fun x hx => ?_⟩) h
  have := pieces_step M B (inl x)
  rwa [show stopStep M B (inl x) = inl (orientedPartner D x) from (if_neg id).trans (if_neg hx)]
    at this

theorem pieces_vertical {y : Fin D.numCrossings × Fin 4} (hy : IsDisorientedAt D B y.1) :
    pieces M B (inl (inl y)) (inr (inl (Prod.map M.old id y))) := by
  have := pieces_step M B (inl y)
  rwa [show stopStep M B (inl y) = inr (Prod.map M.old id y) from (if_neg id).trans (if_pos hy)]
    at this

theorem pieces_oldArc {y : Fin D.numCrossings × Fin 4} (hy : ¬IsDisorientedAt D B y.1) :
    pieces M B (inr (inl (Prod.map M.old id y)))
      (inr (inl (Prod.map M.old id (orientedPartner D y)))) := by
  have := pieces_step M B (inr (Prod.map M.old id y))
  rwa [show stopStep M B (inr (Prod.map M.old id y)) =
    inr (Prod.map M.old id (orientedPartner D y)) from (if_neg fun h : IsEntrance M _ =>
      h.1.elim (M.old_ne_crossingA y.1) (M.old_ne_crossingB y.1)).trans
        ((crossStep_old M B y).trans (if_neg hy))] at this

/-- Two points above joined. -/
abbrev upPair (u v : Fin D'.numCrossings × Fin 4) : Setoid (EndPoint D D') :=
  pairSetoid (inr (inl u)) (inr (inl v))

/-- The boundary curves when the two passes through the bigon are joined. -/
def baseCurves : Setoid (EndPoint D D') :=
  pieces M B ⊔ upPair (aSlot M 1) (across M (aSlot M 1)) ⊔
    upPair (aSlot M 2) (across M (aSlot M 2))

theorem pieces_le_baseCurves : pieces M B ≤ baseCurves M B :=
  le_sup_left.trans le_sup_left

theorem baseCurves_across {x : Fin D'.numCrossings × Fin 4} (hx : IsEntrance M x) :
    baseCurves M B (inr (inl x)) (inr (inl (across M x))) := by
  have h₁ : baseCurves M B (inr (inl (aSlot M 1))) (inr (inl (across M (aSlot M 1)))) :=
    (le_sup_left : _ ≤ baseCurves M B) (sup_pairSetoid_rel _ _ _)
  have h₂ : baseCurves M B (inr (inl (aSlot M 2))) (inr (inl (across M (aSlot M 2)))) :=
    sup_pairSetoid_rel _ _ _
  rcases entrance_cases M hx with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, (across_across M _).symm ▸ Setoid.symm' _ h₁,
    (across_across M _).symm ▸ Setoid.symm' _ h₂]

/-- Outer points on one run lie on one curve. -/
theorem baseCurves_retract {q q' : MarkedPoint D'.toUnorientedDiagram}
    (h : runClass M q = runClass M q') :
    baseCurves M B (inr (retract M q)) (inr (retract M q')) := by
  have hle : generatedSetoid D'.edge M.runStep ≤
      (baseCurves M B).comap fun x => inr (retract M (inl x)) := Setoid.eqvGen_le (by
    rintro x z (rfl | rfl)
    · show baseCurves M B (inr (inl (if M.IsInner x then M.runStep x else x)))
        (inr (inl (if M.IsInner (D'.edge x) then M.runStep (D'.edge x) else D'.edge x)))
      by_cases hx : M.IsInner x
      · rw [if_pos hx, if_pos ((isInner_edge_iff M x).2 hx), edge_of_isInner M hx]
        obtain ⟨i, rfl | rfl⟩ := exists_aSlot M (x := x) (by
          rcases hx with rfl | rfl | rfl | rfl <;> simp)
        · rw [(runStep_aSlot M i).1, (runStep_aSlot M i).2]
          refine baseCurves_across M B ?_
          rcases (isInner_aSlot_iff M i).1 hx with rfl | rfl <;>
            exact (isEntrance_aSlot M (by decide)).1
        · rw [across_across, (runStep_aSlot M i).1, (runStep_aSlot M i).2]
          refine Setoid.symm' _ (baseCurves_across M B ?_)
          rcases (isInner_across_iff M i).1 hx with rfl | rfl <;>
            exact (isEntrance_aSlot M (by decide)).1
      · rw [if_neg hx, if_neg (mt (isInner_edge_iff M x).1 hx)]
        exact pieces_le_baseCurves M B (pieces_edge M B (inr x))
    · show baseCurves M B (inr (inl (if M.IsInner x then M.runStep x else x)))
        (inr (inl (if M.IsInner (M.runStep x) then M.runStep (M.runStep x) else M.runStep x)))
      rcases old_or_new M x with ⟨y, rfl⟩ | hnew
      · simp only [runStep_old, ite_self]
        exact Setoid.refl' _ _
      · obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hnew
        · simp only [(runStep_aSlot M i).1, isInner_aSlot_iff, (runStep_aSlot M (1 - i)).1,
            sub_sub_cancel]
          fin_cases i <;> simp
        · simp only [(runStep_aSlot M i).2, isInner_across_iff, (runStep_aSlot M (1 - i)).2,
            sub_sub_cancel]
          fin_cases i <;> simp)
  rcases q with x | k <;> rcases q' with x' | k' <;>
    simp only [runClass, Sum.map_inl, Sum.map_inr, id_eq, reduceCtorEq, inl.injEq, inr.injEq] at h
  · exact hle (Quotient.exact h)
  · subst h; exact Setoid.refl' _ _

/-- Above, the points over one strand of the old diagram lie on one curve. -/
theorem baseCurves_identify {p p' : MarkedPoint D.toUnorientedDiagram}
    (h : cutSetoid D (IsDisorientedAt D B) p p') :
    baseCurves M B (inr (retract M (M.identify p))) (inr (retract M (M.identify p'))) := by
  refine (show cutSetoid D (IsDisorientedAt D B) ≤
    (baseCurves M B).comap fun p => inr (retract M (M.identify p)) from
    cutSetoid_le_iff.2 ⟨fun x => ?_, fun x hx => ?_⟩) h
  · exact baseCurves_retract M B (congrArg inl (Quotient.sound (M.runRel_edge x)))
  · show baseCurves M B (inr (retract M (inl (Prod.map M.old id x))))
      (inr (retract M (inl (Prod.map M.old id (orientedPartner D x)))))
    rw [retract_of_not M (not_isInnerPoint_old M _), retract_of_not M (not_isInnerPoint_old M _)]
    exact pieces_le_baseCurves M B (pieces_oldArc M B hx)

/-- The strand meets a cut crossing. -/
def IsCutStrand (K : Strand B) : Prop :=
  ∃ y : Fin D.numCrossings × Fin 4, IsDisorientedAt D B y.1 ∧ Quotient.mk _ (inl y) = K

/-- The strand below a point, or the side of the bigon that it is on. -/
def regionKey : EndPoint D D' → Strand B ⊕ Bool
  | .inl p => inl (Quotient.mk _ p)
  | .inr q => if M.IsInnerPoint q then
      inr (decide (q = inl (aSlot M 0) ∨ q = inl (across M (aSlot M 0))))
    else inl (strandBelow M B q)

/-- The same, telling the two ends apart where the strand is uncut. -/
def curveKey : EndPoint D D' → (Strand B ⊕ Bool) ⊕ {K : Strand B // ¬IsCutStrand B K}
  | .inr q => if h : ¬M.IsInnerPoint q ∧ ¬IsCutStrand B (strandBelow M B q) then
        inr ⟨_, h.2⟩
      else inl (regionKey M B (inr q))
  | .inl p => inl (regionKey M B (inl p))

theorem regionKey_congr {z z' : EndPoint D D'} (h : curveKey M B z = curveKey M B z') :
    regionKey M B z = regionKey M B z' := by
  have key : ∀ w, regionKey M B w =
      Sum.elim id (fun K => inl K.1) (curveKey M B w) := by
    rintro (p | q)
    · rfl
    · rw [curveKey]
      split_ifs with h
      · exact if_neg h.1
      · rfl
  rw [key, key, h]

theorem curveKey_up {q q' : MarkedPoint D'.toUnorientedDiagram} (hq : ¬M.IsInnerPoint q)
    (hq' : ¬M.IsInnerPoint q') (h : strandBelow M B q = strandBelow M B q') :
    curveKey M B (inr q) = curveKey M B (inr q') := by
  simp [curveKey, regionKey, hq, hq', h]

theorem strandBelow_old (y : Fin D.numCrossings × Fin 4) :
    strandBelow M B (inl (Prod.map M.old id y)) = Quotient.mk _ (inl y) :=
  strandBelow_identify M B (inl y)

theorem isInnerPoint_inl {x : Fin D'.numCrossings × Fin 4} :
    M.IsInnerPoint (inl x) ↔ M.IsInner x :=
  ⟨fun ⟨_, h, hz⟩ => inl_injective h ▸ hz, fun h => ⟨x, rfl, h⟩⟩

theorem curveKey_edge_of_isInner {x : Fin D'.numCrossings × Fin 4} (hx : M.IsInner x) :
    curveKey M B (inr (inl x)) = curveKey M B (inr (inl (across M x))) := by
  have h₁ := isInnerPoint_inl M |>.2 hx
  have h₂ := isInnerPoint_inl M |>.2 (isInner_across M hx)
  simp only [curveKey, h₁, h₂, not_true, false_and, dite_false, regionKey, if_true, inl.injEq,
    inr.injEq, decide_eq_decide]
  rw [show across M x = across M (aSlot M 0) ↔ x = aSlot M 0 from
    ⟨fun h => by rw [← across_across M x, h, across_across], fun h => h ▸ rfl⟩,
    show across M x = aSlot M 0 ↔ x = across M (aSlot M 0) from
    ⟨fun h => by rw [← across_across M x, h], fun h => by rw [h, across_across]⟩]
  exact or_comm

theorem baseCurves_le_ker : baseCurves M B ≤ Setoid.ker (curveKey M B) := by
  refine sup_le (sup_le (pieces_le M B (fun u => ?_) (fun u => ?_))
    (pairSetoid_le_iff.2 ?_)) (pairSetoid_le_iff.2 ?_)
  · rcases u with y | x
    · exact congrArg inl (congrArg inl (Quotient.sound (cutSetoid_edge y)))
    · show curveKey M B (inr (inl x)) = curveKey M B (inr (inl (D'.edge x)))
      by_cases hx : M.IsInner x
      · rw [edge_of_isInner M hx]
        exact curveKey_edge_of_isInner M B hx
      · exact curveKey_up M B (mt (isInnerPoint_inl M).1 hx)
          (mt (isInnerPoint_inl M).1 (mt (isInner_edge_iff M x).1 hx))
          (strandBelow_congr M B (congrArg inl (Quotient.sound (.rel _ _ (.inl rfl)))))
  · rcases u with y | x
    · by_cases hy : IsDisorientedAt D B y.1
      · rw [show stopStep M B (inl y) = inr (Prod.map M.old id y) from
          (if_neg id).trans (if_pos hy)]
        show inl _ = curveKey M B (inr (inl (Prod.map M.old id y)))
        rw [curveKey, dif_neg fun h => h.2 ⟨y, hy, (strandBelow_old M B y).symm⟩, regionKey,
          regionKey, if_neg (not_isInnerPoint_old M y), strandBelow_old]
      · rw [show stopStep M B (inl y) = inl (orientedPartner D y) from
          (if_neg id).trans (if_neg hy)]
        exact congrArg inl (congrArg inl (Quotient.sound (cutSetoid_orientedPartner hy)))
    · rcases old_or_new M x with ⟨y, rfl⟩ | hnew
      · have hne : ¬IsEntrance M (Prod.map M.old id y) := fun h =>
          h.1.elim (M.old_ne_crossingA y.1) (M.old_ne_crossingB y.1)
        rw [show stopStep M B (inr _) = _ from (if_neg hne).trans (crossStep_old M B y)]
        split_ifs with hy
        · show curveKey M B (inr (inl (Prod.map M.old id y))) = inl _
          rw [curveKey, dif_neg fun h => h.2 ⟨y, hy, (strandBelow_old M B y).symm⟩, regionKey,
            regionKey, if_neg (not_isInnerPoint_old M y), strandBelow_old]
        · refine curveKey_up M B (not_isInnerPoint_old M y) (not_isInnerPoint_old M _) ?_
          rw [strandBelow_old, strandBelow_old]
          exact Quotient.sound (cutSetoid_orientedPartner hy)
      · by_cases hx : M.IsInner x
        · rw [show stopStep M B (inr x) = inr (across M x) from
            (if_neg fun h => h.2 hx).trans (crossStep_new M B hnew)]
          exact curveKey_edge_of_isInner M B hx
        · rw [show stopStep M B (inr x) = inr x from if_pos ⟨hnew, hx⟩]
  all_goals
    refine curveKey_up M B (mt (isInnerPoint_inl M).1 (isEntrance_aSlot M (by decide)).1.2)
      (mt (isInnerPoint_inl M).1 (isEntrance_aSlot M (by decide)).2.2)
      (strandBelow_congr M B (congrArg inl (Quotient.sound ?_)))
  · exact .trans _ _ _ (.rel _ _ (.inr (runStep_aSlot M 1).1)) (.trans _ _ _
      (.rel _ _ (.inl (edge_aSlot M (by decide)))) (.rel _ _ (.inr (runStep_aSlot M (1 - 1)).2)))
  · exact .trans _ _ _ (.rel _ _ (.inr (runStep_aSlot M 2).1)) (.trans _ _ _
      (.rel _ _ (.inl (edge_aSlot M (by decide)))) (.rel _ _ (.inr (runStep_aSlot M (1 - 2)).2)))

/-- The curves with both passes joined are told apart by their strand and, where that is uncut,
by their end. -/
theorem baseCurves_eq : baseCurves M B = Setoid.ker (curveKey M B) := by
  refine le_antisymm (baseCurves_le_ker M B) ?_
  have hup : ∀ q, ¬M.IsInnerPoint q → ∀ p, strandBelow M B q = Quotient.mk _ p →
      baseCurves M B (inr q) (inr (retract M (M.identify p))) := by
    intro q hq p hp
    obtain ⟨p₀, hp₀⟩ := exists_runClass M q
    rw [strandBelow_eq M B hp₀] at hp
    have h := baseCurves_retract M B hp₀
    rw [retract_of_not M hq] at h
    exact Setoid.trans' _ (Setoid.symm' _ h) (baseCurves_identify M B (Quotient.exact hp))
  have hcut : ∀ p, IsCutStrand B (Quotient.mk _ p) →
      baseCurves M B (inl p) (inr (retract M (M.identify p))) := by
    rintro p ⟨y, hy, hyp⟩
    refine Setoid.trans' _ (pieces_le_baseCurves M B (pieces_lower M B
      (Setoid.symm' _ (Quotient.exact hyp)))) (Setoid.trans' _
        (pieces_le_baseCurves M B (pieces_vertical M B hy)) ?_)
    exact hup _ (not_isInnerPoint_old M y) p ((strandBelow_old M B y).trans hyp)
  have hmix : ∀ p q, curveKey M B (inl p) = curveKey M B (inr q) →
      baseCurves M B (inl p) (inr q) := by
    intro p q h
    rw [curveKey, curveKey] at h
    split_ifs at h with hq
    rw [inl.injEq, regionKey, regionKey] at h
    split_ifs at h with hin
    have hc : IsCutStrand B (strandBelow M B q) := not_not.1 fun hc => hq ⟨hin, hc⟩
    rw [← inl_injective h] at hc
    exact Setoid.trans' _ (hcut p hc) (Setoid.symm' _ (hup q hin p (inl_injective h).symm))
  intro z z' h
  rcases z with p | q <;> rcases z' with p' | q'
  · exact pieces_le_baseCurves M B
      (pieces_lower M B (Quotient.exact (inl_injective (inl_injective h))))
  · exact hmix p q' h
  · exact Setoid.symm' _ (hmix p' q h.symm)
  · have h' := regionKey_congr M B h
    rw [regionKey, regionKey] at h'
    split_ifs at h' with hin hin' hin'
    · obtain ⟨x, rfl, hx⟩ := hin
      obtain ⟨x', rfl, hx'⟩ := hin'
      simp only [inr.injEq, decide_eq_decide, inl.injEq] at h'
      have hedge : ∀ x, M.IsInner x → baseCurves M B (inr (inl x)) (inr (inl (across M x))) :=
        fun x hx => pieces_le_baseCurves M B (edge_of_isInner M hx ▸ pieces_edge M B (inr x))
      have four : ∀ x, M.IsInner x → x = aSlot M 0 ∨ x = across M (aSlot M 0) ∨
          x = aSlot M 3 ∨ x = across M (aSlot M 3) := fun x hx => by
        obtain ⟨i, rfl | rfl⟩ := exists_aSlot M (x := x)
          (by rcases hx with rfl | rfl | rfl | rfl <;> simp)
        · rcases (isInner_aSlot_iff M i).1 hx with rfl | rfl <;> tauto
        · rcases (isInner_across_iff M i).1 hx with rfl | rfl <;> tauto
      have hne : aSlot M 3 ≠ aSlot M 0 ∧ across M (aSlot M 3) ≠ across M (aSlot M 0) ∧
          aSlot M 3 ≠ across M (aSlot M 0) ∧ across M (aSlot M 3) ≠ aSlot M 0 := by
        refine ⟨by simp [aSlot], fun e => ?_, fun e => ?_, fun e => ?_⟩
        · have := (Function.LeftInverse.injective (across_across M)) e
          simp [aSlot] at this
        · exact M.crossingA_ne_crossingB
            ((congrArg Prod.fst e).trans (Equiv.swap_apply_left _ _))
        · exact M.crossingA_ne_crossingB
            ((congrArg Prod.fst e).symm.trans (Equiv.swap_apply_left _ _))
      rcases four x hx with rfl | rfl | rfl | rfl <;>
        rcases four x' hx' with rfl | rfl | rfl | rfl <;>
        simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2] at h' <;>
        first
        | exact Setoid.refl' _ _
        | exact hedge _ hx
        | exact Setoid.symm' _ (hedge _ hx')
    · have e := hup q' hin' _ (inl_injective h').symm
      exact Setoid.trans' _ (hup q hin _ rfl) (Setoid.symm' _ e)

/-- Over a strand all points are one region, and each side of the bigon is one. -/
theorem pieces_sup_join :
    pieces M B ⊔ EqvGen.setoid (bigonJoin M) = Setoid.ker (regionKey M B) := by
  set J := pieces M B ⊔ EqvGen.setoid (bigonJoin M)
  have ha : M.crossingA ∉ ({M.crossingB} : Finset (Fin D'.numCrossings)) := by
    simp [M.crossingA_ne_crossingB]
  have hb : M.crossingB ∈ ({M.crossingB} : Finset (Fin D'.numCrossings)) :=
    Finset.mem_singleton_self _
  have hout := isOuterPoint_bigon_iff M
  have hold : ∀ y, J (inl (inl y)) (inr (inl (Prod.map M.old id y))) := fun y =>
    (le_sup_right : _ ≤ J) (.rel _ _ (.inl rfl))
  have hnew : ∀ p x, IsEntrance M x → runClass M (M.identify p) = runClass M (inl x) →
      J (inl p) (inr (inl x)) := by
    intro p x hx h
    refine (le_sup_right : _ ≤ J) (.rel _ _ ?_)
    have hx' := (hout (inl x)).2 (mt (isInnerPoint_inl M).1 hx.2)
    rcases p with y | k
    · exact .inr ⟨x, rfl, hx.1, hx',
        (eqvGen_bigonStep_iff M _ _).2 (Quotient.exact (inl_injective h))⟩
    · refine ⟨hx', ?_⟩
      rcases hk : M.freeCircle k with z | i
      · change runClass M (M.freeCircle k) = _ at h
        rw [hk] at h
        exact (markedCircle_inl_eq_iff _).2 ((M.isStopAt_runStep ha hb).le
          (Setoid.symm' _ (Quotient.exact (inl_injective h))))
      · change runClass M (M.freeCircle k) = _ at h
        rw [hk] at h
        exact absurd h.symm inl_ne_inr
  have hpass : ∀ i, i = 1 ∨ i = 2 →
      J (inr (inl (aSlot M i))) (inr (inl (across M (aSlot M i)))) := fun i hi => by
    obtain ⟨p, hp⟩ := exists_runClass M (inl (aSlot M i))
    refine Setoid.trans' _ (Setoid.symm' _ (hnew p _ (isEntrance_aSlot M hi).1 hp))
      (hnew p _ (isEntrance_aSlot M hi).2 (hp.trans (congrArg inl (Quotient.sound ?_))))
    refine .trans _ _ _ (.rel _ _ (.inr (runStep_aSlot M i).1)) (.trans _ _ _
      (.rel _ _ (.inl (edge_aSlot M ?_))) (.rel _ _ (.inr ?_)))
    · rcases hi with rfl | rfl <;> decide
    · rw [(runStep_aSlot M (1 - i)).2, sub_sub_cancel]
  have hbase : baseCurves M B ≤ J :=
    sup_le (sup_le le_sup_left (pairSetoid_le_iff.2 (hpass 1 (.inl rfl))))
      (pairSetoid_le_iff.2 (hpass 2 (.inr rfl)))
  refine le_antisymm (sup_le ?_ (Setoid.eqvGen_le ?_)) ?_
  · exact fun z z' h => regionKey_congr M B
      (baseCurves_le_ker M B (pieces_le_baseCurves M B h))
  · rintro ((y | k) | z) (p | q) h <;> try exact h.elim
    · show inl _ = regionKey M B (inr q)
      rcases h with rfl | ⟨x, rfl, -, hx, hxy⟩
      · show inl _ = regionKey M B (inr (inl (Prod.map M.old id y)))
        rw [regionKey, if_neg (not_isInnerPoint_old M y)]
        exact congrArg inl (strandBelow_old M B y).symm
      · rw [regionKey, if_neg ((hout _).1 hx)]
        exact congrArg inl (strandBelow_eq M B (show runClass M (M.identify (inl y)) =
          runClass M (inl x) from
            congrArg inl (Quotient.sound ((eqvGen_bigonStep_iff M _ _).1 hxy)))).symm
    · show inl _ = regionKey M B (inr q)
      rw [regionKey, if_neg ((hout _).1 h.1)]
      refine congrArg inl (strandBelow_eq M B (p := inr k) ?_).symm
      show runClass M (M.freeCircle k) = runClass M q
      have h₂ := h.2
      rcases hk : M.freeCircle k with z | i <;> rw [hk] at h₂ <;> rcases q with x | j
      · exact congrArg inl (Quotient.sound ((M.stateSetoid_of_isLost ha hb
          (M.isLost_freeCircle hk)).1 ((markedCircle_inl_eq_iff _).1 h₂.symm)))
      · exact absurd h₂ (markedCircle_inr_ne_inl _ _ _)
      · exact absurd h₂.symm (markedCircle_inr_ne_inl _ _ _)
      · rw [inr_injective ((markedCircle_inr_eq_iff _).1 h₂.symm)]
  · have hident : ∀ p, J (inl p) (inr (retract M (M.identify p))) := by
      rintro (y | k)
      · exact (congrArg (fun q => J (inl (inl y)) (inr q))
          (retract_of_not M (q := M.identify (inl y)) (not_isInnerPoint_old M y))).mpr (hold y)
      · refine (le_sup_right : _ ≤ J)
          (.rel _ _ ⟨(hout _).2 (not_isInnerPoint_retract M _), ?_⟩)
        show markedCircle (retract M (M.freeCircle k)) _ = _
        rcases hk : M.freeCircle k with z | i
        · exact (markedCircle_inl_eq_iff _).2 ((M.isStopAt_runStep ha hb).le
            (Quotient.exact (inl_injective (runClass_retract M (inl z)))))
        · rfl
    intro z z' h
    have hcan : ∀ w K, regionKey M B w = inl K → J w (inl K.out) := by
      rintro (p | q) K hK
      · exact le_sup_left (a := pieces M B)
          (pieces_lower M B (Quotient.exact ((inl_injective hK).trans K.out_eq.symm)))
      · rw [regionKey] at hK
        split_ifs at hK with hin
        refine Setoid.trans' _ (hbase ?_) (Setoid.symm' _ (hident K.out))
        rw [baseCurves_eq]
        refine curveKey_up M B hin (not_isInnerPoint_retract M _) ?_
        rw [strandBelow_congr M B (runClass_retract M _), strandBelow_identify, K.out_eq]
        exact inl_injective hK
    rcases hz : regionKey M B z with K | b
    · exact Setoid.trans' _ (hcan z K hz) (Setoid.symm' _ (hcan z' K (h.symm.trans hz)))
    · refine hbase ?_
      rw [baseCurves_eq]
      have h' : regionKey M B z' = inr b := h.symm.trans hz
      have key : ∀ w, regionKey M B w = inr b → curveKey M B w = inl (inr b) := by
        rintro (p | q) hw
        · exact absurd hw inl_ne_inr
        · rw [curveKey, dif_neg, hw]
          rintro ⟨hin, -⟩
          rw [regionKey, if_neg hin] at hw
          exact inl_ne_inr hw
      exact (key z hz).trans (key z' h').symm

end Canon.ClarkMorrisonWalker.BigonPoints

end
