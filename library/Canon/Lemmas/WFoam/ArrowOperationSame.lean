import Canon.WFoam.ArrowOperation
import Canon.Lemmas.WFoam.RelSpan.Juxt
import Canon.Lemmas.WFoam.RelSpan.Contract
import Canon.Lemmas.WFoam.RelSpan.SwitchDeleteWen
import Canon.Lemmas.WFoam.RelSpan.EdgeGlue
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscVertex
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscRev

/-!
# The operations on arrow diagrams do not depend on the encoding

An arrow diagram on a foam skeleton is encoded by a `WFoamB.Diagram Unit`: the edges are listed
in some order, the closed components are listed in some order and each is read from some
starting point, and the arrows are numbered. This file shows that the operations on arrow
diagrams of `Canon/WFoam/ArrowOperation.lean` do not depend on these choices.

## Main definitions

* `WFoamB.Diagram.Recoded τ d d'`: the valid arrow diagram `d'` is the valid arrow diagram `d`
  in another encoding, the arrow `c` of `d` being the arrow `τ c` of `d'`.
* `WFoamB.ArrowOp.recodeSpan K`: the formal combinations of arrow diagrams that vanish when
  two encodings of one arrow diagram are identified.

## Main statements

* `WFoamB.arrowTerms_recoded`: an operation on an edge with ends, a wiring diagram or
  wenjugation sends two lists of encodings of the same arrow diagrams to the same signed sum,
  term by term.
* `WFoamB.ArrowOp.loopTerms_recoded`: the same for the operations on a closed component, which
  is found under another number in another encoding.
* `WFoamB.arrowOperation_sub_mem_recodeSpan`: on formal combinations, the operations preserve
  the identification of the encodings.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-! ### Renumbering the chords -/

/-- Changing every mark twice. -/
theorem mapMarks_mapMarks (f g : Mark → Mark) (d : Diagram σ) :
    (d.mapMarks f).mapMarks g = d.mapMarks (g ∘ f) := by
  unfold mapMarks setStrands setLoops
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map,
    Function.comp_def]

/-- Renumbering the chords by the identity changes nothing. -/
theorem mapMarks_map_id (d : Diagram σ) : d.mapMarks (Mark.map id) = d := by
  have h : (Mark.map id : Mark → Mark) = id :=
    funext fun x => by rcases x with (c | c) | u <;> rfl
  rw [h]
  unfold mapMarks setStrands setLoops
  simp only [strands_mk, List.map_id', List.map_id]
  exact mk_eta d

/-- Two diagrams that are equal as diagrams on a skeleton stay so when every mark is
changed. -/
theorem Same.mapMarks {d d' : Diagram σ} (h : Same d d') (g : Mark → Mark) :
    Same (d.mapMarks g) (d'.mapMarks g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5.map _, ?_⟩
  rw [cycles_eq, cycles_eq] at h6 ⊢
  have e : ∀ l : List (List Mark),
      (l.map (List.map g)).map (fun w : List Mark => (w : Cycle Mark)) =
        (l.map fun w : List Mark => (w : Cycle Mark)).map (Cycle.map g) := fun l => by
    rw [List.map_map, List.map_map]
    rfl
  show ((d'.loops.map (List.map g)).map fun w : List Mark => (w : Cycle Mark)).Perm
    ((d.loops.map (List.map g)).map fun w : List Mark => (w : Cycle Mark))
  rw [e, e]
  exact h6.map _

/-! ### Two encodings of one arrow diagram -/

/-- The valid arrow diagram `d'` is the valid arrow diagram `d` in another encoding: when the
arrow number `c` of `d` gets the number `τ c`, the two diagrams are equal as diagrams on a
skeleton, that is, up to the order in which the edges and the closed components are listed and
the points from which the closed components are read. -/
def Recoded (τ : ℕ → ℕ) (d d' : Diagram Unit) : Prop :=
  d.Valid ∧ d'.Valid ∧ Same (d.mapMarks (Mark.map τ)) d'

/-- A valid arrow diagram is an encoding of itself. -/
theorem Recoded.refl {d : Diagram Unit} (hd : d.Valid) : Recoded id d d :=
  ⟨hd, hd, Same.of_eq (mapMarks_map_id d)⟩

/-- A valid arrow diagram and a diagram equal to it as a diagram on a skeleton are two
encodings of one arrow diagram. -/
theorem Recoded.of_same {d d' : Diagram Unit} (hd : d.Valid) (h : Same d d') :
    Recoded id d d' :=
  ⟨hd, h.valid hd, by rw [mapMarks_map_id]; exact h⟩

/-- A valid arrow diagram and a valid diagram that differs from it by the numbers of the
arrows are two encodings of one arrow diagram. -/
theorem Recoded.of_mapMarks {d : Diagram Unit} (hd : d.Valid) (τ : ℕ → ℕ)
    (hd' : (d.mapMarks (Mark.map τ)).Valid) : Recoded τ d (d.mapMarks (Mark.map τ)) :=
  ⟨hd, hd', Same.of_eq rfl⟩

/-- Being encodings of one arrow diagram is transitive. -/
theorem Recoded.trans {τ τ' : ℕ → ℕ} {d d' d'' : Diagram Unit} (h : Recoded τ d d')
    (h' : Recoded τ' d' d'') : Recoded (τ' ∘ τ) d d'' := by
  refine ⟨h.1, h'.2.1, ?_⟩
  have e : d.mapMarks (Mark.map (τ' ∘ τ)) = (d.mapMarks (Mark.map τ)).mapMarks (Mark.map τ') := by
    rw [mapMarks_mapMarks]
    congr 1
    exact funext fun x => (Mark.map_map τ' τ x).symm
  rw [e]
  exact (h.2.2.mapMarks _).trans h'.2.2

/-- The renumbered diagram of two encodings of one arrow diagram is valid. -/
theorem Recoded.valid_mapMarks {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') :
    (d.mapMarks (Mark.map τ)).Valid :=
  h.2.2.symm.valid h.2.1

/-- Two encodings of one arrow diagram have the same edge at every end, up to the numbers of
the arrows. -/
theorem Recoded.strandAt_eq {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (ε : End) :
    d'.strandAt ε = (d.strandAt ε).map fun s => (s.1, s.2.1.map (Mark.map τ), s.2.2) := by
  rw [h.2.2.strandAt_eq h.2.1 ε, mapMarks_eq_reword, strandAt_reword]

/-- Two encodings of one arrow diagram have the same directions at the tangle ends. -/
theorem Recoded.boundary_eq {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') :
    d'.boundary = d.boundary := by
  have hb : (d.mapMarks (Mark.map τ)).boundary = d.boundary := by
    rw [mapMarks_eq_reword, boundary_reword]
  rw [← hb]
  unfold Diagram.boundary
  rw [h.2.2.1]
  refine List.map_congr_left fun i _ => ?_
  unfold isOut strandInto
  rw [find?_eq_of_perm h.2.2.2.2.2.2.1 fun a ha b hb pa pb =>
    List.inj_on_of_nodup_map (HasSkeleton.nodup_stops h.2.1.1) ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)]

/-- Two encodings of one arrow diagram have the same word at every end, up to the numbers of
the arrows. -/
theorem Recoded.wordAt_eq {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (ε : End) :
    wordAt ε d' = (wordAt ε d).map (Mark.map τ) := by
  unfold Diagram.wordAt
  rw [h.strandAt_eq ε]
  cases d.strandAt ε with
  | none => rfl
  | some s => rfl

/-! ### The operations on one edge -/

/-- The orientation switch of an edge sends two encodings of one arrow diagram to two encodings
of one arrow diagram. -/
theorem Recoded.switch {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (ε : End) :
    Recoded τ (d.switch id ε) (d'.switch id ε) := by
  refine ⟨(valid_switch id ε d).2 h.1, (valid_switch id ε d').2 h.2.1, ?_⟩
  rw [← switch_mapMarks h.1]
  exact h.2.2.switch (HasSkeleton.nodup_strandEnds h.valid_mapMarks.1)
    (HasSkeleton.nodup_strandEnds h.2.1.1) ε

/-- Renumbering the arrows keeps the number of arrow ends of a word. -/
theorem countP_isArrowEnd_map (τ : ℕ → ℕ) (x : List Mark) :
    (x.map (Mark.map τ)).countP ArrowOp.isArrowEnd = x.countP ArrowOp.isArrowEnd := by
  rw [List.countP_map]
  refine List.countP_congr fun m _ => ?_
  rcases m with (c | c) | u <;> rfl

/-- The deletion of a long strand without arrow ends sends two encodings of one arrow diagram
to two encodings of one arrow diagram. -/
theorem Recoded.delete {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') {ε : End}
    (hx : (wordAt ε d).countP ArrowOp.isArrowEnd = 0) :
    Recoded τ (d.delete ε) (d'.delete ε) := by
  have hx' : (wordAt ε d').countP ArrowOp.isArrowEnd = 0 := by
    rw [h.wordAt_eq ε, countP_isArrowEnd_map, hx]
  have e1 : d.delete ε = cutT ε d := delete_eq_cutT h.1 ε fun _ => hx
  have e2 : d'.delete ε = cutT ε d' := delete_eq_cutT h.2.1 ε fun _ => hx'
  refine ⟨h.1.delete ε, h.2.1.delete ε, ?_⟩
  have e3 : (cutT ε d).mapMarks (Mark.map τ) = cutT ε (d.mapMarks (Mark.map τ)) := by
    rw [mapMarks_eq_reword, mapMarks_eq_reword, cutT_reword, chords_cutT]
  rw [e1, e2, e3]
  exact h.2.2.cutT h.2.1 ε

/-! ### The unzip of an edge between two vertices -/

/-- The unzip of an edge between two vertices, with given words on the two new edges that carry
together the arrow ends of the edge, sends two encodings of one arrow diagram to two encodings
of one arrow diagram. -/
theorem Recoded.edgeUnzipWith {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') {v v' : ℕ}
    (hU : EdgeUnzippable v v' d) {wi wo : List Mark}
    (hp : ((wi ++ wo).filter fun x => x ≠ Mark.wen).Perm
      ((edgeWord v d).filter fun x => x ≠ Mark.wen)) :
    Recoded τ (Diagram.edgeUnzipWith v v' wi wo d)
      (Diagram.edgeUnzipWith v v' (wi.map (Mark.map τ)) (wo.map (Mark.map τ)) d') := by
  have hm := h.valid_mapMarks
  have hUm : EdgeUnzippable v v' (d.mapMarks (Mark.map τ)) := by
    rw [mapMarks_eq_reword]
    exact (edgeUnzippable_reword (fun w => w.map (Mark.map τ)) d.chords
      (fun u => ArrowFlow.wenCount_map τ u) v v' d).2 hU
  have hU' : EdgeUnzippable v v' d' :=
    (h.2.2.parityEq.edgeUnzippable_iff hm.1 h.2.1.1 v v').1 hUm
  have hsome : ∀ {D : Diagram Unit}, EdgeUnzippable v v' D →
      (D.strandFrom (End.leg v 0)).isSome := fun hD => by
    obtain ⟨-, -, -, -, -, w, hw, -⟩ := hD
    rw [hw]
    rfl
  have e1 : Diagram.edgeUnzipWith v v' (wi.map (Mark.map τ)) (wo.map (Mark.map τ))
      (d.mapMarks (Mark.map τ)) = (Diagram.edgeUnzipWith v v' wi wo d).mapMarks (Mark.map τ) := by
    rw [mapMarks_eq_reword, edgeUnzipWith_reword (fun w => w.map (Mark.map τ)) d.chords
      (fun _ _ => List.map_append), mapMarks_eq_reword, chords_edgeUnzipWith]
  have hp' : (((wi.map (Mark.map τ)) ++ (wo.map (Mark.map τ))).filter fun x => x ≠ Mark.wen).Perm
      ((edgeWord v (d.mapMarks (Mark.map τ))).filter fun x => x ≠ Mark.wen) := by
    rw [mapMarks_eq_reword, edgeWord_reword (φ := fun w => w.map (Mark.map τ)) rfl,
      ← List.map_append, filter_ne_wen_map, filter_ne_wen_map]
    exact hp.map _
  have hv : (Diagram.edgeUnzipWith v v' wi wo d).Valid := by
    rw [edgeUnzipWith_eq_edgeGlue (hsome hU)]
    exact ArrowSpace.valid_edgeGlue h.1 hU hp
  have hvm : (Diagram.edgeUnzipWith v v' (wi.map (Mark.map τ)) (wo.map (Mark.map τ))
      (d.mapMarks (Mark.map τ))).Valid := by
    rw [edgeUnzipWith_eq_edgeGlue (hsome hUm)]
    exact ArrowSpace.valid_edgeGlue hm hUm hp'
  have hS : Same (Diagram.edgeUnzipWith v v' (wi.map (Mark.map τ)) (wo.map (Mark.map τ))
      (d.mapMarks (Mark.map τ)))
      (Diagram.edgeUnzipWith v v' (wi.map (Mark.map τ)) (wo.map (Mark.map τ)) d') := by
    rw [edgeUnzipWith_eq_edgeGlue (hsome hUm), edgeUnzipWith_eq_edgeGlue (hsome hU')]
    exact (h.2.2.edgeRest hm.1 v).1.edgeGlue (EdgeCut.of_edgeUnzippable hm.1 hUm) _ _
  exact ⟨hv, hS.valid hvm, by rw [← e1]; exact hS⟩

/-! ### The unzip of a capped edge -/

/-- Two encodings of one arrow diagram have the same edge from every end, up to the numbers of
the arrows. -/
theorem Recoded.strandFrom_eq {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (ε : End) :
    d'.strandFrom ε = (d.strandFrom ε).map fun s => (s.1, s.2.1.map (Mark.map τ), s.2.2) := by
  rw [← strandFrom_reword (fun w => w.map (Mark.map τ)) d.chords d ε, ← mapMarks_eq_reword]
  exact find?_eq_of_perm h.2.2.2.2.2.2.1 fun a ha b hb pa pb =>
    List.inj_on_of_nodup_map (HasSkeleton.nodup_starts h.2.1.1) ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)

/-- Two encodings of one arrow diagram have the same edge into every end, up to the numbers of
the arrows. -/
theorem Recoded.strandInto_eq {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (ε : End) :
    d'.strandInto ε = (d.strandInto ε).map fun s => (s.1, s.2.1.map (Mark.map τ), s.2.2) := by
  rw [← strandInto_reword (fun w => w.map (Mark.map τ)) d.chords d ε, ← mapMarks_eq_reword]
  exact find?_eq_of_perm h.2.2.2.2.2.2.1 fun a ha b hb pa pb =>
    List.inj_on_of_nodup_map (HasSkeleton.nodup_stops h.2.1.1) ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)

/-- The unzip of a capped edge, with given words on the two new edges that carry together the
arrow ends of the edge, sends two encodings of one arrow diagram to two encodings of one arrow
diagram. -/
theorem Recoded.discUnzipWith {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') {v c : ℕ}
    (hD : DiscUnzippable v c d) {w wi wo : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hp : ((wi ++ wo).filter fun x => x ≠ Mark.wen).Perm (w.filter fun x => x ≠ Mark.wen)) :
    Recoded τ (Diagram.discUnzipWith v c wi wo d)
      (Diagram.discUnzipWith v c (wi.map (Mark.map τ)) (wo.map (Mark.map τ)) d') := by
  have hm := h.valid_mapMarks
  have hDm : DiscUnzippable v c (d.mapMarks (Mark.map τ)) := by
    rw [mapMarks_eq_reword]
    exact (discUnzippable_reword (fun w => w.map (Mark.map τ)) d.chords v c d).2 hD
  have hsm : (d.mapMarks (Mark.map τ)).strandFrom (End.leg v 0) =
      some (End.leg v 0, w.map (Mark.map τ), End.cap c) := by
    rw [mapMarks_eq_reword, strandFrom_reword, hs]
    rfl
  obtain ⟨w', x1, x2, hw', h1, h2⟩ := exists_of_discUnzippable hDm
  have hs' : d'.strandFrom (End.leg v 0) = some (End.leg v 0, w.map (Mark.map τ), End.cap c) := by
    rw [h.strandFrom_eq, hs]
    rfl
  have h1' : d'.strandInto (End.leg v 1) = some x1 := by
    rw [h.strandInto_eq, ← strandInto_reword (fun w => w.map (Mark.map τ)) d.chords d,
      ← mapMarks_eq_reword, h1]
  have h2' : d'.strandInto (End.leg v 2) = some x2 := by
    rw [h.strandInto_eq, ← strandInto_reword (fun w => w.map (Mark.map τ)) d.chords d,
      ← mapMarks_eq_reword, h2]
  have e1 : Diagram.discUnzipWith v c (wi.map (Mark.map τ)) (wo.map (Mark.map τ))
      (d.mapMarks (Mark.map τ)) = (Diagram.discUnzipWith v c wi wo d).mapMarks (Mark.map τ) := by
    rw [mapMarks_eq_reword, discUnzipWith_reword (fun w => w.map (Mark.map τ)) d.chords
      (fun _ _ => List.map_append), mapMarks_eq_reword, chords_discUnzipWith]
  have hp' : (((wi.map (Mark.map τ)) ++ (wo.map (Mark.map τ))).filter fun x => x ≠ Mark.wen).Perm
      ((w.map (Mark.map τ)).filter fun x => x ≠ Mark.wen) := by
    rw [← List.map_append, filter_ne_wen_map, filter_ne_wen_map]
    exact hp.map _
  have hv : (Diagram.discUnzipWith v c wi wo d).Valid :=
    (valid_iff _).2 ⟨hasSkeleton_discUnzipWith h.1.1 hD.1 hD.2.1 hs wi wo,
      (hasChords_discUnzipWith hs c hp).2 h.1.2⟩
  have hvm : (Diagram.discUnzipWith v c (wi.map (Mark.map τ)) (wo.map (Mark.map τ))
      (d.mapMarks (Mark.map τ))).Valid :=
    (valid_iff _).2 ⟨hasSkeleton_discUnzipWith hm.1 hDm.1 hDm.2.1 hsm _ _,
      (hasChords_discUnzipWith hsm c hp').2 hm.2⟩
  have hS : Same (Diagram.discUnzipWith v c (wi.map (Mark.map τ)) (wo.map (Mark.map τ))
      (d.mapMarks (Mark.map τ)))
      (Diagram.discUnzipWith v c (wi.map (Mark.map τ)) (wo.map (Mark.map τ)) d') := by
    rw [discUnzipWith_eq hm.1 hsm h1 h2, discUnzipWith_eq h.2.1.1 hs' h1' h2']
    exact h.2.2.discGlue v c x1 x2 _ _
  exact ⟨hv, hS.valid hvm, by rw [← e1]; exact hS⟩

/-! ### Disjoint unions and wiring diagrams -/

/-- The disjoint union with a valid diagram on the left sends two encodings of one arrow diagram
to two encodings of one arrow diagram. -/
theorem Recoded.juxt_left {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    {A : Diagram Unit} (hA : A.Valid) :
    ∃ τ', Recoded τ' (Diagram.juxt A d) (Diagram.juxt A d') := by
  have hΓ := Context.isClean_ofLeft hA d.ends d.vertices.length d.caps d.chords.length
  have hS : Same ((Context.ofLeft A).put (d.mapMarks (Mark.map τ))) ((Context.ofLeft A).put d') :=
    (Context.ofLeft A).same_put h.2.2
  rw [hΓ.put_mapMarks_map h.1 τ, Context.put_ofLeft, Context.put_ofLeft] at hS
  exact ⟨_, hA.juxt h.1, hA.juxt h.2.1, hS⟩

/-- The disjoint union with a valid diagram on the right sends two encodings of one arrow
diagram to two encodings of one arrow diagram. -/
theorem Recoded.juxt_right {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    {A : Diagram Unit} (hA : A.Valid) :
    ∃ τ', Recoded τ' (Diagram.juxt d A) (Diagram.juxt d' A) := by
  have hΓ := Context.isClean_ofRight hA d.ends d.vertices.length d.caps d.chords.length
  have e : Diagram.juxt d' A =
      (Context.ofRight A d.ends d.vertices.length d.caps d.chords.length).put d' := by
    rw [← Context.put_ofRight A d']
    have h1 : d'.ends = d.ends := h.2.2.1
    have h2 : d'.vertices = d.vertices := h.2.2.2.1
    have h3 : d'.caps = d.caps := h.2.2.2.2.1
    have h4 : d'.chords = d.chords := h.2.2.2.2.2.1
    rw [h1, h2, h3, h4]
  have hS : Same ((Context.ofRight A d.ends d.vertices.length d.caps d.chords.length).put
      (d.mapMarks (Mark.map τ)))
      ((Context.ofRight A d.ends d.vertices.length d.caps d.chords.length).put d') :=
    (Context.ofRight A d.ends d.vertices.length d.caps d.chords.length).same_put h.2.2
  rw [hΓ.put_mapMarks_map h.1 τ, Context.put_ofRight, ← e] at hS
  exact ⟨_, h.1.juxt hA, h.2.1.juxt hA, hS⟩

/-- The disjoint unions of two lists of encodings of the same arrow diagrams are two encodings
of one arrow diagram. -/
theorem Recoded.juxtAll {l l' : List (Diagram Unit)}
    (h : List.Forall₂ (fun d d' => ∃ τ, Recoded τ d d') l l') :
    ∃ τ, Recoded τ (Diagram.juxtAll l) (Diagram.juxtAll l') := by
  induction h with
  | nil => exact ⟨id, Recoded.refl valid_empty⟩
  | @cons a a' l l' ha _ ih =>
    obtain ⟨τ, hτ⟩ := ha
    obtain ⟨τ₁, h₁⟩ := ih
    obtain ⟨τ₂, h₂⟩ := h₁.juxt_left hτ.1
    obtain ⟨τ₃, h₃⟩ := hτ.juxt_right h₁.2.1
    exact ⟨τ₃ ∘ τ₂, h₂.trans h₃⟩

/-- Gluing two tangle ends sends two encodings of one arrow diagram to two encodings of one
arrow diagram. -/
theorem Recoded.contract {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (i j : ℕ) :
    Recoded τ (Diagram.contract i j d) (Diagram.contract i j d') :=
  ⟨h.1.contract i j, h.2.1.contract i j, by
    rw [← contract_mapMarks]
    exact h.2.2.contract h.valid_mapMarks.1 i j⟩

/-- Gluing the last tangle ends in pairs sends two encodings of one arrow diagram to two
encodings of one arrow diagram. -/
theorem Recoded.contractLast {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (n m : ℕ) :
    Recoded τ (Diagram.contractLast n m d) (Diagram.contractLast n m d') := by
  induction m generalizing d d' with
  | zero => exact h
  | succ m ih => exact ih (h.contract _ _)

/-- The action of a wiring diagram sends two encodings of one arrow diagram to two encodings of
one arrow diagram. -/
theorem Recoded.rewire {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out) :
    ∃ τ', Recoded τ' (Diagram.rewire W d) (Diagram.rewire W d') := by
  unfold Diagram.rewire
  rw [h.boundary_eq]
  split_ifs
  · obtain ⟨τ', h'⟩ := h.juxt_left (valid_ofWiring W)
    exact ⟨τ', h'.contractLast _ _⟩
  · exact ⟨τ, h⟩

/-! ### The skeleton -/

/-- The skeleton of a diagram is the diagram with its words reduced to their wens and without
chords. -/
theorem skeleton_eq_reword {τ : Type} (d : Diagram σ) :
    (d.skeleton : Diagram τ) =
      d.reword (fun w => w.filter fun x => decide (x = Mark.wen)) [] :=
  rfl

/-- Renumbering the arrows does not change the wens of a word. -/
theorem filter_eq_wen_map (τ : ℕ → ℕ) (x : List Mark) :
    (x.map (Mark.map τ)).filter (fun m => decide (m = Mark.wen)) =
      x.filter fun m => decide (m = Mark.wen) := by
  induction x with
  | nil => rfl
  | cons m x ih =>
    rcases m with (c | c) | u
    · exact ih
    · exact ih
    · exact congrArg (List.cons Mark.wen) ih

/-- The skeleton of a diagram with a reversed edge is the skeleton with this edge reversed. -/
theorem skeleton_switch {τ : Type} {d : Diagram Unit} (hd : d.HasSkeleton) (ε : End) :
    ((d.switch id ε).skeleton : Diagram τ) = (d.skeleton : Diagram τ).switch id ε := by
  cases hs : d.strandAt ε with
  | none =>
    have hs' : (d.skeleton : Diagram τ).strandAt ε = none := by
      rw [skeleton_eq_reword, strandAt_reword, hs]
      rfl
    rw [ArrowFlow.switch_of_none ε hs]
    unfold Diagram.switch
    rw [hs']
  | some s =>
    have hs' : (d.skeleton : Diagram τ).strandAt ε =
        some (s.1, s.2.1.filter (fun x => decide (x = Mark.wen)), s.2.2) := by
      rw [skeleton_eq_reword, strandAt_reword, hs]
      rfl
    have hsm := (ArrowFlow.strandAt_some hs).1
    rw [ArrowFlow.switch_of_some ε hs]
    unfold Diagram.switch
    rw [hs']
    have hst : ((d.strands.map fun t : Strand =>
          (t.1, t.2.1.filter (fun x => decide (x = Mark.wen)), t.2.2)).map fun t : Strand =>
        if t = (s.1, s.2.1.filter (fun x => decide (x = Mark.wen)), s.2.2) then
          (s.2.2, (s.2.1.filter fun x => decide (x = Mark.wen)).reverse, s.1) else t) =
        (d.strands.map fun t : Strand => if t = s then (s.2.2, s.2.1.reverse, s.1) else t).map
          fun t : Strand => (t.1, t.2.1.filter (fun x => decide (x = Mark.wen)), t.2.2) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply]
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, if_pos rfl, List.filter_reverse]
      · have hne : ((t.1, t.2.1.filter (fun x => decide (x = Mark.wen)), t.2.2) : Strand) ≠
            (s.1, s.2.1.filter (fun x => decide (x = Mark.wen)), s.2.2) := fun e =>
          hts (hd.eq_of_start ht hsm (Prod.mk.inj e).1)
        rw [if_neg hne, if_neg hts]
    unfold Diagram.skeleton setStrands setChords
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
    rw [hst]
    rfl

/-- Two encodings of one arrow diagram have the same skeleton edge at every end. -/
theorem Recoded.skeleton_strandAt {ρ : Type} {τ : ℕ → ℕ} {d d' : Diagram Unit}
    (h : Recoded τ d d') (ε : End) :
    (d'.skeleton : Diagram ρ).strandAt ε = (d.skeleton : Diagram ρ).strandAt ε := by
  rw [skeleton_eq_reword, skeleton_eq_reword, strandAt_reword, strandAt_reword, h.strandAt_eq ε,
    Option.map_map]
  congr 1
  funext s
  simp only [Function.comp_apply, filter_eq_wen_map]

/-- Two encodings of one arrow diagram have the same skeleton edge from every end. -/
theorem Recoded.skeleton_strandFrom {ρ : Type} {τ : ℕ → ℕ} {d d' : Diagram Unit}
    (h : Recoded τ d d') (ε : End) :
    (d'.skeleton : Diagram ρ).strandFrom ε = (d.skeleton : Diagram ρ).strandFrom ε := by
  rw [skeleton_eq_reword, skeleton_eq_reword, strandFrom_reword, strandFrom_reword,
    h.strandFrom_eq ε, Option.map_map]
  congr 1
  funext s
  simp only [Function.comp_apply, filter_eq_wen_map]

/-- Two encodings of one arrow diagram have the same skeleton edge into every end. -/
theorem Recoded.skeleton_strandInto {ρ : Type} {τ : ℕ → ℕ} {d d' : Diagram Unit}
    (h : Recoded τ d d') (ε : End) :
    (d'.skeleton : Diagram ρ).strandInto ε = (d.skeleton : Diagram ρ).strandInto ε := by
  rw [skeleton_eq_reword, skeleton_eq_reword, strandInto_reword, strandInto_reword,
    h.strandInto_eq ε, Option.map_map]
  congr 1
  funext s
  simp only [Function.comp_apply, filter_eq_wen_map]

/-- The unzip of a capped edge of skeleta applies to the skeleta of two encodings of one arrow
diagram at the same time. -/
theorem Recoded.isSome_unzipToCap {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    (v c : ℕ) :
    (unzipToCap v c (d'.skeleton : Diagram Empty)).isSome =
      (unzipToCap v c (d.skeleton : Diagram Empty)).isSome := by
  have hv : (d'.skeleton : Diagram Empty).Valid ↔ (d.skeleton : Diagram Empty).Valid :=
    ⟨fun _ => h.1.skeleton, fun _ => h.2.1.skeleton⟩
  unfold unzipToCap pointsIn
  rw [h.skeleton_strandFrom, h.skeleton_strandInto, h.skeleton_strandInto]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨hv.1 h1.1, h1.2⟩ h2
  · exact absurd ⟨hv.2 h2.1, h2.2⟩ h1
  · rfl

/-- The unzip of an edge between two vertices of skeleta applies to the skeleta of two
encodings of one arrow diagram at the same time. -/
theorem Recoded.isSome_skeletonOperation_unzip {τ : ℕ → ℕ} {d d' : Diagram Unit}
    (h : Recoded τ d d') (e : End) :
    (skeletonOperation (SkeletonOp.unzip e) [(d'.skeleton : Diagram Empty)]).isSome =
      (skeletonOperation (SkeletonOp.unzip e) [(d.skeleton : Diagram Empty)]).isSome := by
  have hop : ∀ s : Diagram Empty, skeletonOperation (SkeletonOp.unzip e) [s] =
      match stemEdge s e with
      | some (v, w) =>
        if s.Valid ∧ pointsIn s v ∧ pointsOut s w ∧
            s.vertices.getD v true ≠ s.vertices.getD w true then
          some (Diagram.edgeUnzipWith v w [] [] s)
        else none
      | none => none := fun s => rfl
  have hv : (d'.skeleton : Diagram Empty).Valid ↔ (d.skeleton : Diagram Empty).Valid :=
    ⟨fun _ => h.1.skeleton, fun _ => h.2.1.skeleton⟩
  have hvert : (d'.skeleton : Diagram Empty).vertices = (d.skeleton : Diagram Empty).vertices :=
    h.2.2.2.1
  have hse : stemEdge (d'.skeleton : Diagram Empty) e =
      stemEdge (d.skeleton : Diagram Empty) e := by
    unfold stemEdge
    rw [h.skeleton_strandAt]
  rw [hop, hop, hse]
  cases stemEdge (d.skeleton : Diagram Empty) e with
  | none => rfl
  | some p =>
    obtain ⟨v, w⟩ := p
    simp only []
    unfold pointsIn pointsOut
    rw [h.skeleton_strandFrom, h.skeleton_strandFrom, h.skeleton_strandInto,
      h.skeleton_strandInto, hvert]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨hv.1 h1.1, h1.2⟩ h2
    · exact absurd ⟨hv.2 h2.1, h2.2⟩ h1
    · rfl

/-- The skeleton of a diagram with the three edges at a vertex reversed. -/
theorem skeleton_switchLegs {ρ : Type} {d : Diagram Unit} (hd : d.HasSkeleton) (v : ℕ) :
    ((ArrowOp.switchLegs v d).skeleton : Diagram ρ) =
      Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
        (Diagram.switch id (End.leg v 0) (d.skeleton : Diagram ρ))) := by
  unfold ArrowOp.switchLegs
  rw [skeleton_switch ((hasSkeleton_switch id _ _).2 ((hasSkeleton_switch id _ _).2 hd)),
    skeleton_switch ((hasSkeleton_switch id _ _).2 hd), skeleton_switch hd]

/-- Reversing the three edges at a vertex sends two encodings of one arrow diagram to two
encodings of one arrow diagram. -/
theorem Recoded.switchLegs {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') (v : ℕ) :
    Recoded τ (ArrowOp.switchLegs v d) (ArrowOp.switchLegs v d') :=
  ((h.switch _).switch _).switch _

/-- The unzip of a capped edge of skeleta applies to the skeleta of two encodings of one arrow
diagram at the same time. -/
theorem Recoded.isSome_skeletonOperation_discUnzip {τ : ℕ → ℕ} {d d' : Diagram Unit}
    (h : Recoded τ d d') (e : End) :
    (skeletonOperation (SkeletonOp.discUnzip e) [(d'.skeleton : Diagram Empty)]).isSome =
      (skeletonOperation (SkeletonOp.discUnzip e) [(d.skeleton : Diagram Empty)]).isSome := by
  have hop : ∀ s : Diagram Empty, skeletonOperation (SkeletonOp.discUnzip e) [s] =
      match cappedStem s e with
      | some (v, c, true) => unzipToCap v c s
      | some (v, c, false) =>
        (unzipToCap v c (Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
          (Diagram.switch id (End.leg v 0) s)))).map
          fun t => Diagram.switch id (End.cap s.caps) (Diagram.switch id (End.cap c) t)
      | none => none := fun s => rfl
  have hcs : cappedStem (d'.skeleton : Diagram Empty) e =
      cappedStem (d.skeleton : Diagram Empty) e := by
    unfold cappedStem
    rw [h.skeleton_strandAt]
  rw [hop, hop, hcs]
  cases cappedStem (d.skeleton : Diagram Empty) e with
  | none => rfl
  | some p =>
    obtain ⟨v, c, b⟩ := p
    cases b with
    | true => exact h.isSome_unzipToCap v c
    | false =>
      simp only [Option.isSome_map]
      rw [← skeleton_switchLegs h.2.1.1, ← skeleton_switchLegs h.1.1]
      exact (h.switchLegs v).isSome_unzipToCap v c

/-! ### Where the unzips of skeleta apply -/

/-- A strand stops at an end of the skeleton of a diagram exactly when one stops there in the
diagram. -/
theorem isSome_strandInto_skeleton {ρ : Type} (d : Diagram σ) (ε : End) :
    ((d.skeleton : Diagram ρ).strandInto ε).isSome = d.isOut ε := by
  rw [skeleton_eq_reword, strandInto_reword, Option.isSome_map]
  rfl

/-- A strand starts at an end of the skeleton of a diagram exactly when one starts there in the
diagram. -/
theorem isSome_strandFrom_skeleton {ρ : Type} (d : Diagram σ) (ε : End) :
    ((d.skeleton : Diagram ρ).strandFrom ε).isSome = (d.strandFrom ε).isSome := by
  rw [skeleton_eq_reword, strandFrom_reword, Option.isSome_map]

/-- A word without wens among its wens has no wen. -/
theorem wen_notMem_of_filter {x : List Mark}
    (h : Mark.wen ∉ x.filter fun m => decide (m = Mark.wen)) : Mark.wen ∉ x := fun hx =>
  h (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)

/-- Where the unzip of skeleta applies to the skeleton of a valid arrow diagram, at an edge
between two vertices, this edge can be unzipped as an edge between two vertices. -/
theorem edgeUnzippable_of_isSome {d : Diagram Unit} (hd : d.Valid) {e : End} {v w : ℕ}
    {l l' : Leg} {x : List Mark} (hs : d.strandAt e = some (End.leg v l, x, End.leg w l'))
    (h : (skeletonOperation (SkeletonOp.unzip e) [(d.skeleton : Diagram Empty)]).isSome) :
    EdgeUnzippable v w d ∧ edgeWord v d = x := by
  have hop : ∀ s : Diagram Empty, skeletonOperation (SkeletonOp.unzip e) [s] =
      match stemEdge s e with
      | some (v, w) =>
        if s.Valid ∧ pointsIn s v ∧ pointsOut s w ∧
            s.vertices.getD v true ≠ s.vertices.getD w true then
          some (Diagram.edgeUnzipWith v w [] [] s)
        else none
      | none => none := fun s => rfl
  have hst : (d.skeleton : Diagram Empty).strandAt e =
      some (End.leg v l, x.filter (fun m => decide (m = Mark.wen)), End.leg w l') := by
    rw [skeleton_eq_reword, strandAt_reword, hs]
    rfl
  have hse : stemEdge (d.skeleton : Diagram Empty) e =
      if l = 0 ∧ l' = 0 ∧ Mark.wen ∉ x.filter (fun m => decide (m = Mark.wen)) then
        some (v, w) else none := by
    unfold stemEdge
    rw [hst]
  rw [hop, hse] at h
  by_cases hc : l = 0 ∧ l' = 0 ∧ Mark.wen ∉ x.filter (fun m => decide (m = Mark.wen))
  · rw [if_pos hc] at h
    simp only [] at h
    obtain ⟨rfl, rfl, hwen⟩ := hc
    by_cases hC : (d.skeleton : Diagram Empty).Valid ∧ pointsIn (d.skeleton : Diagram Empty) v ∧
        pointsOut (d.skeleton : Diagram Empty) w ∧
        (d.skeleton : Diagram Empty).vertices.getD v true ≠
          (d.skeleton : Diagram Empty).vertices.getD w true
    · obtain ⟨-, hin, hout, hne⟩ := hC
      unfold pointsIn at hin
      unfold pointsOut at hout
      rw [isSome_strandInto_skeleton, isSome_strandInto_skeleton, Bool.and_eq_true] at hin
      rw [isSome_strandFrom_skeleton, isSome_strandFrom_skeleton, Bool.and_eq_true] at hout
      have hsf : d.strandFrom (End.leg v 0) = some (End.leg v 0, x, End.leg w 0) :=
        ArrowFlow.strandFrom_eq_some (ArrowFlow.sep2_of_valid hd) (ArrowFlow.strandAt_some hs).1 rfl
      have hw0 : wenCount x = 0 := List.count_eq_zero.2 (wen_notMem_of_filter hwen)
      refine ⟨⟨fun hvw => hne (by rw [hvw]), hin.1, hin.2, hout.1, hout.2, x, hsf, ?_⟩, ?_⟩
      · rw [hw0]
        exact ⟨fun h' => absurd h' hne, fun h' => absurd h' (by decide)⟩
      · unfold edgeWord
        rw [hsf]
    · rw [if_neg hC] at h
      cases h
  · rw [if_neg hc] at h
    cases h

/-- Where the unzip of a capped edge of skeleta applies to the skeleton of a diagram, the
capped edge can be unzipped. -/
theorem discUnzippable_of_isSome_unzipToCap {D : Diagram Unit} {v c : ℕ}
    (h : (unzipToCap v c (D.skeleton : Diagram Empty)).isSome) : DiscUnzippable v c D := by
  unfold unzipToCap at h
  split_ifs at h with hC
  · obtain ⟨-, hsf, hin⟩ := hC
    unfold pointsIn at hin
    rw [isSome_strandInto_skeleton, isSome_strandInto_skeleton, Bool.and_eq_true] at hin
    rw [skeleton_eq_reword, strandFrom_reword] at hsf
    cases hs : D.strandFrom (End.leg v 0) with
    | none =>
      rw [hs] at hsf
      cases hsf
    | some t =>
      rw [hs] at hsf
      obtain ⟨a, y, b⟩ := t
      have e := Option.some.inj hsf
      have ea : a = End.leg v 0 := (Prod.mk.inj e).1
      have eb : b = End.cap c := (Prod.mk.inj (Prod.mk.inj e).2).2
      subst ea eb
      exact ⟨hin.1, hin.2, y, hs⟩
  · cases h

/-- Where the unzip of a capped edge of skeleta applies to the skeleton of a valid arrow
diagram, at an edge from a vertex to a cap, this edge starts at the stem of the vertex and can
be unzipped as a capped edge. -/
theorem discUnzippable_of_isSome {d : Diagram Unit} (hd : d.Valid) {e : End} {v c : ℕ} {l : Leg}
    {x : List Mark} (hs : d.strandAt e = some (End.leg v l, x, End.cap c))
    (h : (skeletonOperation (SkeletonOp.discUnzip e) [(d.skeleton : Diagram Empty)]).isSome) :
    DiscUnzippable v c d ∧ d.strandFrom (End.leg v 0) = some (End.leg v 0, x, End.cap c) := by
  have hop : ∀ s : Diagram Empty, skeletonOperation (SkeletonOp.discUnzip e) [s] =
      match cappedStem s e with
      | some (v, c, true) => unzipToCap v c s
      | some (v, c, false) =>
        (unzipToCap v c (Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
          (Diagram.switch id (End.leg v 0) s)))).map
          fun t => Diagram.switch id (End.cap s.caps) (Diagram.switch id (End.cap c) t)
      | none => none := fun s => rfl
  have hst : (d.skeleton : Diagram Empty).strandAt e =
      some (End.leg v l, x.filter (fun m => decide (m = Mark.wen)), End.cap c) := by
    rw [skeleton_eq_reword, strandAt_reword, hs]
    rfl
  have hcs : cappedStem (d.skeleton : Diagram Empty) e =
      if l = 0 then some (v, c, true) else none := by
    unfold cappedStem
    rw [hst]
  rw [hop, hcs] at h
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl] at h
    exact ⟨discUnzippable_of_isSome_unzipToCap h,
      ArrowFlow.strandFrom_eq_some (ArrowFlow.sep2_of_valid hd) (ArrowFlow.strandAt_some hs).1 rfl⟩
  · rw [if_neg hl] at h
    cases h

/-- Where the unzip of a capped edge of skeleta applies to the skeleton of a valid arrow
diagram, at an edge from a cap to a vertex, this edge, once the three edges at the vertex are
reversed, starts at the stem of the vertex and can be unzipped as a capped edge. -/
theorem discUnzippable_switchLegs_of_isSome {d : Diagram Unit} (hd : d.Valid) {e : End}
    {v c : ℕ} {l : Leg} {x : List Mark} (hs : d.strandAt e = some (End.cap c, x, End.leg v l))
    (h : (skeletonOperation (SkeletonOp.discUnzip e) [(d.skeleton : Diagram Empty)]).isSome) :
    DiscUnzippable v c (ArrowOp.switchLegs v d) ∧
      (ArrowOp.switchLegs v d).strandFrom (End.leg v 0) =
        some (End.leg v 0, x.reverse, End.cap c) := by
  have hop : ∀ s : Diagram Empty, skeletonOperation (SkeletonOp.discUnzip e) [s] =
      match cappedStem s e with
      | some (v, c, true) => unzipToCap v c s
      | some (v, c, false) =>
        (unzipToCap v c (Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
          (Diagram.switch id (End.leg v 0) s)))).map
          fun t => Diagram.switch id (End.cap s.caps) (Diagram.switch id (End.cap c) t)
      | none => none := fun s => rfl
  have hst : (d.skeleton : Diagram Empty).strandAt e =
      some (End.cap c, x.filter (fun m => decide (m = Mark.wen)), End.leg v l) := by
    rw [skeleton_eq_reword, strandAt_reword, hs]
    rfl
  have hcs : cappedStem (d.skeleton : Diagram Empty) e =
      if l = 0 then some (v, c, false) else none := by
    unfold cappedStem
    rw [hst]
  rw [hop, hcs] at h
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl] at h
    simp only [Option.isSome_map] at h
    rw [← skeleton_switchLegs hd.1] at h
    have hD := discUnzippable_of_isSome_unzipToCap h
    obtain ⟨w, w₁, w₂, e₁, e₂, hS, h1, h2⟩ :=
      ArrowSpace.exists_mem_strands_of_discUnzippable_switchLegs hd hD
    have hx : w = x := by
      have e := (ArrowFlow.sep2_of_valid hd).eq_of_stop hS (ArrowFlow.strandAt_some hs).1 rfl
      exact (Prod.mk.inj (Prod.mk.inj e).2).1
    subst hx
    obtain ⟨hv, -, c0, -, -, -⟩ := ArrowSpace.switchLegs_spec ℚ hd hS h1 h2
    exact ⟨hD, ArrowFlow.strandFrom_eq_some (ArrowFlow.sep2_of_valid hv) c0 rfl⟩
  · rw [if_neg hl] at h
    cases h

end Diagram

/-! ### The lifts of the arrow ends of an edge -/

namespace ArrowOp

/-- The lifts of a word whose marks are changed are the lifts of the word, changed. -/
theorem lifts_map (g : Mark → Mark) (x : List Mark) :
    lifts (x.map g) = (lifts x).map fun p => (p.1.map g, p.2.map g) := by
  induction x with
  | nil => rfl
  | cons m x ih =>
    show (lifts (x.map g)).flatMap (fun p => [(g m :: p.1, p.2), (p.1, g m :: p.2)]) =
      ((lifts x).flatMap fun p => [(m :: p.1, p.2), (p.1, m :: p.2)]).map
        fun p => (p.1.map g, p.2.map g)
    rw [ih, List.flatMap_map, List.map_flatMap]
    rfl

/-- The two words of a lift carry together the marks of the word. -/
theorem perm_of_mem_lifts {x : List Mark} {p : List Mark × List Mark} (hp : p ∈ lifts x) :
    (p.1 ++ p.2).Perm x := by
  induction x generalizing p with
  | nil =>
    have e : p = ([], []) := List.mem_singleton.1 hp
    subst e
    exact List.Perm.refl _
  | cons m x ih =>
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 hp
    rcases List.mem_cons.1 hpq with e | hpq
    · subst e
      exact (ih hq).cons m
    · have e : p = (q.1, m :: q.2) := List.mem_singleton.1 hpq
      subst e
      exact List.perm_middle.trans ((ih hq).cons m)

/-- Renumbering the arrows keeps the number of arrow ends of a word. -/
theorem endCount_map (τ : ℕ → ℕ) (x : List Mark) :
    endCount (x.map (Mark.map τ)) = endCount x := by
  unfold endCount
  rw [List.countP_map]
  refine List.countP_congr fun m _ => ?_
  rcases m with (c | c) | u <;> rfl

/-- Two signed sums of arrow diagrams, given as the lists of their terms, agree up to the
encoding: term by term, the signs are equal and the diagrams are two encodings of one arrow
diagram. -/
def SameTerms (ts ts' : List (ℤ × Diagram Unit)) : Prop :=
  List.Forall₂ (fun t t' => t.1 = t'.1 ∧ ∃ τ, Recoded τ t.2 t'.2) ts ts'

end ArrowOp

/-! ### The operations on an edge with ends -/

/-- The terms of the orientation switch of an edge of one diagram. -/
theorem arrowTerms_switch (e : End) (D : Diagram Unit) :
    arrowTerms (DiagramOp.switch e) [D] =
      match D.strandAt e with
      | some (_, x, _) =>
        if D.Valid then some [((-1) ^ ArrowOp.endCount x, D.switch id e)] else none
      | none => none :=
  rfl

/-- The terms of the wenjugation of one diagram. -/
theorem arrowTerms_wenjugate (D : Diagram Unit) :
    arrowTerms DiagramOp.wenjugate [D] = if D.Valid then some (ArrowOp.wenjugate D) else none :=
  rfl

/-- The terms of the deletion of a long strand of one diagram. -/
theorem arrowTerms_delete (e : End) (D : Diagram Unit) :
    arrowTerms (DiagramOp.delete e) [D] =
      match D.strandAt e with
      | some (End.tangle _, x, End.tangle _) =>
        if D.Valid then
          some (if ArrowOp.endCount x = 0 then [(1, Diagram.delete e D)] else [])
        else none
      | _ => none :=
  rfl

/-- The terms of the unzip of an edge between two vertices of one diagram. -/
theorem arrowTerms_unzip (e : End) (D : Diagram Unit) :
    arrowTerms (DiagramOp.unzip e) [D] =
      match D.strandAt e with
      | some (End.leg v _, x, End.leg w _) =>
        if D.Valid ∧ (skeletonOperation (SkeletonOp.unzip e) [D.skeleton]).isSome then
          some ((ArrowOp.lifts x).map fun p => (1, Diagram.edgeUnzipWith v w p.1 p.2 D))
        else none
      | _ => none :=
  rfl

/-- The terms of the unzip of a capped edge of one diagram. -/
theorem arrowTerms_discUnzip (e : End) (D : Diagram Unit) :
    arrowTerms (DiagramOp.discUnzip e) [D] =
      if D.Valid ∧ (skeletonOperation (SkeletonOp.discUnzip e) [D.skeleton]).isSome then
        match D.strandAt e with
        | some (End.leg v _, x, End.cap c) =>
          some ((ArrowOp.lifts x).map fun p => ((1 : ℤ), Diagram.discUnzipWith v c p.1 p.2 D))
        | some (End.cap c, x, End.leg v _) =>
          some ((ArrowOp.lifts x).map fun p =>
            ((1 : ℤ), Diagram.switch id (End.cap D.caps) (Diagram.switch id (End.cap c)
              (Diagram.discUnzipWith v c p.1.reverse p.2.reverse
                (Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
                  (Diagram.switch id (End.leg v 0) D)))))))
        | _ => none
      else none :=
  rfl

/-- The orientation switch of an edge sends two encodings of one arrow diagram to the same
signed sum, up to the encoding. -/
theorem arrowTerms_switch_recoded {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    (e : End) :
    Option.Rel ArrowOp.SameTerms (arrowTerms (DiagramOp.switch e) [d])
      (arrowTerms (DiagramOp.switch e) [d']) := by
  rw [arrowTerms_switch, arrowTerms_switch, h.strandAt_eq e]
  cases d.strandAt e with
  | none => exact Option.Rel.none
  | some s =>
    obtain ⟨a, x, b⟩ := s
    simp only [Option.map_some]
    rw [if_pos h.1, if_pos h.2.1, ArrowOp.endCount_map]
    exact Option.Rel.some (List.Forall₂.cons ⟨rfl, τ, h.switch e⟩ List.Forall₂.nil)

/-- Changing the types of all vertices sends two encodings of one arrow diagram to two encodings
of one arrow diagram. -/
theorem Diagram.Recoded.map_not {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') :
    Recoded τ (d.setVertices (d.vertices.map not)) (d'.setVertices (d'.vertices.map not)) :=
  ⟨ArrowSpace.valid_map_not h.1, ArrowSpace.valid_map_not h.2.1, h.2.2.1,
    congrArg (List.map not) h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

/-- Wenjugation sends two encodings of one arrow diagram to the same signed sum, up to the
encoding. -/
theorem arrowTerms_wenjugate_recoded {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') :
    Option.Rel ArrowOp.SameTerms (arrowTerms DiagramOp.wenjugate [d])
      (arrowTerms DiagramOp.wenjugate [d']) := by
  have e : ArrowOp.wenjugate d =
      [((-1) ^ d.chords.length, d.setVertices (d.vertices.map not))] :=
    ArrowSpace.aux_wenjugate h.1 rfl
  have e' : ArrowOp.wenjugate d' =
      [((-1) ^ d.chords.length, d'.setVertices (d'.vertices.map not))] :=
    ArrowSpace.aux_wenjugate h.2.1 (congrArg List.length h.2.2.2.2.2.1)
  rw [arrowTerms_wenjugate, arrowTerms_wenjugate, if_pos h.1, if_pos h.2.1, e, e']
  exact Option.Rel.some (List.Forall₂.cons ⟨rfl, τ, h.map_not⟩ List.Forall₂.nil)

/-- The deletion of a long strand sends two encodings of one arrow diagram to the same signed
sum, up to the encoding. -/
theorem arrowTerms_delete_recoded {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    (e : End) :
    Option.Rel ArrowOp.SameTerms (arrowTerms (DiagramOp.delete e) [d])
      (arrowTerms (DiagramOp.delete e) [d']) := by
  rw [arrowTerms_delete, arrowTerms_delete, h.strandAt_eq e]
  cases hs : d.strandAt e with
  | none => exact Option.Rel.none
  | some s =>
    obtain ⟨a, x, b⟩ := s
    rcases a with i | a
    · rcases b with j | b
      · simp only [Option.map_some]
        rw [if_pos h.1, if_pos h.2.1, ArrowOp.endCount_map]
        by_cases hx : ArrowOp.endCount x = 0
        · rw [if_pos hx, if_pos hx]
          have hw : (wordAt e d).countP ArrowOp.isArrowEnd = 0 := by
            unfold wordAt
            rw [hs]
            exact hx
          exact Option.Rel.some (List.Forall₂.cons ⟨rfl, τ, h.delete hw⟩ List.Forall₂.nil)
        · rw [if_neg hx, if_neg hx]
          exact Option.Rel.some List.Forall₂.nil
      · exact Option.Rel.none
    · exact Option.Rel.none

/-- The unzip of an edge between two vertices sends two encodings of one arrow diagram to the
same signed sum, up to the encoding. -/
theorem arrowTerms_unzip_recoded {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    (e : End) :
    Option.Rel ArrowOp.SameTerms (arrowTerms (DiagramOp.unzip e) [d])
      (arrowTerms (DiagramOp.unzip e) [d']) := by
  rw [arrowTerms_unzip, arrowTerms_unzip, h.strandAt_eq e]
  cases hs : d.strandAt e with
  | none => exact Option.Rel.none
  | some s =>
    obtain ⟨a, x, b⟩ := s
    rcases a with i | ⟨v, l⟩ | k
    · exact Option.Rel.none
    · rcases b with j | ⟨w, l'⟩ | k'
      · exact Option.Rel.none
      · simp only [Option.map_some]
        rw [h.isSome_skeletonOperation_unzip e]
        by_cases hc : (skeletonOperation (SkeletonOp.unzip e)
            [(d.skeleton : Diagram Empty)]).isSome = true
        · rw [if_pos ⟨h.1, hc⟩, if_pos ⟨h.2.1, hc⟩, ArrowOp.lifts_map, List.map_map]
          obtain ⟨hU, hw⟩ := edgeUnzippable_of_isSome h.1 hs hc
          refine Option.Rel.some ?_
          unfold ArrowOp.SameTerms
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          intro p hp
          refine ⟨rfl, τ, h.edgeUnzipWith hU ?_⟩
          rw [hw]
          exact (ArrowOp.perm_of_mem_lifts hp).filter _
        · rw [if_neg fun hh => hc hh.2, if_neg fun hh => hc hh.2]
          exact Option.Rel.none
      · exact Option.Rel.none
    · exact Option.Rel.none

/-- The unzip of a capped edge sends two encodings of one arrow diagram to the same signed sum,
up to the encoding. -/
theorem arrowTerms_discUnzip_recoded {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    (e : End) :
    Option.Rel ArrowOp.SameTerms (arrowTerms (DiagramOp.discUnzip e) [d])
      (arrowTerms (DiagramOp.discUnzip e) [d']) := by
  rw [arrowTerms_discUnzip, arrowTerms_discUnzip, h.isSome_skeletonOperation_discUnzip e]
  by_cases hc : (skeletonOperation (SkeletonOp.discUnzip e)
      [(d.skeleton : Diagram Empty)]).isSome = true
  · rw [if_pos ⟨h.1, hc⟩, if_pos ⟨h.2.1, hc⟩, h.strandAt_eq e]
    cases hs : d.strandAt e with
    | none => exact Option.Rel.none
    | some s =>
      obtain ⟨a, x, b⟩ := s
      rcases a with i | ⟨v, l⟩ | c
      · exact Option.Rel.none
      · rcases b with j | ⟨w, l'⟩ | c
        · exact Option.Rel.none
        · exact Option.Rel.none
        · simp only [Option.map_some]
          rw [ArrowOp.lifts_map, List.map_map]
          obtain ⟨hD, hsf⟩ := discUnzippable_of_isSome h.1 hs hc
          refine Option.Rel.some ?_
          unfold ArrowOp.SameTerms
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          intro p hp
          exact ⟨rfl, τ, h.discUnzipWith hD hsf ((ArrowOp.perm_of_mem_lifts hp).filter _)⟩
      · rcases b with j | ⟨v, l'⟩ | c'
        · exact Option.Rel.none
        · simp only [Option.map_some]
          rw [ArrowOp.lifts_map, List.map_map]
          obtain ⟨hD, hsf⟩ := discUnzippable_switchLegs_of_isSome h.1 hs hc
          have hcaps : d'.caps = d.caps := h.2.2.2.2.1
          refine Option.Rel.some ?_
          unfold ArrowOp.SameTerms
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          intro p hp
          have hperm : ((p.1.reverse ++ p.2.reverse).filter fun x => x ≠ Mark.wen).Perm
              (x.reverse.filter fun x => x ≠ Mark.wen) :=
            ((((List.reverse_perm p.1).append (List.reverse_perm p.2)).trans
              (ArrowOp.perm_of_mem_lifts hp)).trans (List.reverse_perm x).symm).filter _
          refine ⟨rfl, τ, ?_⟩
          simp only [Function.comp_apply]
          rw [hcaps, ← List.map_reverse, ← List.map_reverse]
          exact (((h.switchLegs v).discUnzipWith hD hsf hperm).switch (End.cap c)).switch
            (End.cap d.caps)
        · exact Option.Rel.none
  · rw [if_neg fun hh => hc hh.2, if_neg fun hh => hc hh.2]
    exact Option.Rel.none

/-! ### Wiring diagrams -/

/-- Two lists of encodings of the same arrow diagrams are lists of valid diagrams with the same
directions at the tangle ends. -/
theorem forall₂_recoded_spec {l l' : List (Diagram Unit)}
    (h : List.Forall₂ (fun d d' => ∃ τ, Recoded τ d d') l l') :
    (∀ d ∈ l, d.Valid) ∧ (∀ d ∈ l', d.Valid) ∧ l'.map boundary = l.map boundary := by
  induction h with
  | nil =>
    exact ⟨fun _ hd => absurd hd List.not_mem_nil, fun _ hd => absurd hd List.not_mem_nil, rfl⟩
  | cons hab _ ih =>
    obtain ⟨τ, hτ⟩ := hab
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨List.forall_mem_cons.2 ⟨hτ.1, h1⟩, List.forall_mem_cons.2 ⟨hτ.2.1, h2⟩, ?_⟩
    rw [List.map_cons, List.map_cons, hτ.boundary_eq, h3]

/-- A wiring diagram sends two lists of encodings of the same arrow diagrams to the same signed
sum, up to the encoding. -/
theorem arrowTerms_wire_recoded {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {l l' : List (Diagram Unit)}
    (h : List.Forall₂ (fun d d' => ∃ τ, Recoded τ d d') l l') :
    Option.Rel ArrowOp.SameTerms (arrowTerms (DiagramOp.wire W) l)
      (arrowTerms (DiagramOp.wire W) l') := by
  have e1 : ∀ L : List (Diagram Unit), arrowTerms (DiagramOp.wire W) L =
      if (∀ d ∈ L, d.Valid) ∧ L.map boundary = ins then some [(1, Diagram.rewire W (juxtAll L))]
      else none := fun L => rfl
  obtain ⟨hv, hv', hb⟩ := forall₂_recoded_spec h
  rw [e1, e1, hb]
  by_cases hc : l.map boundary = ins
  · rw [if_pos ⟨hv, hc⟩, if_pos ⟨hv', hc⟩]
    obtain ⟨τ, hτ⟩ := Recoded.juxtAll h
    obtain ⟨τ', hτ'⟩ := hτ.rewire W
    exact Option.Rel.some (List.Forall₂.cons ⟨rfl, τ', hτ'⟩ List.Forall₂.nil)
  · rw [if_neg fun hh => hc hh.2, if_neg fun hh => hc hh.2]
    exact Option.Rel.none

/-! ### All operations of the first kind -/

/-- **The operations on arrow diagrams do not depend on the encoding**: a wiring diagram, an
operation on an edge with ends or wenjugation is defined on a list of arrow diagrams exactly when
it is defined on a list of other encodings of the same arrow diagrams, and the two signed sums
agree up to the encoding, term by term. -/
theorem arrowTerms_recoded (o : DiagramOp) {l l' : List (Diagram Unit)}
    (h : List.Forall₂ (fun d d' => ∃ τ, Recoded τ d d') l l') :
    Option.Rel ArrowOp.SameTerms (arrowTerms o l) (arrowTerms o l') := by
  rcases o with ⟨ins, out, W⟩ | (e | e | e) | (e | ⟨⟩)
  · exact arrowTerms_wire_recoded W h
  all_goals
    cases h with
    | nil => exact Option.Rel.none
    | cons hab ht =>
      cases ht with
      | nil =>
        obtain ⟨τ, hτ⟩ := hab
        first
          | exact arrowTerms_switch_recoded hτ e
          | exact arrowTerms_unzip_recoded hτ e
          | exact arrowTerms_discUnzip_recoded hτ e
          | exact arrowTerms_delete_recoded hτ e
          | exact arrowTerms_wenjugate_recoded hτ
      | cons _ _ => exact Option.Rel.none

/-! ### The operations on a closed component -/

namespace Diagram

/-- Replacing the closed components of a valid diagram by closed components with the same arrow
ends gives a valid diagram. -/
theorem valid_setLoops {d : Diagram Unit} (hd : d.Valid) {L : List (List Mark)}
    (hL : (L.flatten.filter fun x => x ≠ Mark.wen).Perm
      (d.loops.flatten.filter fun x => x ≠ Mark.wen)) : (d.setLoops L).Valid := by
  refine ⟨hd.1, ?_⟩
  have hm : ((d.setLoops L).marks.filter fun x => x ≠ Mark.wen).Perm
      (d.marks.filter fun x => x ≠ Mark.wen) := by
    unfold marks words setLoops
    simp only [strands_mk, loops_mk, List.flatten_append, List.filter_append]
    exact hL.append_left _
  exact hm.trans hd.2

/-- Two encodings of one arrow diagram whose closed components are replaced by closed components
that agree up to the numbers of the arrows, the order and the starting points are two encodings
of one arrow diagram. -/
theorem Recoded.setLoops {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d')
    {L L' : List (List Mark)} (hv : (d.setLoops L).Valid) (hv' : (d'.setLoops L').Valid)
    (hc : (L'.map fun w : List Mark => (w : Cycle Mark)).Perm
      ((L.map (List.map (Mark.map τ))).map fun w : List Mark => (w : Cycle Mark))) :
    Recoded τ (d.setLoops L) (d'.setLoops L') := by
  refine ⟨hv, hv', h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
  rw [cycles_eq, cycles_eq]
  exact hc

end Diagram

namespace ArrowOp

/-- Replacing equal entries of two lists that are permutations of each other by one new entry
gives two lists that are permutations of each other. -/
theorem perm_set_set {α : Type*} {M M' : List α} (h : M'.Perm M) {i j : ℕ} (hi : i < M.length)
    (hj : j < M'.length) (he : M'[j] = M[i]) (c : α) : (M'.set j c).Perm (M.set i c) := by
  have h1 : (M'.eraseIdx j).Perm (M.eraseIdx i) :=
    (List.perm_eraseIdx_of_getElem?_eq (by
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi, he])).2 h
  exact (List.set_perm_cons_eraseIdx hj c).trans
    ((h1.cons c).trans (List.set_perm_cons_eraseIdx hi c).symm)

/-- Removing equal entries of two lists that are permutations of each other gives two lists
that are permutations of each other. -/
theorem perm_eraseIdx_eraseIdx {α : Type*} {M M' : List α} (h : M'.Perm M) {i j : ℕ}
    (hi : i < M.length) (hj : j < M'.length) (he : M'[j] = M[i]) :
    (M'.eraseIdx j).Perm (M.eraseIdx i) :=
  (List.perm_eraseIdx_of_getElem?_eq (by
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi, he])).2 h

/-- **The operations on a closed component do not depend on the encoding**: the closed
component number `i` of an arrow diagram is the closed component of some number `j` of another
encoding of it, and the orientation switch and the deletion of the one and of the other are
defined together and give the same signed sums, up to the encoding, term by term. -/
theorem loopTerms_recoded {τ : ℕ → ℕ} {d d' : Diagram Unit} (h : Recoded τ d d') {i : ℕ}
    (hi : i < d.loops.length) :
    ∃ j, j < d'.loops.length ∧
      Option.Rel SameTerms (loopTerms (LoopOp.switch i) [d]) (loopTerms (LoopOp.switch j) [d']) ∧
      Option.Rel SameTerms (loopTerms (LoopOp.delete i) [d])
        (loopTerms (LoopOp.delete j) [d']) := by
  have hloops : (d'.loops.map fun w : List Mark => (w : Cycle Mark)).Perm
      ((d.loops.map (List.map (Mark.map τ))).map fun w : List Mark => (w : Cycle Mark)) := by
    have h6 := h.2.2.2.2.2.2.2
    rw [cycles_eq, cycles_eq] at h6
    exact h6
  have hmem : ((d.loops[i].map (Mark.map τ) : List Mark) : Cycle Mark) ∈
      d'.loops.map fun w : List Mark => (w : Cycle Mark) :=
    hloops.mem_iff.2 (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩, rfl⟩)
  obtain ⟨x', hx', hcx⟩ := List.mem_map.1 hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx'
  have hrot : d'.loops[j] ~r d.loops[i].map (Mark.map τ) := Cycle.coe_eq_coe.1 hcx
  have hgi : d.loops[i]? = some d.loops[i] := List.getElem?_eq_getElem hi
  have hgj : d'.loops[j]? = some d'.loops[j] := List.getElem?_eq_getElem hj
  have hlen : i < ((d.loops.map (List.map (Mark.map τ))).map
      fun w : List Mark => (w : Cycle Mark)).length := by
    rw [List.length_map, List.length_map]
    exact hi
  have hlen' : j < (d'.loops.map fun w : List Mark => (w : Cycle Mark)).length := by
    rw [List.length_map]
    exact hj
  have hget : (d'.loops.map fun w : List Mark => (w : Cycle Mark))[j] =
      ((d.loops.map (List.map (Mark.map τ))).map fun w : List Mark => (w : Cycle Mark))[i] := by
    rw [List.getElem_map, List.getElem_map, List.getElem_map]
    exact hcx
  have hend : endCount d'.loops[j] = endCount d.loops[i] := by
    rw [← endCount_map τ d.loops[i]]
    exact hrot.perm.countP_eq _
  have hsplit : ∀ {D : Diagram Unit} {k : ℕ} (hk : k < D.loops.length),
      D.loops.flatten.Perm (D.loops[k] ++ (D.loops.eraseIdx k).flatten) := fun hk =>
    (List.getElem_cons_eraseIdx_perm hk).symm.flatten
  refine ⟨j, hj, ?_, ?_⟩
  · have e1 : ∀ (D : Diagram Unit) (k : ℕ), loopTerms (LoopOp.switch k) [D] =
        match D.loops[k]? with
        | some x =>
          if D.Valid then
            some [((-1) ^ endCount x, D.setLoops (D.loops.set k x.reverse))]
          else none
        | none => none := fun D k => rfl
    rw [e1, e1, hgi, hgj]
    simp only []
    rw [if_pos h.1, if_pos h.2.1, hend]
    have hflat : ∀ {D : Diagram Unit} {k : ℕ} (hk : k < D.loops.length),
        ((D.loops.set k D.loops[k].reverse).flatten.filter fun x => x ≠ Mark.wen).Perm
          (D.loops.flatten.filter fun x => x ≠ Mark.wen) := fun {D k} hk => by
      refine List.Perm.filter _ ?_
      refine ((List.set_perm_cons_eraseIdx hk _).flatten).trans ?_
      rw [List.flatten_cons]
      exact ((List.reverse_perm _).append_right _).trans (hsplit hk).symm
    refine Option.Rel.some (List.Forall₂.cons ⟨rfl, τ, h.setLoops (valid_setLoops h.1 (hflat hi))
      (valid_setLoops h.2.1 (hflat hj)) ?_⟩ List.Forall₂.nil)
    rw [List.map_set, List.map_set, List.map_set]
    have hc : ((d'.loops[j].reverse : List Mark) : Cycle Mark) =
        ((d.loops[i].reverse.map (Mark.map τ) : List Mark) : Cycle Mark) := by
      rw [List.map_reverse]
      exact Cycle.coe_eq_coe.2 hrot.reverse
    rw [hc]
    exact perm_set_set hloops hlen hlen' hget _
  · have e1 : ∀ (D : Diagram Unit) (k : ℕ), loopTerms (LoopOp.delete k) [D] =
        match D.loops[k]? with
        | some x =>
          if D.Valid then
            some (if endCount x = 0 then [(1, D.setLoops (D.loops.eraseIdx k))] else [])
          else none
        | none => none := fun D k => rfl
    rw [e1, e1, hgi, hgj]
    simp only []
    rw [if_pos h.1, if_pos h.2.1, hend]
    by_cases hx : endCount d.loops[i] = 0
    · rw [if_pos hx, if_pos hx]
      have hflat : ∀ {D : Diagram Unit} {k : ℕ} (hk : k < D.loops.length),
          endCount D.loops[k] = 0 →
          ((D.loops.eraseIdx k).flatten.filter fun x => x ≠ Mark.wen).Perm
            (D.loops.flatten.filter fun x => x ≠ Mark.wen) := fun {D k} hk h0 => by
        have hnil : (D.loops[k].filter fun x => x ≠ Mark.wen) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          exact List.countP_eq_zero.1 h0 a ha
        have h2 := ((hsplit hk).filter fun x => x ≠ Mark.wen).symm
        rw [List.filter_append, hnil, List.nil_append] at h2
        exact h2
      refine Option.Rel.some (List.Forall₂.cons ⟨rfl, τ,
        h.setLoops (valid_setLoops h.1 (hflat hi hx))
          (valid_setLoops h.2.1 (hflat hj (hend.trans hx))) ?_⟩ List.Forall₂.nil)
      rw [← List.eraseIdx_map, ← List.eraseIdx_map, ← List.eraseIdx_map]
      exact perm_eraseIdx_eraseIdx hloops hlen hlen' hget
    · rw [if_neg hx, if_neg hx]
      exact Option.Rel.some List.Forall₂.nil

end ArrowOp

/-! ### The operations on formal combinations -/

/-- An operation is not defined on a list with a diagram that is not valid. -/
theorem arrowTerms_eq_none_of_not_valid (o : DiagramOp) {l : List (Diagram Unit)}
    (h : ¬ ∀ d ∈ l, d.Valid) : arrowTerms o l = none := by
  rcases o with ⟨ins, out, W⟩ | (e | e | e) | (e | ⟨⟩)
  · exact if_neg fun hh => h hh.1
  all_goals
    rcases l with _ | ⟨d, _ | ⟨d₂, l⟩⟩
    · rfl
    · have hd : ¬ d.Valid := fun hd => h (List.forall_mem_singleton.2 hd)
      first
        | exact if_neg hd
        | exact if_neg fun hh => hd hh.1
        | (show arrowTerms (DiagramOp.switch e) [d] = none
           rw [arrowTerms_switch]
           cases d.strandAt e with
           | none => rfl
           | some s => exact if_neg hd)
        | (show arrowTerms (DiagramOp.unzip e) [d] = none
           rw [arrowTerms_unzip]
           cases d.strandAt e with
           | none => rfl
           | some s =>
             obtain ⟨a, x, b⟩ := s
             rcases a with i | ⟨v, l⟩ | k
             · rfl
             · rcases b with j | ⟨w, l'⟩ | k'
               · rfl
               · exact if_neg fun hh => hd hh.1
               · rfl
             · rfl)
        | (show arrowTerms (DiagramOp.delete e) [d] = none
           rw [arrowTerms_delete]
           cases d.strandAt e with
           | none => rfl
           | some s =>
             obtain ⟨a, x, b⟩ := s
             rcases a with i | a
             · rcases b with j | b
               · exact if_neg hd
               · rfl
             · rfl)
    · rfl

namespace ArrowOp

variable (K : Type*) [Field K]

/-- The formal combinations of arrow diagrams that vanish when the encodings of one arrow
diagram are identified: the span of the differences of two valid diagrams that are equal as
diagrams on a skeleton or differ by the numbers of their arrows. -/
noncomputable def recodeSpan : Submodule K (Diagram Unit →₀ K) :=
  Submodule.span K {r | ∃ d d' : Diagram Unit, d.Valid ∧ d'.Valid ∧
    (Same d d' ∨ ∃ τ : ℕ → ℕ, d' = d.mapMarks (Mark.map τ)) ∧
    r = Finsupp.single d 1 - Finsupp.single d' 1}

/-- The difference of two encodings of one arrow diagram vanishes when the encodings are
identified. -/
theorem single_sub_single_mem_recodeSpan {τ : ℕ → ℕ} {d d' : Diagram Unit}
    (h : Recoded τ d d') :
    (Finsupp.single d 1 - Finsupp.single d' 1 : Diagram Unit →₀ K) ∈ recodeSpan K := by
  have h1 : (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map τ)) 1 :
      Diagram Unit →₀ K) ∈ recodeSpan K :=
    Submodule.subset_span ⟨d, _, h.1, h.valid_mapMarks, Or.inr ⟨τ, rfl⟩, rfl⟩
  have h2 : (Finsupp.single (d.mapMarks (Mark.map τ)) 1 - Finsupp.single d' 1 :
      Diagram Unit →₀ K) ∈ recodeSpan K :=
    Submodule.subset_span ⟨_, d', h.valid_mapMarks, h.2.1, Or.inl h.2.2, rfl⟩
  have h3 := Submodule.add_mem _ h1 h2
  rwa [sub_add_sub_cancel] at h3

/-- The difference of two signed sums that agree up to the encoding vanishes when the encodings
are identified. -/
theorem formalSum_sub_mem_recodeSpan {ts ts' : List (ℤ × Diagram Unit)} (h : SameTerms ts ts') :
    ArrowRel.formalSum K ts - ArrowRel.formalSum K ts' ∈ recodeSpan K := by
  have e : ∀ (t : ℤ × Diagram Unit) (ts : List (ℤ × Diagram Unit)),
      ArrowRel.formalSum K (t :: ts) =
        Finsupp.single t.2 (t.1 : K) + ArrowRel.formalSum K ts := fun t ts => by
    simp [ArrowRel.formalSum]
  induction h with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons t t' ts ts' hab _ ih =>
    obtain ⟨hc, τ, hτ⟩ := hab
    rw [e, e, add_sub_add_comm, hc]
    refine Submodule.add_mem _ ?_ ih
    have e2 : (Finsupp.single t.2 (t'.1 : K) - Finsupp.single t'.2 (t'.1 : K) :
        Diagram Unit →₀ K) = (t'.1 : K) • (Finsupp.single t.2 1 - Finsupp.single t'.2 1) := by
      rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e2]
    exact Submodule.smul_mem _ _ (single_sub_single_mem_recodeSpan K hτ)

/-- On two lists of arrow diagrams that are equal or encodings of the same arrow diagrams, entry
by entry, the values of an operation differ by a combination that vanishes when the encodings
are identified. -/
theorem getD_arrowTerms_sub_mem_recodeSpan (o : DiagramOp) {l l' : List (Diagram Unit)}
    (h : List.Forall₂ (fun d d' => d = d' ∨ ∃ τ, Recoded τ d d') l l') :
    ((arrowTerms o l).map (ArrowRel.formalSum K)).getD 0 -
      ((arrowTerms o l').map (ArrowRel.formalSum K)).getD 0 ∈ recodeSpan K := by
  by_cases hv : ∀ d ∈ l, d.Valid
  · have h' : List.Forall₂ (fun d d' => ∃ τ, Recoded τ d d') l l' := by
      induction h with
      | nil => exact List.Forall₂.nil
      | cons hab _ ih =>
        obtain ⟨hd, hl⟩ := List.forall_mem_cons.1 hv
        refine List.Forall₂.cons ?_ (ih hl)
        rcases hab with rfl | hab
        · exact ⟨id, Recoded.refl hd⟩
        · exact hab
    have hr := arrowTerms_recoded o h'
    generalize arrowTerms o l = a at hr ⊢
    generalize arrowTerms o l' = b at hr ⊢
    cases hr with
    | none =>
      rw [sub_self]
      exact Submodule.zero_mem _
    | some hts => exact formalSum_sub_mem_recodeSpan K hts
  · have hv' : ¬ ∀ d ∈ l', d.Valid := by
      induction h with
      | nil => exact hv
      | cons hab _ ih =>
        intro hall
        obtain ⟨hd', hl'⟩ := List.forall_mem_cons.1 hall
        refine hv (List.forall_mem_cons.2 ⟨?_, ?_⟩)
        · rcases hab with rfl | ⟨τ, hτ⟩
          · exact hd'
          · exact hτ.1
        · by_contra hl
          exact ih hl hl'
    rw [arrowTerms_eq_none_of_not_valid o hv, arrowTerms_eq_none_of_not_valid o hv', sub_self]
    exact Submodule.zero_mem _

/-- Two rules whose values differ by members of a subspace have extensions whose values differ
by members of the subspace. -/
theorem extend_sub_mem_of_forall {N : Submodule K (Diagram Unit →₀ K)} :
    ∀ (xs : List (Diagram Unit →₀ K)) (f g : List (Diagram Unit) → (Diagram Unit →₀ K)),
      (∀ l, f l - g l ∈ N) → extend K f xs - extend K g xs ∈ N
  | [], _, _, h => h []
  | x :: xs, f, g, h => by
    show (x.sum fun d c => c • extend K (fun l => f (d :: l)) xs) -
      (x.sum fun d c => c • extend K (fun l => g (d :: l)) xs) ∈ N
    rw [← Finsupp.sum_sub]
    refine Submodule.sum_mem _ fun d _ => ?_
    show x d • extend K (fun l => f (d :: l)) xs - x d • extend K (fun l => g (d :: l)) xs ∈ N
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (extend_sub_mem_of_forall xs _ _ fun l => h (d :: l))

/-- The extension of a rule is linear in its first entry. -/
theorem extend_cons (f : List (Diagram Unit) → (Diagram Unit →₀ K)) (x : Diagram Unit →₀ K)
    (xs : List (Diagram Unit →₀ K)) :
    extend K f (x :: xs) =
      Finsupp.linearCombination K (fun d => extend K (fun l => f (d :: l)) xs) x := by
  rw [Finsupp.linearCombination_apply]
  rfl

/-- A rule whose values on two lists of arrow diagrams that are equal or encodings of the same
arrow diagrams, entry by entry, differ by a combination that vanishes when the encodings are
identified has an extension with the same property, for lists of formal combinations. -/
theorem extend_sub_mem_recodeSpan {xs xs' : List (Diagram Unit →₀ K)}
    (h : List.Forall₂ (fun x x' => x - x' ∈ recodeSpan K) xs xs') :
    ∀ f : List (Diagram Unit) → (Diagram Unit →₀ K),
      (∀ l l', List.Forall₂ (fun d d' => d = d' ∨ ∃ τ, Recoded τ d d') l l' →
        f l - f l' ∈ recodeSpan K) →
      extend K f xs - extend K f xs' ∈ recodeSpan K := by
  induction h with
  | nil =>
    intro f _
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons x x' xs xs' hx _ ih =>
    intro f hf
    have hrefl : ∀ l : List (Diagram Unit),
        List.Forall₂ (fun d d' => d = d' ∨ ∃ τ, Recoded τ d d') l l := fun l =>
      List.forall₂_same.2 fun _ _ => Or.inl rfl
    have h1 : extend K f (x :: xs) - extend K f (x :: xs') ∈ recodeSpan K := by
      show (x.sum fun d c => c • extend K (fun l => f (d :: l)) xs) -
        (x.sum fun d c => c • extend K (fun l => f (d :: l)) xs') ∈ recodeSpan K
      rw [← Finsupp.sum_sub]
      refine Submodule.sum_mem _ fun d _ => ?_
      show x d • extend K (fun l => f (d :: l)) xs - x d • extend K (fun l => f (d :: l)) xs' ∈
        recodeSpan K
      rw [← smul_sub]
      exact Submodule.smul_mem _ _ (ih (fun l => f (d :: l))
        fun l l' hl => hf _ _ (List.Forall₂.cons (Or.inl rfl) hl))
    have h2 : extend K f (x :: xs') - extend K f (x' :: xs') ∈ recodeSpan K := by
      rw [extend_cons, extend_cons, ← map_sub]
      have hle : recodeSpan K ≤ (recodeSpan K).comap
          (Finsupp.linearCombination K fun d => extend K (fun l => f (d :: l)) xs') := by
        refine Submodule.span_le.2 ?_
        rintro r ⟨d, d', hd, hd', hdd, rfl⟩
        show Finsupp.linearCombination K (fun d => extend K (fun l => f (d :: l)) xs')
          (Finsupp.single d 1 - Finsupp.single d' 1) ∈ recodeSpan K
        rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul]
        refine extend_sub_mem_of_forall K xs' _ _ fun l =>
          hf _ _ (List.Forall₂.cons (Or.inr ?_) (hrefl l))
        rcases hdd with hS | ⟨τ, rfl⟩
        · exact ⟨id, Recoded.of_same hd hS⟩
        · exact ⟨τ, Recoded.of_mapMarks hd τ hd'⟩
      exact hle hx
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- The differences of two signed sums that are defined together and agree up to the encoding
vanish when the encodings are identified. -/
theorem getD_sub_mem_recodeSpan {a b : Option (List (ℤ × Diagram Unit))}
    (h : Option.Rel SameTerms a b) :
    (a.map (ArrowRel.formalSum K)).getD 0 - (b.map (ArrowRel.formalSum K)).getD 0 ∈
      recodeSpan K := by
  cases h with
  | none =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | some hts => exact formalSum_sub_mem_recodeSpan K hts

/-- The extension of a rule takes, on one arrow diagram, the value of the rule. -/
theorem extend_single_one (f : List (Diagram Unit) → (Diagram Unit →₀ K)) (d : Diagram Unit) :
    extend K f [Finsupp.single d 1] = f [d] := by
  show (Finsupp.single d (1 : K)).sum (fun a c => c • extend K (fun l => f (a :: l)) []) = f [d]
  rw [Finsupp.sum_single_index (by simp), one_smul]
  rfl

/-- The combinations that vanish when the encodings of one arrow diagram are identified are
combinations of relations of arrow diagrams. -/
theorem recodeSpan_le_span_arrowRel (o ri : Bool) :
    recodeSpan K ≤ Submodule.span K (ArrowRel K o ri) :=
  Submodule.span_mono fun _ hr => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr)))))

end ArrowOp

/-- **The operations on formal combinations of arrow diagrams do not depend on the encoding**:
when the entries of two lists of formal combinations differ by combinations that vanish once the
encodings of one arrow diagram are identified, so do the values of a wiring diagram, of an
operation on an edge with ends or of wenjugation. -/
theorem arrowOperation_sub_mem_recodeSpan (K : Type*) [Field K] (o : DiagramOp)
    {l l' : List (Diagram Unit →₀ K)}
    (h : List.Forall₂ (fun x x' => x - x' ∈ ArrowOp.recodeSpan K) l l') :
    arrowOperation K (Sum.inl o) l - arrowOperation K (Sum.inl o) l' ∈ ArrowOp.recodeSpan K :=
  ArrowOp.extend_sub_mem_recodeSpan K h _ fun _ _ hl =>
    ArrowOp.getD_arrowTerms_sub_mem_recodeSpan K o hl

/-- **The operations on a closed component do not depend on the encoding**, on formal
combinations: the closed component number `i` of an arrow diagram is the closed component of
some number `j` of another encoding of it, and the values of the orientation switch and of the
deletion of the one and of the other differ by combinations that vanish once the encodings are
identified. -/
theorem arrowOperation_loop_sub_mem_recodeSpan (K : Type*) [Field K] {τ : ℕ → ℕ}
    {d d' : Diagram Unit} (h : Recoded τ d d') {i : ℕ} (hi : i < d.loops.length) :
    ∃ j, j < d'.loops.length ∧
      arrowOperation K (Sum.inr (ArrowOp.LoopOp.switch i)) [Finsupp.single d 1] -
        arrowOperation K (Sum.inr (ArrowOp.LoopOp.switch j)) [Finsupp.single d' 1] ∈
          ArrowOp.recodeSpan K ∧
      arrowOperation K (Sum.inr (ArrowOp.LoopOp.delete i)) [Finsupp.single d 1] -
        arrowOperation K (Sum.inr (ArrowOp.LoopOp.delete j)) [Finsupp.single d' 1] ∈
          ArrowOp.recodeSpan K := by
  obtain ⟨j, hj, h1, h2⟩ := ArrowOp.loopTerms_recoded h hi
  have e : ∀ (o : ArrowOp.LoopOp) (D : Diagram Unit),
      arrowOperation K (Sum.inr o) [Finsupp.single D 1] =
        ((ArrowOp.loopTerms o [D]).map (ArrowRel.formalSum K)).getD 0 := fun o D =>
    ArrowOp.extend_single_one K _ D
  refine ⟨j, hj, ?_, ?_⟩
  · rw [e, e]
    exact ArrowOp.getD_sub_mem_recodeSpan K h1
  · rw [e, e]
    exact ArrowOp.getD_sub_mem_recodeSpan K h2

end WFoamB
