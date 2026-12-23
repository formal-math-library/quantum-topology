/-
The cut complex opened at the frontier of an end ball, and its vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Node
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutPrism
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Folds

/-!
# The cut complex opened at an end ball

With the quads at the frontier of an end ball unglued, the darts of the node of the ball are told
by the sides of its points, and the vertices of its lakes are the feet of the segments and the
vertices of the open ball at the points.

## Main definitions

* `IsEndBall.opened`: the cut complex with these quads unglued.
* `IsEndBall.ballArc`, `IsEndBall.ballFlip`, `IsEndBall.ballGlue`: the sides of the ball about its
  points.

## Main results

* `IsEndBall.mem_along_iff`, `IsEndBall.mem_seg_place_iff`: which darts are in the node.
* `IsEndBall.kind_unglue_along_iff`: where the lower copy is glued.
* `IsEndBall.card_vertices`: the vertices of the lakes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A property of darts kept round the corners and across the gluings is one of vertices. -/
theorem iff_of_vertexSetoid {p : Fin C.size → Prop} (hrot : ∀ x, p x → p (C.rot x))
    (hglue : ∀ x, C.kind x = .glued → p x → p (C.next (C.glue x))) {x y : Fin C.size}
    (hxy : C.vertexSetoid x y) : p x ↔ p y := by
  induction hxy with
  | rel x y e =>
    rcases e with rfl | ⟨hk, rfl⟩
    · exact ⟨hrot x, fun hy => by simpa only [C.rot_rot_rot] using hrot _ (hrot _ hy)⟩
    · refine ⟨hglue x hk, fun hy => ?_⟩
      have := hglue _ ((C.kind_next _).trans ((C.kind_glue x).trans hk)) hy
      have e' := C.next_glue_next (C.glue x) ((C.kind_glue x).trans hk)
      rw [C.glue_glue] at e'
      exact e' ▸ this
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace Pattern.IsEndBall

variable {P : C.Pattern}

/-- The segment after a point is followed round its tail by the side of the flipped point. -/
private theorem seg_place_turn (q : Point P.count) :
    P.cutNext (P.cutFlip (.seg q.place)) = .along (P.flipPoint q) := by
  rw [cutFlip_seg_place, cutNext_seg_beforePlace]

/-- A segment starts at the tail of its dart or at a point. -/
private theorem eq_zero_or_place (x : Place P.count) :
    (∃ d, x = ⟨d, 0⟩) ∨ ∃ q : Point P.count, x = q.place := by
  have := x.2.2
  rcases Nat.eq_zero_or_pos x.2.1 with h | h
  · exact Or.inl ⟨x.1, Place.ext_val rfl h⟩
  · exact Or.inr ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl
      (by simp only [Point.place, Fin.val_succ]; omega)⟩

/-- The point at the tail of a dart of the cut complex, if it starts at one. -/
private def pointTail : P.CutDart → Option (Point P.count)
  | .seg x => if hx : x.2.1 = 0 then none
      else some ⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩
  | .along q => some q
  | .beside q => some (P.arc q)

/-- No point is at the tail of a lowest segment. -/
private theorem pointTail_seg_zero (d : Fin C.size) :
    pointTail (P := P) (.seg ⟨d, 0⟩) = none := by
  simp [pointTail]

/-- The segment after a point has that point at its tail. -/
private theorem pointTail_seg_place (q : Point P.count) :
    pointTail (P := P) (.seg q.place) = some q := by
  show (if hx : (q.place).2.1 = 0 then none else _) = _
  rw [dif_neg (by simp [Point.place])]
  exact congrArg some (Point.ext_val rfl (by simp [Point.place]))

variable {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop} (h : P.IsEndBall s K b U)

/-- The cut complex with the quads at the frontier of the end ball unglued. -/
noncomputable abbrev opened : PatternedComplex :=
  (C.cut P).unglue h.isUngluable_frontierRegions

/-- The new lake beside a point is a lake. -/
theorem kind_opened_beside (p : Point P.count) :
    h.opened.kind (cutEquiv P (.beside p)) = .lake := by
  refine (kind_unglue_of_not_mem h.isUngluable_frontierRegions fun hm => ?_).trans (cut_kind P _)
  have := h.isUngluable_frontierRegions.kind _ hm
  rw [cut_kind] at this
  cases this

/-- The arcs of the ball. -/
def ballArc : Perm {p // U p} :=
  Function.Involutive.toPerm (fun p => ⟨P.arc p.1, (h.arc _).2 p.2⟩)
    fun _ => Subtype.ext (P.arc_arc _)

/-- The flips of the ball. -/
def ballFlip : Perm {p // U p} :=
  Function.Involutive.toPerm (fun p => ⟨P.flipPoint p.1, (h.flip _).2 p.2⟩)
    fun _ => Subtype.ext (P.flipPoint_flipPoint _)

variable (U) in
open Classical in
/-- The gluings between sides of the ball. -/
noncomputable def ballGlue : Perm {p // U p} :=
  Function.Involutive.toPerm
    (fun p => if hp : U (P.gluePoint p.1) then ⟨_, hp⟩ else p) fun p => by
      by_cases hp : U (P.gluePoint p.1)
      · simp [hp, P.gluePoint_gluePoint, p.2]
      · simp [hp]

open Classical in
/-- The gluings between sides of the ball, by points. -/
theorem ballGlue_apply (p : {p // U p}) :
    (ballGlue U p).1 = if U (P.gluePoint p.1) then P.gluePoint p.1 else p.1 := by
  show (if hp : U (P.gluePoint p.1) then (⟨_, hp⟩ : {p // U p}) else p).1 = _
  by_cases hp : U (P.gluePoint p.1) <;> simp [hp]

/-- A side without a partner in the ball. -/
theorem ballGlue_eq_self_iff (p : {p // U p}) :
    ballGlue U p = p ↔ ¬ (C.kind p.1.1 = .glued ∧ U (P.gluePoint p.1)) := by
  classical
  rw [Subtype.ext_iff, ballGlue_apply p]
  by_cases hp : U (P.gluePoint p.1)
  · simp only [hp, and_true, if_true]
    refine ⟨fun e hk => (C.glue_ne_iff _).2 hk ?_, P.gluePoint_eq_self⟩
    exact (P.fst_gluePoint _).symm.trans (congrArg Sigma.fst e)
  · simp [hp]

include h in
/-- The flipped point is on the other copy. -/
theorem isLowerPoint_flipPoint_iff (hs : P.IsCoorientation s) {p : Point P.count}
    (hp : U p) : P.IsLowerPoint s b U (P.flipPoint p) ↔ ¬ P.IsLowerPoint s b U p := by
  simp only [IsLowerPoint, h.flip, hs.flip, hp, true_and]
  cases s p <;> cases b <;> decide

include h in
/-- The other end of an arc is on the other copy. -/
theorem isLowerPoint_arc_iff (hs : P.IsCoorientation s) {p : Point P.count}
    (hp : U p) : P.IsLowerPoint s b U (P.arc p) ↔ ¬ P.IsLowerPoint s b U p := by
  simp only [IsLowerPoint, h.arc, hs.arc, hp, true_and]
  cases s p <;> cases b <;> decide

omit h in
/-- The glued point is on the other copy. -/
theorem isLowerPoint_gluePoint_iff (hs : P.IsCoorientation s) {p : Point P.count}
    (hp : U p) (hk : C.kind p.1 = .glued) (hg : U (P.gluePoint p)) :
    P.IsLowerPoint s b U (P.gluePoint p) ↔ ¬ P.IsLowerPoint s b U p := by
  simp only [IsLowerPoint, hs.glue _ hk, hp, hg, true_and]
  cases s p <;> cases b <;> decide

variable {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)

/-- The unglued complex rotates as the cut complex. -/
theorem unglue_rot (u : P.CutDart) :
    h.opened.rot (cutEquiv P u) =
      cutEquiv P (P.cutNext (P.cutFlip u)) :=
  cut_rot P u

/-- The unglued complex has the rims of the cut complex. -/
theorem unglue_next (u : P.CutDart) :
    h.opened.next (cutEquiv P u) =
      cutEquiv P (P.cutNext u) :=
  cut_next P u

include hN

/-- The side along a curve is in the node exactly at lower points. -/
theorem mem_along_iff (q : Point P.count) :
    cutEquiv P (.along q) ∈ N ↔ P.IsLowerPoint s b U q := by
  refine Iff.trans ?_ (hN.beside_mem q)
  have e : h.opened.flip (cutEquiv P (.beside q)) ∈ N ↔ _ :=
    hN.flip_mem (cutEquiv P (.beside q))
  rwa [show h.opened.flip (cutEquiv P (.beside q)) =
    cutEquiv P (.along q) from cut_flip P _] at e

/-- The segment after a point is in the node exactly when the flipped point is lower. -/
theorem mem_seg_place_iff (q : Point P.count) :
    cutEquiv P (.seg q.place) ∈ N ↔ P.IsLowerPoint s b U (P.flipPoint q) := by
  refine Iff.trans ?_ (h.mem_along_iff hN _)
  have e : h.opened.rot (cutEquiv P (.seg q.place)) ∈ N ↔ _ :=
    hN.rot_mem (cutEquiv P (.seg q.place))
  rw [h.unglue_rot, seg_place_turn] at e
  exact e.symm

omit hN in
/-- **The lower copy is glued exactly at the sides between two of its curves.** -/
theorem kind_unglue_along_iff (hs : P.IsCoorientation s) {q : Point P.count}
    (hq : P.IsLowerPoint s b U q) :
    h.opened.kind (cutEquiv P (.along q)) = .lake ↔
      ¬ (C.kind q.1 = .glued ∧ U (P.gluePoint q)) := by
  by_cases hW : cutEquiv P (.along q) ∈ P.frontierRegions K U
  · exact iff_of_true (kind_unglue_of_mem _ hW) fun ⟨_, hU⟩ => h.along_not_mem hq.1 hU hW
  rw [kind_unglue_of_not_mem _ hW, cut_kind]
  show C.kind q.1 = .lake ↔ _
  cases hk : C.kind q.1 with
  | lake => simp
  | cap =>
    have := P.count_eq_zero_of_cap _ hk
    have := q.2.2
    omega
  | glued =>
    refine iff_of_false nofun fun hn => hW ?_
    obtain ⟨e, he, a, rfl⟩ := h.isExit_of_isFrontier hs ⟨hq.1, fun hU => hn ⟨rfl, hU⟩⟩ hq.2
    exact mem_frontierRegions.2 (Or.inl ⟨e, he, a, Or.inr (Or.inr (Or.inl rfl))⟩)

omit hN in
open Classical in
/-- The vertex of the open ball at the tail of a dart, if that is a point of the ball. -/
private noncomputable def ballVertex (u : Fin h.opened.size) :
    Option (Quotient (circleSetoid h.ballFlip (ballGlue U))) :=
  (pointTail ((cutEquiv P).symm u)).bind fun p => if hp : U p then some ⟦⟨p, hp⟩⟧ else none

omit hN in
open Classical in
/-- The vertex of the open ball at the tail of a dart, by its name in the cut complex. -/
private theorem ballVertex_cutEquiv (u : P.CutDart) :
    h.ballVertex (cutEquiv P u) =
      (pointTail u).bind fun p => if hp : U p then some ⟦⟨p, hp⟩⟧ else none := by
  simp only [ballVertex, symm_apply_apply]

open Classical in
/-- A point at the tail of a dart of the node is one of the ball. -/
private theorem mem_of_pointTail :
    ∀ u : P.CutDart, cutEquiv P u ∈ N → ∀ p, pointTail u = some p → U p := by
  rintro (x | q | q) hu p hp
  · rcases eq_zero_or_place x with ⟨d, rfl⟩ | ⟨q, rfl⟩
    · rw [pointTail_seg_zero] at hp
      cases hp
    · obtain rfl : q = p := Option.some.inj ((pointTail_seg_place q).symm.trans hp)
      exact (h.flip q).1 ((h.mem_seg_place_iff hN q).1 hu).1
  · obtain rfl : q = p := Option.some.inj hp
    exact ((h.mem_along_iff hN q).1 hu).1
  · obtain rfl : P.arc q = p := Option.some.inj hp
    exact (h.arc q).2 ((hN.beside_mem q).1 hu).1

/-- The vertices of the node off the points of the ball are the feet. -/
private theorem ballVertex_eq_none_iff :
    ∀ u : P.CutDart, cutEquiv P u ∈ N →
      (h.ballVertex (cutEquiv P u) = none ↔ ∃ d, u = .seg ⟨d, 0⟩) := by
  classical
  intro u hu
  rw [h.ballVertex_cutEquiv]
  refine ⟨fun he => ?_, by rintro ⟨d, rfl⟩; rw [pointTail_seg_zero]; rfl⟩
  cases hp : pointTail u with
  | some p => simp [hp, h.mem_of_pointTail hN u hu p hp] at he
  | none =>
    rcases u with x | q | q
    · rcases eq_zero_or_place x with ⟨d, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨d, rfl⟩
      · rw [pointTail_seg_place] at hp
        cases hp
    · cases hp
    · cases hp

/-- A vertex is in the node or outside, and its darts have one vertex of the ball. -/
private theorem ballVertex_eq_of_vertexSetoid : ∀ x y, h.opened.vertexSetoid x y →
    (x ∈ N ↔ y ∈ N) ∧ (x ∈ N → h.ballVertex x = h.ballVertex y) := by
  classical
  have hW := h.isUngluable_frontierRegions
  have hnextmem : ∀ d, h.opened.next d ∈ N ↔ d ∈ N := fun d =>
    (hN.rot_mem _).trans (hN.flip_mem d)
  let f := h.ballFlip
  let g := (ballGlue U)
  have hg : ∀ p, (g p).1 = if U (P.gluePoint p.1) then P.gluePoint p.1 else p.1 :=
    fun p => ballGlue_apply p
  have hfc : ∀ {p : Point P.count} (hp : U p), (⟦(⟨p, hp⟩ : {p // U p})⟧ :
      Quotient (circleSetoid f g)) = ⟦⟨P.flipPoint p, (h.flip p).2 hp⟩⟧ :=
    fun {p} hp => Quotient.sound (circleSetoid_left f g ⟨p, hp⟩)
  have hgc : ∀ {p : Point P.count} (hp : U p) (hp' : U (P.gluePoint p)),
      (⟦(⟨p, hp⟩ : {p // U p})⟧ : Quotient (circleSetoid f g)) = ⟦⟨P.gluePoint p, hp'⟩⟧ :=
    fun {p} hp hp' => Quotient.sound (by
      have e : g ⟨p, hp⟩ = ⟨P.gluePoint p, hp'⟩ := Subtype.ext ((hg _).trans (if_pos hp'))
      exact e ▸ circleSetoid_right f g _)
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective x
    rcases hxy with rfl | ⟨hk, rfl⟩
    · refine ⟨(hN.rot_mem _).symm, fun hx => ?_⟩
      rw [h.unglue_rot, h.ballVertex_cutEquiv, h.ballVertex_cutEquiv]
      rcases u with x | q | q
      · rcases eq_zero_or_place x with ⟨d, rfl⟩ | ⟨q, rfl⟩
        · rw [(cutEquiv P).injective ((cut_rot P _).symm.trans (rot_seg_zero d)),
            pointTail_seg_zero, pointTail_seg_zero]
        · have hq : U q := (h.flip q).1 ((h.mem_seg_place_iff hN q).1 hx).1
          rw [pointTail_seg_place, seg_place_turn]
          simp only [pointTail, Option.bind_some, dif_pos hq, dif_pos ((h.flip q).2 hq)]
          exact congrArg some (hfc hq)
      · have hq : U q := ((h.mem_along_iff hN q).1 hx).1
        show (some q).bind _ = (some (P.arc (P.arc (P.flipPoint q)))).bind _
        simp only [P.arc_arc, Option.bind_some, dif_pos hq, dif_pos ((h.flip q).2 hq)]
        exact congrArg some (hfc hq)
      · show (some (P.arc q)).bind _ = (pointTail (.seg (P.arc q).place)).bind _
        rw [pointTail_seg_place]
    · have hW' : cutEquiv P u ∉ P.frontierRegions K U := fun hm => by
        rw [kind_unglue_of_mem hW hm] at hk
        cases hk
      have hk' : P.cutKind u = .glued := by
        rwa [kind_unglue_of_not_mem hW hW', cut_kind] at hk
      have hmem : cutEquiv P u ∈ N ↔ h.opened.next (h.opened.glue (cutEquiv P u)) ∈ N :=
        ((hnextmem _).trans (hN.glue_mem _)).symm
      refine ⟨hmem, fun hx => ?_⟩
      have hy := hmem.1 hx
      have e : h.opened.next (h.opened.glue (cutEquiv P u)) =
          cutEquiv P (P.cutNext (P.cutGlue u)) := by
        rw [glue_unglue, if_neg hW', cut_glue, h.unglue_next]
      rw [e] at hy ⊢
      rw [h.ballVertex_cutEquiv, h.ballVertex_cutEquiv]
      rcases u with x | q | q
      · replace hk' : C.kind x.1 = .glued := hk'
        rcases eq_zero_or_place x with ⟨d, rfl⟩ | ⟨q, rfl⟩
        · rw [cutGlue, if_pos hk', P.cutNext_seg_eq_seg (y := ⟨C.next (C.glue d), 0⟩)
            (by simp [P.count_glue]) rfl rfl, pointTail_seg_zero, pointTail_seg_zero]
        · have hq : U q := (h.flip q).1 ((h.mem_seg_place_iff hN q).1 hx).1
          have e' : P.cutNext (P.cutGlue (.seg q.place)) = .along (P.gluePoint q) := by
            rw [cutGlue, if_pos hk']
            refine P.cutNext_seg_eq_along (P.fst_gluePoint q) ?_
            rw [P.val_gluePoint hk']
            simp only [Point.place, Fin.val_succ]
            omega
          rw [e'] at hy ⊢
          have hq' := ((h.mem_along_iff hN _).1 hy).1
          rw [pointTail_seg_place]
          simp only [pointTail, Option.bind_some, dif_pos hq, dif_pos hq']
          exact congrArg some (hgc hq hq')
      · replace hk' : C.kind q.1 = .glued := hk'
        have hq : U q := ((h.mem_along_iff hN q).1 hx).1
        have e' : P.cutNext (P.cutGlue (.along q)) = .seg (P.gluePoint q).place := by
          rw [cutGlue, if_pos hk', cutNext, ← P.arc_gluePoint, P.arc_arc]
        rw [e'] at hy ⊢
        have hq' := (h.flip _).1 ((h.mem_seg_place_iff hN _).1 hy).1
        rw [pointTail_seg_place]
        simp only [pointTail, Option.bind_some, dif_pos hq, dif_pos hq']
        exact congrArg some (hgc hq hq')
      · cases hk'
  | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).symm⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx => (ih.2 hx).trans (ih'.2 (ih.1.1 hx))⟩

/-- The vertices at feet. -/
private theorem card_foot_vertices :
    Nat.card (Quotient ((h.opened.vertexSetoid.comap
      (Subtype.val : {d // d ∈ N ∧ h.opened.kind d = .lake} → Fin h.opened.size)).comap
      (Subtype.val : {u : {d // d ∈ N ∧ h.opened.kind d = .lake} |
        h.ballVertex u.1 = none} → _))) =
      Nat.card (Quotient (h.opened.vertexSetoid.comap
        (fun x : {d : Fin C.size // cutEquiv P (.seg ⟨d, 0⟩) ∈ N ∧
          h.opened.kind (cutEquiv P (.seg ⟨d, 0⟩)) = .lake} => cutEquiv P (.seg ⟨x.1, 0⟩)))) := by
  classical
  let D := {d : Fin h.opened.size // d ∈ N ∧ h.opened.kind d = .lake}
  let Kf : Set D := {u | h.ballVertex u.1 = none}
  have hex : ∀ u : Kf, ∃ d, u.1.1 = cutEquiv P (.seg ⟨d, 0⟩) := fun u => by
    obtain ⟨w, hw⟩ := (cutEquiv P).surjective u.1.1
    obtain ⟨d, rfl⟩ := (h.ballVertex_eq_none_iff hN w (hw ▸ u.1.2.1)).1 (hw ▸ u.2)
    exact ⟨d, hw.symm⟩
  choose φ hφ using hex
  have hrefl : ∀ {a c : Fin h.opened.size}, a = c → h.opened.vertexSetoid a c := fun e =>
    e ▸ Setoid.refl' _ _
  refine card_quotient_eq_of_maps (fun u => ⟨φ u, hφ u ▸ u.1.2⟩)
    (fun x => ⟨⟨_, x.2⟩, (h.ballVertex_eq_none_iff hN _ x.2.1).2 ⟨x.1, rfl⟩⟩)
    (fun x y e => ?_) (fun x y e => e) (fun x => hrefl (hφ _).symm) fun u => hrefl (hφ u).symm
  show h.opened.vertexSetoid (cutEquiv P (.seg ⟨φ x, 0⟩)) (cutEquiv P (.seg ⟨φ y, 0⟩))
  exact Setoid.trans' _ (hrefl (hφ x).symm) (Setoid.trans' _ e (hrefl (hφ y)))

omit hN in
/-- At a glued dart of the lower copy the turn goes over to the glued point. -/
private theorem vertexSetoid_beside_gluePoint (hs : P.IsCoorientation s) {q : Point P.count}
    (hq : U q) (hq' : U (P.gluePoint q)) (hk : C.kind q.1 = .glued)
    (hp : P.IsLowerPoint s b U q) :
    h.opened.vertexSetoid (cutEquiv P (.beside (P.arc (P.flipPoint q))))
      (cutEquiv P (.beside (P.arc (P.gluePoint q)))) := by
  have hW := h.isUngluable_frontierRegions
  have hrot : ∀ x, h.opened.vertexSetoid x (h.opened.rot x) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hcornerAlong : ∀ q : Point P.count, h.opened.vertexSetoid (cutEquiv P (.along q))
      (cutEquiv P (.beside (P.arc (P.flipPoint q)))) := fun q => by
    have := hrot (cutEquiv P (.along q))
    rwa [show h.opened.rot (cutEquiv P (.along q)) = _ from cut_rot P _] at this
  have hcornerBeside : ∀ q : Point P.count, h.opened.vertexSetoid (cutEquiv P (.beside q))
      (cutEquiv P (.seg (P.arc q).place)) := fun q => by
    have := hrot (cutEquiv P (.beside q))
    rwa [show h.opened.rot (cutEquiv P (.beside q)) = _ from cut_rot P _] at this
  have hn : ¬ P.IsLowerPoint s b U (P.gluePoint q) := fun hl => (isLowerPoint_gluePoint_iff (b := b) hs hq hk hq').1 hl hp
  have hnl : h.opened.kind (cutEquiv P (.along q)) ≠ .lake :=
    fun e => (h.kind_unglue_along_iff hs hp).1 e ⟨hk, hq'⟩
  have hW' : cutEquiv P (.along q) ∉ P.frontierRegions K U := fun hm =>
    hnl (kind_unglue_of_mem hW hm)
  have hk' : h.opened.kind (cutEquiv P (.along q)) = .glued := by
    rw [kind_unglue_of_not_mem hW hW', cut_kind]
    exact hk
  refine Setoid.trans' _ (Setoid.symm' _ (hcornerAlong q)) (Setoid.trans' _
    (Relation.EqvGen.rel _ (cutEquiv P (.seg (P.gluePoint q).place)) (Or.inr ⟨hk', ?_⟩))
    (Setoid.symm' _ (by
      have := hcornerBeside (P.arc (P.gluePoint q))
      rwa [P.arc_arc] at this)))
  rw [glue_unglue, if_neg hW', cut_glue, h.unglue_next, cutGlue, if_pos hk, cutNext,
    ← P.arc_gluePoint, P.arc_arc]

omit hN in
/-- The turns at the two points of a gluing are one vertex. -/
private theorem vertexSetoid_ballGlue (hs : P.IsCoorientation s)
    (σ : {p // U p} → Fin h.opened.size)
    (hσ₁ : ∀ p : {p // U p}, P.IsLowerPoint s b U p.1 →
      σ p = cutEquiv P (.beside (P.arc (P.flipPoint p.1))))
    (hσ₂ : ∀ p : {p // U p}, ¬ P.IsLowerPoint s b U p.1 →
      σ p = cutEquiv P (.beside (P.arc p.1))) (p : {p // U p}) :
    h.opened.vertexSetoid (σ p) (σ (ballGlue U p)) := by
  classical
  let g := (ballGlue U)
  have hg : ∀ p, (g p).1 = if U (P.gluePoint p.1) then P.gluePoint p.1 else p.1 :=
    fun p => ballGlue_apply p
  have hglueb := fun {p : Point P.count} (hp : U p) (hk : C.kind p.1 = .glued)
      (hg : U (P.gluePoint p)) => isLowerPoint_gluePoint_iff (b := b) hs hp hk hg
  have hσglue : ∀ (p : {p // U p}) (hp' : U (P.gluePoint p.1)), C.kind p.1.1 = .glued →
      P.IsLowerPoint s b U p.1 → h.opened.vertexSetoid (σ p) (σ ⟨_, hp'⟩) := by
    intro p hp' hk hp
    rw [hσ₁ p hp, hσ₂ _ fun hl => (hglueb p.2 hk hp').1 hl hp]
    exact h.vertexSetoid_beside_gluePoint hs p.2 hp' hk hp
  by_cases hp' : U (P.gluePoint p.1)
  · rw [show g p = ⟨_, hp'⟩ from Subtype.ext ((hg p).trans (if_pos hp'))]
    by_cases hk : C.kind p.1.1 = .glued
    · by_cases hp : P.IsLowerPoint s b U p.1
      · exact hσglue p hp' hk hp
      · have := hσglue ⟨_, hp'⟩ (by rw [P.gluePoint_gluePoint]; exact p.2)
          (by rw [fst_gluePoint, C.kind_glue]; exact hk) ((hglueb p.2 hk hp').2 hp)
        simp only [P.gluePoint_gluePoint] at this
        exact Setoid.symm' _ this
    · simp only [P.gluePoint_eq_self hk]
      exact Setoid.refl' _ _
  · rw [show g p = p from Subtype.ext ((hg p).trans (if_neg hp'))]

/-- The vertex of a dart that is not at a foot is that of a point of the ball. -/
private theorem exists_ball_point (u : ({u : {d // d ∈ N ∧ h.opened.kind d = .lake} |
      h.ballVertex u.1 = none}ᶜ : Set _)) :
    ∃ p : {p // U p}, pointTail ((cutEquiv P).symm u.1.1) = some p.1 ∧
      h.ballVertex u.1.1 = some ⟦p⟧ := by
  obtain ⟨w, hw⟩ := (cutEquiv P).surjective u.1.1
  have hu : h.ballVertex (cutEquiv P w) ≠ none := hw ▸ u.2
  rw [← hw, symm_apply_apply, h.ballVertex_cutEquiv]
  cases hp : pointTail w with
  | none => exact absurd (by rw [h.ballVertex_cutEquiv, hp]; rfl) hu
  | some p =>
    have hU := h.mem_of_pointTail hN w (hw ▸ u.1.2.1) p hp
    exact ⟨⟨p, hU⟩, rfl, by simp [hU]⟩

/-- The vertices at points are those of the ball. -/
private theorem card_point_vertices (hs : P.IsCoorientation s) :
    Nat.card (Quotient ((h.opened.vertexSetoid.comap
      (Subtype.val : {d // d ∈ N ∧ h.opened.kind d = .lake} → Fin h.opened.size)).comap
      (Subtype.val : ({u : {d // d ∈ N ∧ h.opened.kind d = .lake} |
        h.ballVertex u.1 = none}ᶜ : Set _) → _))) =
      numCircles h.ballFlip (ballGlue U) := by
  classical
  let f := h.ballFlip
  let g := (ballGlue U)
  have hflipb := fun {p : Point P.count} (hp : U p) => h.isLowerPoint_flipPoint_iff hs hp
  have harcb := fun {p : Point P.count} (hp : U p) => h.isLowerPoint_arc_iff hs hp
  have hkbeside := h.kind_opened_beside
  let D := {d : Fin h.opened.size // d ∈ N ∧ h.opened.kind d = .lake}
  let Kf : Set D := {u | h.ballVertex u.1 = none}
  have hfc : ∀ {p : Point P.count} (hp : U p), (⟦(⟨p, hp⟩ : {p // U p})⟧ :
      Quotient (circleSetoid f g)) = ⟦⟨P.flipPoint p, (h.flip p).2 hp⟩⟧ :=
    fun {p} hp => Quotient.sound (circleSetoid_left f g ⟨p, hp⟩)
  let σ : {p // U p} → D := fun p => if hp : P.IsLowerPoint s b U p.1 then
      ⟨cutEquiv P (.beside (P.arc (P.flipPoint p.1))),
        (hN.beside_mem _).2 ((isLowerPoint_arc_flipPoint hs h.arc h.flip p.1).2 hp), hkbeside _⟩
    else ⟨cutEquiv P (.beside (P.arc p.1)), (hN.beside_mem _).2 ((harcb p.2).2 hp), hkbeside _⟩
  have hσ₁ : ∀ p : {p // U p}, P.IsLowerPoint s b U p.1 →
      (σ p).1 = cutEquiv P (.beside (P.arc (P.flipPoint p.1))) := fun p hp =>
    congrArg Subtype.val (dif_pos hp)
  have hσ₂ : ∀ p : {p // U p}, ¬ P.IsLowerPoint s b U p.1 →
      (σ p).1 = cutEquiv P (.beside (P.arc p.1)) := fun p hp =>
    congrArg Subtype.val (dif_neg hp)
  have hrot : ∀ x, h.opened.vertexSetoid x (h.opened.rot x) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hcornerAlong : ∀ q : Point P.count, h.opened.vertexSetoid (cutEquiv P (.along q))
      (cutEquiv P (.beside (P.arc (P.flipPoint q)))) := fun q => by
    have := hrot (cutEquiv P (.along q))
    rwa [show h.opened.rot (cutEquiv P (.along q)) = _ from cut_rot P _] at this
  have hcornerBeside : ∀ q : Point P.count, h.opened.vertexSetoid (cutEquiv P (.beside q))
      (cutEquiv P (.seg (P.arc q).place)) := fun q => by
    have := hrot (cutEquiv P (.beside q))
    rwa [show h.opened.rot (cutEquiv P (.beside q)) = _ from cut_rot P _] at this
  have hex : ∀ u : (Kfᶜ : Set D), ∃ p : {p // U p},
      pointTail ((cutEquiv P).symm u.1.1) = some p.1 ∧ h.ballVertex u.1.1 = some ⟦p⟧ :=
    h.exists_ball_point hN
  choose ψ hψ hψv using hex
  have hgood : ∀ p, h.ballVertex (σ p).1 ≠ none := fun p => by
    obtain ⟨q, hq⟩ : ∃ q, (σ p).1 = cutEquiv P (.beside q) :=
      if hp : P.IsLowerPoint s b U p.1 then ⟨_, hσ₁ p hp⟩ else ⟨_, hσ₂ p hp⟩
    rw [hq]
    intro hn
    obtain ⟨d, hd⟩ := (h.ballVertex_eq_none_iff hN _ (hq ▸ (σ p).2.1)).1 hn
    cases hd
  refine card_quotient_eq_of_maps ψ (fun p => ⟨σ p, hgood p⟩) (fun x y e => ?_)
    (fun p q e => ?_) (fun p => ?_) fun u => ?_
  · exact Quotient.exact
      (Option.some.inj ((hψv x).symm.trans
        (((h.ballVertex_eq_of_vertexSetoid hN _ _ e).2 x.1.2.1).trans (hψv y))))
  · refine (circleSetoid_le (α := f) (τ := g) (r := h.opened.vertexSetoid.comap fun p => (σ p).1)
      (fun p => ?_) (fun p => ?_)) e
    · show h.opened.vertexSetoid (σ p).1 (σ (f p)).1
      by_cases hp : P.IsLowerPoint s b U p.1
      · rw [hσ₁ p hp, hσ₂ (f p) (fun hl => (hflipb p.2).1 hl hp)]
        exact Setoid.refl' _ _
      · rw [hσ₂ p hp, hσ₁ (f p) ((hflipb p.2).2 hp)]
        show h.opened.vertexSetoid _
          (cutEquiv P (.beside (P.arc (P.flipPoint (P.flipPoint p.1)))))
        rw [P.flipPoint_flipPoint]
        exact Setoid.refl' _ _
    · show h.opened.vertexSetoid (σ p).1 (σ (g p)).1
      exact h.vertexSetoid_ballGlue hs (fun p => (σ p).1) hσ₁ hσ₂ p
  · refine Quotient.exact (Option.some.inj ((hψv ⟨σ p, hgood p⟩).symm.trans ?_))
    by_cases hp : P.IsLowerPoint s b U p.1
    · show h.ballVertex (σ p).1 = _
      rw [hσ₁ p hp, h.ballVertex_cutEquiv]
      show (some (P.arc (P.arc (P.flipPoint p.1)))).bind _ = _
      simp only [P.arc_arc, Option.bind_some, dif_pos ((h.flip _).2 p.2)]
      exact congrArg some (hfc p.2).symm
    · show h.ballVertex (σ p).1 = _
      rw [hσ₂ p hp, h.ballVertex_cutEquiv]
      show (some (P.arc (P.arc p.1))).bind _ = _
      simp only [P.arc_arc, Option.bind_some, dif_pos p.2]
  · obtain ⟨w, hw⟩ := (cutEquiv P).surjective u.1.1
    have hp := hψ u
    rw [← hw, symm_apply_apply] at hp
    have hmem := hw ▸ u.1.2.1
    show h.opened.vertexSetoid (σ (ψ u)).1 u.1.1
    rw [← hw]
    rcases w with x | q | q
    · rcases eq_zero_or_place x with ⟨d, rfl⟩ | ⟨q, rfl⟩
      · rw [pointTail_seg_zero] at hp
        cases hp
      · rw [pointTail_seg_place] at hp
        have e := Option.some.inj hp
        have hl := (h.mem_seg_place_iff hN q).1 hmem
        rw [hσ₂ (ψ u) (e ▸ (hflipb ((h.flip q).1 hl.1)).1 hl), ← e]
        have := hcornerBeside (P.arc q)
        rwa [P.arc_arc] at this
    · have e : q = (ψ u).1 := Option.some.inj hp
      rw [hσ₁ (ψ u) (e ▸ (h.mem_along_iff hN q).1 hmem), ← e]
      exact Setoid.symm' _ (hcornerAlong q)
    · have e : P.arc q = (ψ u).1 := Option.some.inj hp
      have hl := (hN.beside_mem q).1 hmem
      rw [hσ₂ (ψ u) (e ▸ fun hl' => (harcb hl.1).1 hl' hl), ← e, P.arc_arc]
      exact Setoid.refl' _ _

/-- The vertices: the feet and the points of the ball. -/
theorem card_vertices (hs : P.IsCoorientation s) :
    Nat.card (Quotient (h.opened.vertexSetoid.comap
        (Subtype.val : {d // d ∈ N ∧ h.opened.kind d = .lake} → Fin h.opened.size))) =
      Nat.card (Quotient (h.opened.vertexSetoid.comap
          (fun x : {d : Fin C.size // cutEquiv P (.seg ⟨d, 0⟩) ∈ N ∧
            h.opened.kind (cutEquiv P (.seg ⟨d, 0⟩)) = .lake} => cutEquiv P (.seg ⟨x.1, 0⟩)))) +
        numCircles h.ballFlip (ballGlue U) :=
  (card_quotient_eq_add_of_isSaturated
      (K := {u : {d : Fin h.opened.size // d ∈ N ∧ h.opened.kind d = .lake} |
        h.ballVertex u.1 = none})
      (h.opened.vertexSetoid.comap Subtype.val) fun x _ e (hx : h.ballVertex x.1 = none) =>
        ((h.ballVertex_eq_of_vertexSetoid hN _ _ e).2 x.2.1).symm.trans hx).trans
    (congrArg₂ (· + ·) (h.card_foot_vertices hN) (h.card_point_vertices hN hs))

end Pattern.IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex
