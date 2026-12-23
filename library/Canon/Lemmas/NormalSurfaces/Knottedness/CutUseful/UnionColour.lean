/-
The colour of pieces with a side of a surface parallel to them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.BesideColour
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CutColour
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SheetHalf
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideBranch
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideGenus

/-!
# The colour of a union

Let `M` be pieces of lakes in the complex cut along a disc `D` together with one copy of `D`, and
let `T` be a surface with the points and arcs of the surface parallel to `M` in the lakes. A side
of `T` away from the pieces and from the cuts gives with the pieces and the regions all of whose
edges lie beside them a colour of the lakes of the complex, connected when the side is.

## Main definitions

* `PatternedComplex.Pattern.IsAbsorbed`: what is asked of the pieces.
* `PatternedComplex.Pattern.unionColour`: the colour.

## Main results

* `PatternedComplex.Pattern.IsAbsorbed.isColouring_unionColour`: it is a colouring.
* `PatternedComplex.Pattern.IsAbsorbed.joined_unionColour`: it is connected.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

/-- What is asked of pieces with one copy of a surface: they reach the surface, are at least as
many vertices and faces as segments, and no marked circle meets them. -/
structure IsAbsorbed (D : C.Pattern) (M : Finset (Fin (C.cut D).size)) : Prop where
  /-- They can be pushed off. -/
  pushable : (C.cut D).IsPushable M
  /-- The pieces are lakes. -/
  kind_eq : ∀ x, D.halfColour M x = true → C.kind x.1 = .lake
  /-- One copy is there at each point of a lake. -/
  beside_iff : ∀ p : Point D.count, C.kind p.1 = .lake →
    (cutEquiv D (.beside p) ∈ M ↔ cutEquiv D (.beside (D.arc p)) ∉ M)
  /-- A piece at an arc comes with the copy beside it. -/
  beside_of_along : ∀ p : Point D.count, C.kind p.1 = .lake →
    cutEquiv D (.along p) ∈ M → cutEquiv D (.beside p) ∈ M
  /-- Every piece reaches the surface. -/
  joined : ∀ x : {x // D.halfColour M x = true}, ∃ y : {x // D.halfColour M x = true},
    y.1.2.1 ≠ 0 ∧ Relation.EqvGen (fun a b : {x // D.halfColour M x = true} =>
      D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) x y
  /-- The segments are no more than the vertices and faces. -/
  euler : Nat.card (Quotient (D.gapSetoid.comap
      (Subtype.val : {x // D.halfColour M x = true} → Place D.count))) ≤
    D.halfVertices M + D.halfFaces M
  /-- The darts in lakes at a vertex of a piece follow each other round it. -/
  turn : ∀ d e, C.kind d = .lake → C.kind e = .lake → C.vertexSetoid d e →
    D.halfColour M ⟨e, 0⟩ = true → C.turn.SameCycle d e
  /-- No marked circle without points meets a piece. -/
  no_circle : ∀ A : Set (Fin C.size),
    (∀ d ∈ A, C.IsLineDart d ∧ D.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ D.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
    (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) →
    ∀ d ∈ A, ∀ e, C.kind e = .lake → C.vertexSetoid d e → D.halfColour M ⟨e, 0⟩ = false

variable {D : C.Pattern} {M : Finset (Fin (C.cut D).size)} {T : (C.cut D).Pattern}
  {colR : Place T.count → Bool}

open Classical in
variable (M colR) in
/-- The colour of the union. -/
noncomputable def unionColour (x : Place D.count) : Bool :=
  decide (∃ y, D.gapSetoid x y ∧ C.kind y.1 = .lake ∧ IsUnionDart M colR (cutEquiv D (.seg y)))

/-- The segments of one face are in one region. -/
theorem sameRegion_seg_of_faceSetoid {x y : Place D.count} (hxy : D.faceSetoid x y) :
    (C.cut D).SameRegion (cutEquiv D (.seg x)) (cutEquiv D (.seg y)) := by
  induction hxy with
  | rel x y hxy =>
    subst hxy
    have h1 : ∀ u, (C.cut D).SameRegion (cutEquiv D u) (cutEquiv D (D.cutNext u)) := fun u => by
      rw [← cut_next]
      exact sameRegion_next _
    by_cases hx : x.2.1 < D.count x.1
    · refine (h1 _).trans ?_
      rw [D.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hx⟩⟩) rfl rfl, nextGap, dif_pos hx]
      exact h1 _
    · have := x.2.2
      rw [nextGap, dif_neg hx,
        ← D.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl]
      exact h1 _
  | refl => exact Perm.SameCycle.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The segments of one region are on one face. -/
theorem faceSetoid_of_sameRegion_seg {x y : Place D.count}
    (h : (C.cut D).SameRegion (cutEquiv D (.seg x)) (cutEquiv D (.seg y))) :
    D.faceSetoid x y := by
  let τ : D.CutDart → Option (Quotient D.faceSetoid) := fun u => match u with
    | .seg x => some ⟦x⟧
    | .along p => some ⟦(D.arc p).place⟧
    | .beside _ => none
  have hstep : ∀ v,
      τ ((cutEquiv D).symm v) = τ ((cutEquiv D).symm ((C.cut D).next v)) := fun v => by
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective v
    rw [cut_next, symm_apply_apply, symm_apply_apply]
    rcases u with z | p | p
    · have hz : D.faceSetoid z (D.nextGap z) := Relation.EqvGen.rel _ _ rfl
      by_cases hlt : z.2.1 < D.count z.1
      · rw [D.cutNext_seg_eq_along (q := ⟨z.1, ⟨z.2.1, hlt⟩⟩) rfl rfl]
        rw [nextGap, dif_pos hlt] at hz
        exact congrArg some (Quotient.sound hz)
      · have := z.2.2
        rw [D.cutNext_seg_eq_seg (y := ⟨C.next z.1, 0⟩) (by omega) rfl rfl]
        rw [nextGap, dif_neg hlt] at hz
        exact congrArg some (Quotient.sound hz)
    · rfl
    · rfl
  have := (Perm.sameCycle_setoid_le_of_step (C.cut D).next
    (Setoid.ker fun v => τ ((cutEquiv D).symm v)) hstep h :)
  simp only [Setoid.ker_def, symm_apply_apply, τ] at this
  exact Quotient.exact (Option.some.inj this)

/-- A dart of a lake not of a copy has a segment in its region. -/
theorem sameRegion_along_place (p : Point D.count) :
    (C.cut D).SameRegion (cutEquiv D (.along p)) (cutEquiv D (.seg (D.arc p).place)) := by
  rw [show CutDart.seg (D.arc p).place = D.cutNext (.along p) from rfl, ← cut_next]
  exact sameRegion_next _

/-- The segment before a point is in the region of the arc at it. -/
theorem sameRegion_gapBefore_along (p : Point D.count) :
    (C.cut D).SameRegion (cutEquiv D (.seg (D.gapBefore p))) (cutEquiv D (.along p)) := by
  rw [← D.cutNext_seg_eq_along (x := D.gapBefore p) (q := p) rfl rfl, ← cut_next]
  exact sameRegion_next _

/-- A map that keeps the steps keeps what they join. -/
private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → r' (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen r' (f a) (f b) := by
  induction h with
  | rel a b h => exact .rel _ _ (hf a b h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

namespace IsAbsorbed

variable (hA : IsAbsorbed D M) (hB : IsBesideColour D M T colR) (hsep : C.HasSeparateCaps)
  (hs : C.HasSteadyBridges)
include hA hB hs

omit hB hs in
/-- Being in the side is the same all round a region. -/
theorem isUnionDart_congr {u v : Fin (C.cut D).size} (h : (C.cut D).SameRegion u v) :
    IsUnionDart M colR u ↔ IsUnionDart M colR v := by
  refine or_congr (hA.pushable.mem_iff_of_sameRegion h).symm (or_congr ?_ ?_)
  · exact ⟨hA.pushable.isBandRegion_of_sameRegion h,
      hA.pushable.isBandRegion_of_sameRegion h.symm⟩
  · exact ⟨fun ⟨g, hg, hc⟩ => ⟨g, h.symm.trans hg, hc⟩, fun ⟨g, hg, hc⟩ => ⟨g, h.trans hg, hc⟩⟩

/-- At an arc the side is that of the copy in the set. -/
theorem isUnionDart_along {p : Point D.count} (hp : C.kind p.1 = .lake) :
    IsUnionDart M colR (cutEquiv D (.along p)) ↔ cutEquiv D (.beside p) ∈ M := by
  have hk : (C.cut D).kind (cutEquiv D (.along p)) = .lake := (cut_kind D _).trans hp
  have hflip : (C.cut D).flip (cutEquiv D (.along p)) = cutEquiv D (.beside p) := cut_flip D _
  by_cases ha : cutEquiv D (.along p) ∈ M
  · exact iff_of_true (Or.inl ha) (hA.beside_of_along p hp ha)
  refine ⟨fun hU => ?_, fun hb =>
    hB.isUnionDart_of_flip_mem hk hA.pushable hs ha (hflip.symm ▸ hb)⟩
  by_contra hb
  have := (hB.isUnionDart_iff hk hA.pushable hs ha (hflip.symm ▸ hb)).1 hU
  exact Bool.false_ne_true ((hB.cut p _).symm.trans this)

include hsep

/-- On the lakes the colour is that of the segment. -/
theorem unionColour_iff {x : Place D.count} (hx : C.kind x.1 = .lake) :
    unionColour M colR x = true ↔ IsUnionDart M colR (cutEquiv D (.seg x)) := by
  simp only [unionColour, decide_eq_true_eq]
  refine ⟨fun ⟨y, hy, hyk, hU⟩ => ?_, fun hU => ⟨x, Setoid.refl' _ _, hx, hU⟩⟩
  rcases (D.gapSetoid_iff_mateGap (by rw [hyk]; decide) (by rw [hx]; decide)).1
    (Setoid.symm' _ hy) with rfl | rfl
  · exact hU
  · rw [← D.boundaryMate_seg hs (x := y) (y := D.mateGap y) (by rw [hyk]; decide) rfl rfl]
    exact hB.isUnionDart_boundaryMate ((cut_kind D _).trans hyk) hA.pushable hs
      (hsep.cut hs D) hU

/-- The pieces are coloured. -/
theorem unionColour_of_halfColour {x : Place D.count} (hx : D.halfColour M x = true) :
    unionColour M colR x = true :=
  (hA.unionColour_iff hB hsep hs (hA.kind_eq x hx)).2 (Or.inl (of_decide_eq_true hx))

/-- **The union is a colouring.** -/
theorem isColouring_unionColour : D.IsColouring (unionColour M colR) := by
  classical
  refine ⟨fun x y hxy => ?_, fun d hd => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [unionColour]
    exact decide_eq_decide.2 ⟨fun ⟨z, hz, h'⟩ => ⟨z, Setoid.trans' _ (Setoid.symm' _ hxy) hz, h'⟩,
      fun ⟨z, hz, h'⟩ => ⟨z, Setoid.trans' _ hxy hz, h'⟩⟩
  · rw [Bool.eq_iff_iff, hA.unionColour_iff hB hsep hs ((C.kind_next d).trans hd),
      hA.unionColour_iff hB hsep hs (x := ⟨d, Fin.last _⟩) hd]
    refine (hA.isUnionDart_congr (sameRegion_seg_of_faceSetoid ?_)).symm
    refine Relation.EqvGen.rel _ _ ?_
    rw [nextGap, dif_neg (by simp)]
  · rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true,
      hA.unionColour_iff hB hsep hs (x := p.place) hp,
      hA.unionColour_iff hB hsep hs (x := D.gapBefore p) hp,
      hA.isUnionDart_congr (sameRegion_gapBefore_along p), hA.isUnionDart_along hB hs hp]
    have hp' : C.kind (D.arc p).1 = .lake := (D.kind_arc p).trans hp
    have e := sameRegion_along_place (D.arc p)
    rw [D.arc_arc] at e
    rw [← hA.isUnionDart_congr e, hA.isUnionDart_along hB hs hp', hA.beside_iff p hp, not_not]
  · rw [Bool.eq_iff_iff, hA.unionColour_iff hB hsep hs (x := (D.arc p).place)
        ((D.kind_arc p).trans hp),
      hA.unionColour_iff hB hsep hs (x := D.gapBefore p) hp]
    exact (hA.isUnionDart_congr ((sameRegion_gapBefore_along p).trans
      (sameRegion_along_place p))).symm

omit hsep in
/-- A coloured gap of the parallel surface is the middle gap of a segment. -/
theorem exists_seg_of_colR {g : Place T.count} (hk : (C.cut D).kind g.1 = .lake)
    (hc : colR g = true) : ∃ x, C.kind x.1 = .lake ∧ g.1 = cutEquiv D (.seg x) ∧
      g = middleGap M T g.1 ∧ g.1 ∉ M ∧ (C.cut D).flip g.1 ∉ M ∧
      IsUnionDart M colR g.1 := by
  obtain ⟨hM, hf, he⟩ := hB.eq_middleGap hk hA.pushable hs (i := g.2) hc
  obtain ⟨u, i⟩ := g
  obtain ⟨v, rfl⟩ := (cutEquiv D).surjective u
  rcases v with x | p | p
  · exact ⟨x, (cut_kind D (.seg x)).symm.trans hk, rfl, he, hM, hf,
      Or.inr (Or.inr ⟨_, Perm.SameCycle.refl _ _, hc⟩)⟩
  · rw [hB.cut p i] at hc
    cases hc
  · rw [hB.copy p i] at hc
    cases hc

/-- Off the pieces a coloured gap has a coloured middle gap. -/
theorem middleGap_of_unionColour {x : Place D.count} (hx : C.kind x.1 = .lake)
    (hc : unionColour M colR x = true) (h₁ : D.halfColour M x = false)
    (h₂ : D.halfColour M (D.mateGap x) = false) :
    cutEquiv D (.seg x) ∉ M ∧ (C.cut D).flip (cutEquiv D (.seg x)) ∉ M ∧
      colR (middleGap M T (cutEquiv D (.seg x))) = true := by
  have hk : (C.cut D).kind (cutEquiv D (.seg x)) = .lake := (cut_kind D _).trans hx
  have hM : cutEquiv D (.seg x) ∉ M := of_decide_eq_false h₁
  have hf : (C.cut D).flip (cutEquiv D (.seg x)) ∉ M := fun e => of_decide_eq_false h₂ (by
    have := (hA.pushable.flip_mem_iff_boundaryMate_mem (hs.cut D) (by rw [hk]; decide) hM).1 e
    rwa [D.boundaryMate_seg hs (x := x) (y := D.mateGap x) (by rw [hx]; decide) rfl rfl] at this)
  exact ⟨hM, hf, (hB.isUnionDart_iff hk hA.pushable hs hM hf).1
    ((hA.unionColour_iff hB hsep hs hx).1 hc)⟩

omit hA hB hsep hs in
/-- What is joined in the side stays beside the boundary. -/
private theorem exists_ne_zero_congr {x x' : D.sideGaps (unionColour M colR)}
    (h : Relation.EqvGen (fun a b : D.sideGaps (unionColour M colR) =>
      D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) x x') :
    (∃ y : D.sideGaps (unionColour M colR), y.1.2.1 ≠ 0 ∧ Relation.EqvGen
      (fun a b : D.sideGaps (unionColour M colR) => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1)
        x y) ↔
    ∃ y : D.sideGaps (unionColour M colR), y.1.2.1 ≠ 0 ∧ Relation.EqvGen
      (fun a b : D.sideGaps (unionColour M colR) => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1)
        x' y :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩

/-- A segment with a piece on one of its sides is joined to the boundary. -/
private theorem exists_ne_zero_of_halfColour {x : D.sideGaps (unionColour M colR)}
    (hx : D.halfColour M x.1 = true ∨ D.halfColour M (D.mateGap x.1) = true) :
    ∃ y : D.sideGaps (unionColour M colR), y.1.2.1 ≠ 0 ∧ Relation.EqvGen
      (fun a b : D.sideGaps (unionColour M colR) => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1)
        x y := by
  let up : {x // D.halfColour M x = true} → D.sideGaps (unionColour M colR) := fun z =>
    ⟨z.1, hA.kind_eq z.1 z.2, hA.unionColour_of_halfColour hB hsep hs z.2⟩
  rcases hx with hx | hx
  swap
  · refine (exists_ne_zero_congr (x' := up ⟨_, hx⟩) (.rel _ _ (Or.inl
      ((D.gapSetoid_iff_mateGap (by rw [x.2.1]; decide) (by rw [hA.kind_eq _ hx]; decide)).2
        (Or.inr rfl))))).2 ?_
    obtain ⟨y, hy, hxy⟩ := hA.joined ⟨_, hx⟩
    exact ⟨up y, hy, eqvGen_map up (fun _ _ e => e) hxy⟩
  · obtain ⟨y, hy, hxy⟩ := hA.joined ⟨x.1, hx⟩
    exact ⟨up y, hy, eqvGen_map (a := ⟨x.1, hx⟩) (b := y) up (fun _ _ e => e) hxy⟩

omit hA hB hsep in
/-- A step in the side of the parallel surface is a step of the segments. -/
private theorem gapSetoid_or_faceSetoid_of_seg {g g' : T.sideGaps colR}
    (hgg' : T.gapSetoid g.1 g'.1 ∨ T.faceSetoid g.1 g'.1) {x x' : Place D.count}
    (hxk : C.kind x.1 = .lake) (hxk' : C.kind x'.1 = .lake)
    (hx : cutEquiv D (.seg x) = g.1.1) (hx' : cutEquiv D (.seg x') = g'.1.1) :
    D.gapSetoid x x' ∨ D.faceSetoid x x' := by
  rcases hgg' with hgg' | hgg'
  · refine Or.inl ((D.gapSetoid_iff_mateGap (by rw [hxk]; decide) (by rw [hxk']; decide)).2
      (((T.gapSetoid_iff_mateGap (by rw [g.2.1]; decide) (by rw [g'.2.1]; decide)).1 hgg').imp
        (fun e => ?_) fun e => ?_))
    · exact CutDart.seg.inj ((cutEquiv D).injective
        (hx'.trans ((congrArg Sigma.fst e).trans hx.symm)))
    · refine CutDart.seg.inj ((cutEquiv D).injective ?_)
      rw [hx', e, fst_mateGap, ← hx,
        D.boundaryMate_seg hs (x := x) (y := D.mateGap x) (by rw [hxk]; decide) rfl rfl]
  · refine Or.inr (faceSetoid_of_sameRegion_seg ?_)
    rw [hx, hx']
    rw [T.faceSetoid_eq] at hgg'
    refine (Perm.sameCycle_setoid_le_of_step T.nextPerm
      ((Perm.SameCycle.setoid (C.cut D).next).comap Sigma.fst) (fun z => ?_) hgg' :)
    show (C.cut D).SameRegion z.1 (T.nextPerm z).1
    rw [nextPerm_apply, nextGap]
    split
    · next hlt => exact T.sameRegion_arc ⟨z.1, ⟨z.2.1, hlt⟩⟩
    · exact sameRegion_next _

/-- The segment at a point of the parallel surface is joined to the boundary. -/
private theorem exists_ne_zero_of_point {q : Point T.count} (hq : (C.cut D).kind q.1 = .lake)
    {y : D.sideGaps (unionColour M colR)} (hy : cutEquiv D (.seg y.1) = q.1) :
    ∃ z : D.sideGaps (unionColour M colR), z.1.2.1 ≠ 0 ∧ Relation.EqvGen
      (fun a b : D.sideGaps (unionColour M colR) => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1)
        y z := by
  classical
  have hq' : 0 < T.count q.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.2
  rw [hB.count q.1 hq, markCount] at hq'
  have hm : IsTailMark M q.1 ∨ IsHeadMark M q.1 := by
    by_contra hno
    push Not at hno
    simp [hno.1, hno.2] at hq'
  obtain ⟨b, hqb, hbf⟩ : ∃ b, (C.cut D).SameRegion q.1 b ∧ (C.cut D).flip b ∈ M := by
    rcases hm with e | e
    · exact ⟨(C.cut D).next⁻¹ q.1, ⟨-1, by simp⟩, e.2.2⟩
    · exact ⟨(C.cut D).next q.1, sameRegion_next _, e.2.2⟩
  have hq₀ : q.1 ∉ M := hm.elim And.left And.left
  have hyb : (C.cut D).SameRegion (cutEquiv D (.seg y.1)) b := by rw [hy]; exact hqb
  obtain ⟨v, rfl⟩ := (cutEquiv D).surjective b
  have hvk : (C.cut D).kind (cutEquiv D v) = .lake :=
    ((C.cut D).kind_eq_of_sameRegion hqb).trans hq
  have hU := (hA.unionColour_iff hB hsep hs y.2.1).1 y.2.2
  rcases v with z | p | p
  · have hzk : C.kind z.1 = .lake := (cut_kind D (.seg z)).symm.trans hvk
    have hz : D.halfColour M (D.mateGap z) = true := decide_eq_true (by
      have := (hA.pushable.flip_mem_iff_boundaryMate_mem (hs.cut D) (by rw [hvk]; decide)
        fun e => hq₀ ((hA.pushable.mem_iff_of_sameRegion hqb).1 e)).1 hbf
      rwa [D.boundaryMate_seg hs (x := z) (y := D.mateGap z) (by rw [hzk]; decide) rfl rfl]
        at this)
    let z' : D.sideGaps (unionColour M colR) :=
      ⟨z, hzk, (hA.unionColour_iff hB hsep hs hzk).2 ((hA.isUnionDart_congr hyb).1 hU)⟩
    exact (exists_ne_zero_congr (x' := z')
      (.rel _ _ (Or.inr (faceSetoid_of_sameRegion_seg hyb)))).2
      (hA.exists_ne_zero_of_halfColour hB hsep hs (Or.inr hz))
  · have hz := hyb.trans (sameRegion_along_place p)
    have hpk := (D.kind_arc p).trans ((cut_kind D (.along p)).symm.trans hvk)
    let z' : D.sideGaps (unionColour M colR) := ⟨(D.arc p).place, hpk,
      (hA.unionColour_iff hB hsep hs hpk).2 ((hA.isUnionDart_congr hz).1 hU)⟩
    exact ⟨z', Nat.succ_ne_zero _, .rel _ _ (Or.inr (faceSetoid_of_sameRegion_seg hz))⟩
  · exfalso
    obtain ⟨n, hn⟩ := hyb.symm.exists_nat_pow_eq
    rw [Perm.coe_pow, iterate_cut_next] at hn
    have : ∀ n, ∃ r, D.cutNext^[n] (.beside p) = .beside r := fun n => by
      induction n with
      | zero => exact ⟨p, rfl⟩
      | succ n ih =>
        obtain ⟨r, hr⟩ := ih
        exact ⟨_, by rw [iterate_succ_apply', hr]; rfl⟩
    obtain ⟨r, hr⟩ := this n
    exact absurd (hr.symm.trans ((cutEquiv D).injective hn)) (by simp)

/-- **The union is connected** when the side of the parallel surface is, and is empty or reaches
its boundary. -/
theorem joined_unionColour (hD : D.IsDisc)
    (hR : ∀ g g' : T.sideGaps colR, Relation.EqvGen
      (fun a b : T.sideGaps colR => T.gapSetoid a.1 b.1 ∨ T.faceSetoid a.1 b.1) g g')
    (hpt : ∀ _ : T.sideGaps colR, ∃ q : Point T.count, (C.cut D).kind q.1 = .lake) :
    ∀ x y : D.sideGaps (unionColour M colR), Relation.EqvGen
      (fun a b : D.sideGaps (unionColour M colR) => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1)
        x y := by
  classical
  have hcol := hA.isColouring_unionColour hB hsep hs
  let Side := D.sideGaps (unionColour M colR)
  let R : Side → Side → Prop := fun a b => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1
  have hall : ∀ x : Side, ∃ y : Side, y.1.2.1 ≠ 0 ∧ Relation.EqvGen R x y := by
    intro x
    by_cases hx : D.halfColour M x.1 = true ∨ D.halfColour M (D.mateGap x.1) = true
    · exact hA.exists_ne_zero_of_halfColour hB hsep hs hx
    push Not at hx
    obtain ⟨-, -, hc⟩ := hA.middleGap_of_unionColour hB hsep hs x.2.1 x.2.2
      (Bool.eq_false_iff.2 hx.1) (Bool.eq_false_iff.2 hx.2)
    -- the side of the parallel surface is joined alike
    choose xs hxk hxe _ _ _ hxU using fun g : T.sideGaps colR =>
      hA.exists_seg_of_colR hB hs g.2.1 g.2.2
    let up : T.sideGaps colR → Side := fun g =>
      ⟨xs g, hxk g, (hA.unionColour_iff hB hsep hs (hxk g)).2 (hxe g ▸ hxU g)⟩
    let g : T.sideGaps colR := ⟨middleGap M T (cutEquiv D (.seg x.1)),
      (cut_kind D _).trans x.2.1, hc⟩
    obtain ⟨q, hq⟩ := hpt g
    have hm : IsTailMark M q.1 ∨ IsHeadMark M q.1 := by
      have hq' : 0 < T.count q.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.2
      rw [hB.count q.1 hq, markCount] at hq'
      by_contra hno
      push Not at hno
      simp [hno.1, hno.2] at hq'
    let g' : T.sideGaps colR := ⟨middleGap M T q.1, hq,
      hB.middleGap_of_mark hq hA.pushable hs hm⟩
    have hxg : up g = x := Subtype.ext (CutDart.seg.inj ((cutEquiv D).injective (hxe g).symm))
    refine (exists_ne_zero_congr (x' := up g') ?_).2
      (hA.exists_ne_zero_of_point hB hsep hs hq (hxe g').symm)
    rw [← hxg]
    exact eqvGen_map up (fun a b e => gapSetoid_or_faceSetoid_of_seg hs e (hxk a) (hxk b)
      (hxe a).symm (hxe b).symm) (hR g g')
  intro x y
  obtain ⟨x', hx', hxx⟩ := hall x
  obtain ⟨y', hy', hyy⟩ := hall y
  have hpl : ∀ z : Side, z.1.2.1 ≠ 0 → ∃ p : Point D.count, p.place = z.1 := fun z hz =>
    ⟨⟨z.1.1, ⟨z.1.2.1 - 1, by omega⟩⟩, Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hz)⟩
  obtain ⟨p, hp⟩ := hpl x' hx'
  obtain ⟨q, hq⟩ := hpl y' hy'
  have := hcol.eqvGen_place hsep hD
    (show C.kind p.1 = .lake by rw [show p.1 = x'.1.1 from congrArg Sigma.fst hp]; exact x'.2.1)
    (show C.kind q.1 = .lake by rw [show q.1 = y'.1.1 from congrArg Sigma.fst hq]; exact y'.2.1)
    (hp ▸ x'.2.2) (hq ▸ y'.2.2)
  refine .trans _ _ _ hxx (.trans _ _ _ ?_ (.symm _ _ hyy))
  obtain ⟨xv, xk, xc⟩ := x'
  obtain ⟨yv, yk, yc⟩ := y'
  dsimp only at hp hq
  subst hp hq
  exact this

end IsAbsorbed

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
