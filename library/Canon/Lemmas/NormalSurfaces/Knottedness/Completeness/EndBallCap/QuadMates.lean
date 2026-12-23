/-
The mates across from the sides of the quads of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage

/-!
# Across the sides of the quads of an end ball

With the regions at the frontier of an end ball unglued, the boundary mate of the head side of a
quad is the tail side of a quad, at no mark, or lies on a lake, at a mark; likewise from the tail
side. In both cases the two flags are joined within the ball.

## Main results

* `PatternedComplex.Pattern.IsEndBall.exists_mate_head`: across from a head side.
* `PatternedComplex.Pattern.IsEndBall.exists_mate_tail`: across from a tail side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
include h

/-- A first segment among the quads is a rising one at the tail. -/
private theorem exists_exit_of_quad {v : Fin C.size} (a : 0 < P.count v)
    (hq : P.IsEndQuadDart K U (.seg ⟨v, 0⟩)) : ∃ e, P.IsExit K U e ∧ v = C.rot e := by
  obtain ⟨e, he, a', hq | hq | hq | hq⟩ := hq
  · obtain rfl : v = C.flip e := congrArg Sigma.fst (CutDart.seg.inj hq)
    rw [P.count_flip, h.count_eq_zero he.1] at a
    omega
  · exact ⟨e, he, congrArg Sigma.fst (CutDart.seg.inj hq)⟩
  · cases hq
  · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hq)
    simp [Point.place] at this

/-- A last segment among the quads is a rising one at the head. -/
private theorem exists_exit_of_quad_last {v : Fin C.size} (a : 0 < P.count v)
    (hq : P.IsEndQuadDart K U (.seg ⟨C.flip v, Fin.last _⟩)) :
    ∃ e, P.IsExit K U e ∧ v = C.rot (C.next e) := by
  have hpos : 0 < P.count (C.flip v) := by rwa [P.count_flip]
  obtain ⟨e, he, a', hq | hq | hq | hq⟩ := hq
  · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hq)
    simp only [Fin.val_last, Fin.val_zero] at this
    omega
  · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hq)
    simp only [Fin.val_last, Fin.val_zero] at this
    omega
  · cases hq
  · refine ⟨e, he, C.flip.injective ?_⟩
    have := congrArg Sigma.fst (CutDart.seg.inj hq)
    exact this.trans (h.arc_endPoint_spec he.1 a').1

include hG hs

/-- What holds of an end that is joined to a quad. -/
private theorem exitVertical_spec {d : Fin C.size} (hd : P.IsExitVertical K U d) :
    C.kind d ≠ .cap ∧ C.kind (C.flip d) ≠ .cap ∧
      ∃ a : 0 < P.count d, P.IsLowerPoint s b U ⟨d, ⟨0, a⟩⟩ := by
  obtain ⟨k₁, k₂, -⟩ :=
    (h.isEndLakes.of_isEndVertical hG.steady hG.separateCaps hs
      (h.isEndVertical_of_exitVertical hd)).1
  exact ⟨k₁, by rwa [← kind_rot], h.isLowerPoint_of_exitVertical hs hd⟩

omit hG hs in
/-- The mark of a split edge between two unglued regions is the old one. -/
private theorem mark_unglue_pair {u w : P.CutDart}
    (hu : cutEquiv P u ∈ P.frontierRegions K U) (hw : cutEquiv P w ∈ P.frontierRegions K U)
    (hmate : ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate (cutEquiv P u) =
      cutEquiv P w) (hm : P.cutMark u = false) :
    ((C.cut P).unglue h.isUngluable_frontierRegions).mark (cutEquiv P u) = false := by
  refine Bool.eq_false_iff.2 fun hmk => ?_
  rcases (mark_unglue _ _).1 hmk with e | ⟨x, y, -, hy, -, hyW, hk⟩
  · rw [cut_mark, hm] at e
    simp at e
  · rcases eq_or_eq_boundaryMate (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (d := cutEquiv P u) (e := y) (by rw [kind_unglue_of_mem _ hu]; decide)
        (by rw [kind_unglue_of_not_mem _ hyW, hk]; decide) hy with e | e
    · exact hyW (e ▸ hu)
    · exact hyW ((e.trans hmate) ▸ hw)

omit hG hs in
/-- The head side of a quad is a dart at the frontier. -/
private theorem headDart_mem {e : Fin C.size} (he : P.IsExit K U e) :
    cutEquiv P (.seg (⟨C.flip (C.rot (C.next e)), Fin.last _⟩ : Place P.count)) ∈
      P.frontierRegions K U := by
  have a₀ := h.count_rot_pos he.1
  set v₀ := C.rot (C.next e)
  have hlast : P.IsEndQuadDart K U (.seg (⟨C.flip v₀, Fin.last _⟩ : Place P.count)) := by
    refine ⟨e, he, a₀, Or.inr (Or.inr (Or.inr (congrArg CutDart.seg ?_)))⟩
    obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he.1 a₀
    exact Place.ext_val h₁.symm (by simpa [Point.place, -next_apply] using h₂.symm)
  exact mem_frontierRegions.2 (Or.inl hlast)

/-- From the head side of a quad the chain of edges ends at a first segment of its class. -/
private theorem exists_headEnd {e : Fin C.size} (he : P.IsExit K U e)
    (a₀ : 0 < P.count (C.rot e)) :
    ∃ (v : Fin C.size) (a : 0 < P.count v), P.exitSetoid K U (C.rot (C.next e)) v ∧
      Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
        (P.arc ⟨C.rot e, ⟨0, a₀⟩⟩) ⟨v, ⟨0, a⟩⟩ ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
        (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) = cutEquiv P (.seg ⟨v, 0⟩) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).glue (cutEquiv P (.seg ⟨v, 0⟩)) =
        cutEquiv P (.seg ⟨v, 0⟩) := by
  classical
  set W := P.frontierRegions K U
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  set R := fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x)
  set v₀ := C.rot (C.next e)
  obtain ⟨a₁, hl₁⟩ := (h.isLowerPoint_of_exit he).2
  have hW := h.headDart_mem he
  have hd : X.glue (cutEquiv P (.seg (⟨C.flip v₀, Fin.last _⟩ : Place P.count))) =
      cutEquiv P (.seg (⟨C.flip v₀, Fin.last _⟩ : Place P.count)) :=
    (glue_unglue _ _).trans (if_pos hW)
  have hf : ∀ v, X.flip (cutEquiv P (.seg (⟨C.flip v, Fin.last _⟩ : Place P.count))) =
      cutEquiv P (.seg ⟨v, 0⟩) := fun v => by
    refine (cut_flip P _).trans
      (congrArg _ (congrArg CutDart.seg (Place.ext_val (C.flip_flip v) ?_)))
    simp [P.count_flip]
  obtain ⟨x, ⟨v, a, hv, hR, rfl⟩, hxe⟩ := exists_apply_eq_chainEnd X.flip_flip X.flip_ne
    X.glue_glue hd
    (P := fun u => ∃ v, ∃ a : 0 < P.count v, P.exitSetoid K U v₀ v ∧
      Relation.EqvGen R (P.arc ⟨C.rot e, ⟨0, a₀⟩⟩) ⟨v, ⟨0, a⟩⟩ ∧
        u = cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩))
    ⟨v₀, a₁, Setoid.refl' _ _, Relation.EqvGen.rel _ _ ⟨(h.arc _).2
      (h.isLowerPoint_endPoint he.1 a₀).1, hl₁.1, Or.inl (by
        rw [h.arc_endPoint he.1 a₀]
        exact (P.flipPoint_flipPoint _).symm)⟩, rfl⟩ (by
      rintro _ ⟨v, a, hv, hR, rfl⟩ hne
      rw [hf] at hne ⊢
      by_cases hvW : cutEquiv P (.seg (⟨v, 0⟩ : Place P.count)) ∈ W
      · exact absurd ((glue_unglue _ _).trans (if_pos hvW)) hne
      rw [glue_unglue, if_neg hvW, cut_glue] at hne ⊢
      by_cases hk : C.kind v = .glued
      swap
      · exact absurd (by rw [cutGlue, if_neg hk]) hne
      have hstep : P.exitSetoid K U v₀ (C.flip (C.glue v)) :=
        Setoid.trans' _ hv (Relation.EqvGen.rel _ _ ⟨hk, hvW, rfl⟩)
      obtain ⟨-, -, a', hl'⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inr hstep⟩
      obtain ⟨-, -, _, hl⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inr hv⟩
      refine ⟨C.flip (C.glue v), a', hstep, ?_, ?_⟩
      · have hp : (⟨C.flip (C.glue v), ⟨0, a'⟩⟩ : Point P.count) =
            P.flipPoint (P.gluePoint ⟨v, ⟨0, a⟩⟩) := by
          refine Point.ext_val (by simp) ?_
          rw [val_flipPoint, P.val_gluePoint hk]
          simp [P.count_glue]
        have hU : U (P.gluePoint ⟨v, ⟨0, a⟩⟩) := (h.flip _).1 (hp ▸ hl'.1)
        exact Relation.EqvGen.trans _ _ _ hR (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ ⟨hl.1, hU, Or.inr rfl⟩)
          (Relation.EqvGen.rel _ _ ⟨hU, hl'.1, Or.inl hp⟩))
      · rw [cutGlue, if_pos hk]
        refine congrArg _ (congrArg CutDart.seg (Place.ext_val (C.flip_flip _).symm ?_))
        simp [P.count_flip, P.count_glue])
  have hmate : X.boundaryMate (cutEquiv P (.seg (⟨C.flip v₀, Fin.last _⟩ : Place P.count))) =
      cutEquiv P (.seg ⟨v, 0⟩) := (hxe.symm.trans (hf v) :)
  have hfix : X.glue (cutEquiv P (.seg (⟨v, 0⟩ : Place P.count))) =
      cutEquiv P (.seg ⟨v, 0⟩) := by
    rw [← hmate]
    exact apply_chainEnd X.flip_flip X.flip_ne X.glue_glue hd
  exact ⟨v, a, hv, hR, hmate, hfix⟩

/-- A free mate of the head side is a lake at a mark. -/
private theorem exists_lake_of_headEnd {e : Fin C.size} (he : P.IsExit K U e)
    (a₀ : 0 < P.count (C.rot e)) {v : Fin C.size} {a : 0 < P.count v}
    (hv : P.exitSetoid K U (C.rot (C.next e)) v)
    (hR : Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
      (P.arc ⟨C.rot e, ⟨0, a₀⟩⟩) ⟨v, ⟨0, a⟩⟩)
    (hmate : ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
      (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) = cutEquiv P (.seg ⟨v, 0⟩))
    (hfix : ((C.cut P).unglue h.isUngluable_frontierRegions).glue (cutEquiv P (.seg ⟨v, 0⟩)) =
      cutEquiv P (.seg ⟨v, 0⟩))
    (hvW : cutEquiv P (.seg (⟨v, 0⟩ : Place P.count)) ∉ P.frontierRegions K U) :
    ∃ q : Point P.count, C.kind q.1 = .lake ∧ U q ∧ P.IsRim U q ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
        (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) =
          cutEquiv P (.seg (if s q = b then ⟨q.1, 0⟩ else q.place)) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).mark
        (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) = true := by
  classical
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  have hW := h.headDart_mem he
  obtain ⟨k₁, -, _, hl⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inr hv⟩
  have hk : C.kind v = .lake := by
    cases hk : C.kind v with
    | lake => rfl
    | cap => exact absurd hk k₁
    | glued =>
      exfalso
      rw [glue_unglue, if_neg hvW, cut_glue] at hfix
      exact (P.cutGlue_ne_iff (.seg (⟨v, 0⟩ : Place P.count))).2 hk ((cutEquiv P).injective hfix)
  refine ⟨⟨v, ⟨0, a⟩⟩, hk, hl.1, ?_, ?_, ?_⟩
  · refine ⟨⟨_, Setoid.refl' _ _, hl.1⟩, P.gluePoint (P.arc ⟨C.rot e, ⟨0, a₀⟩⟩), ?_, ?_⟩
    · refine Setoid.trans' _ (Setoid.symm' _ ?_) (circleSetoid_right _ _ _)
      exact Setoid.eqvGen_le (s := circleSetoid P.flipPoint P.gluePoint)
        (fun x y hxy => by
          rcases hxy.2.2 with rfl | rfl
          exacts [circleSetoid_left _ _ _, circleSetoid_right _ _ _]) hR
    · rw [← P.arc_gluePoint, h.arc]
      exact he.2.2.2.2
  · rw [if_pos hl.2]
    exact hmate
  · refine (mark_unglue _ _).2 (Or.inr ⟨_, cutEquiv P (.seg ⟨v, 0⟩), Setoid.refl' _ _, ?_, hW,
      hvW, by rw [cut_kind]; exact hk⟩)
    rw [← hmate]
    exact circleSetoid_boundaryMate (C := X) _

/-- **The mate across from the head side of a quad**: the side of another one, or a lake. -/
theorem exists_mate_head {e : Fin C.size} (he : P.IsExit K U e)
    (a₀ : 0 < P.count (C.rot e)) :
    (∃ e', P.IsExit K U e' ∧ ∃ a : 0 < P.count (C.rot e'),
        ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
          (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) =
            cutEquiv P (.seg ⟨C.rot e', 0⟩) ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).mark
          (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) = false ∧
        Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
          (P.arc ⟨C.rot e, ⟨0, a₀⟩⟩) ⟨C.rot e', ⟨0, a⟩⟩) ∨
      ∃ q : Point P.count, C.kind q.1 = .lake ∧ U q ∧ P.IsRim U q ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
          (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) =
            cutEquiv P (.seg (if s q = b then ⟨q.1, 0⟩ else q.place)) ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).mark
          (cutEquiv P (.seg ⟨C.flip (C.rot (C.next e)), Fin.last _⟩)) = true := by
  classical
  obtain ⟨v, a, hv, hR, hmate, hfix⟩ := h.exists_headEnd hG hs he a₀
  obtain ⟨-, -, _, hl⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inr hv⟩
  set W := P.frontierRegions K U
  set v₀ := C.rot (C.next e)
  have hW : cutEquiv P (.seg (⟨C.flip v₀, Fin.last _⟩ : Place P.count)) ∈ W := h.headDart_mem he
  by_cases hvW : cutEquiv P (.seg (⟨v, 0⟩ : Place P.count)) ∈ W
  · have hk : C.kind v = .glued := by
      simpa [cut_kind, cutKind] using h.isUngluable_frontierRegions.kind _ hvW
    rcases mem_frontierRegions.1 hvW with hq | hq
    · obtain ⟨e', he', rfl⟩ := h.exists_exit_of_quad a hq
      refine Or.inl ⟨e', he', a, hmate, h.mark_unglue_pair hW hvW hmate ?_, hR⟩
      show C.mark (C.flip v₀) = false
      have hg : C.kind (C.flip v₀) = .glued := by
        simpa [cut_kind, cutKind] using h.isUngluable_frontierRegions.kind _ hW
      exact Bool.eq_false_iff.2 fun hm => by simp [(hG.marksOnSeams _ hm).1] at hg
    · exfalso
      rw [cutGlue, if_pos hk] at hq
      have hq' : P.IsEndQuadDart K U
          (.seg (⟨C.flip (C.flip (C.glue v)), Fin.last _⟩ : Place P.count)) := by
        convert hq using 2
        exact Place.ext_val (C.flip_flip _) (by simp [C.flip_flip, P.count_glue])
      obtain ⟨e', he', hv'⟩ := h.exists_exit_of_quad_last
        (v := C.flip (C.glue v)) (by rwa [P.count_flip, P.count_glue]) hq'
      have ha' := h.count_rot_pos he'.1
      have hp : P.arc ⟨C.rot e', ⟨0, ha'⟩⟩ = P.gluePoint ⟨v, ⟨0, a⟩⟩ := by
        obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he'.1 ha'
        refine Point.ext_val (h₁.trans ?_) ?_
        · rw [← hv', C.flip_flip]
          simp
        · rw [P.val_gluePoint hk]
          rw [← hv', C.flip_flip, P.count_glue] at h₂
          simp only at h₂ ⊢
          omega
      have hn := he'.2.2.2.2
      rw [← h.arc, P.arc_gluePoint, hp, P.gluePoint_gluePoint] at hn
      exact hn hl.1
  · exact Or.inr (h.exists_lake_of_headEnd hG hs he a₀ hv hR hmate hfix hvW)

omit hG hs in
/-- The tail side of a quad is a dart at the frontier. -/
private theorem tailDart_mem {e : Fin C.size} (he : P.IsExit K U e) :
    cutEquiv P (.seg (⟨C.rot e, 0⟩ : Place P.count)) ∈ P.frontierRegions K U :=
  mem_frontierRegions.2 (Or.inl ⟨e, he, h.count_rot_pos he.1, Or.inr (Or.inl rfl)⟩)

/-- From the tail side of a quad the chain of edges ends at a last segment of its class. -/
private theorem exists_tailEnd {e : Fin C.size} (he : P.IsExit K U e)
    (a₀ : 0 < P.count (C.rot e)) :
    ∃ (v : Fin C.size) (a : 0 < P.count v), P.exitSetoid K U (C.rot e) v ∧
      Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
        ⟨C.rot e, ⟨0, a₀⟩⟩ ⟨v, ⟨0, a⟩⟩ ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
        (cutEquiv P (.seg ⟨C.rot e, 0⟩)) = cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).glue
        (cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩)) = cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩) := by
  classical
  set W := P.frontierRegions K U
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  set R := fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x)
  have hW := h.tailDart_mem he
  have hd : X.glue (cutEquiv P (.seg (⟨C.rot e, 0⟩ : Place P.count))) =
      cutEquiv P (.seg (⟨C.rot e, 0⟩ : Place P.count)) :=
    (glue_unglue _ _).trans (if_pos hW)
  have hf : ∀ v, X.flip (cutEquiv P (.seg (⟨v, 0⟩ : Place P.count))) =
      cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩) := fun v => by
    refine (cut_flip P _).trans (congrArg _ (congrArg CutDart.seg (Place.ext_val rfl ?_)))
    simp [P.count_flip]
  obtain ⟨x, ⟨v, a, hv, hR, rfl⟩, hxe⟩ := exists_apply_eq_chainEnd X.flip_flip X.flip_ne
    X.glue_glue hd
    (P := fun u => ∃ v, ∃ a : 0 < P.count v, P.exitSetoid K U (C.rot e) v ∧
      Relation.EqvGen R ⟨C.rot e, ⟨0, a₀⟩⟩ ⟨v, ⟨0, a⟩⟩ ∧
        u = cutEquiv P (.seg ⟨v, 0⟩))
    ⟨C.rot e, a₀, Setoid.refl' _ _, Relation.EqvGen.refl _, rfl⟩ (by
      rintro _ ⟨v, a, hv, hR, rfl⟩ hne
      rw [hf] at hne ⊢
      by_cases hvW : cutEquiv P (.seg (⟨C.flip v, Fin.last _⟩ : Place P.count)) ∈ W
      · exact absurd ((glue_unglue _ _).trans (if_pos hvW)) hne
      rw [glue_unglue, if_neg hvW, cut_glue] at hne ⊢
      by_cases hk : C.kind (C.flip v) = .glued
      swap
      · exact absurd (by rw [cutGlue, if_neg hk]) hne
      have hwW : cutEquiv P (.seg (⟨C.glue (C.flip v), 0⟩ : Place P.count)) ∉ W := by
        intro hw
        have := (h.isUngluable_frontierRegions.glue_mem_iff _).2 hw
        rw [cut_glue, cutGlue, if_pos ((C.kind_glue _).trans hk)] at this
        refine hvW ?_
        have e' : (⟨C.glue (C.glue (C.flip v)),
            ⟨P.count (C.glue (C.flip v)) - 0, by simp [C.glue_glue, P.count_glue]⟩⟩ :
              Place P.count) = ⟨C.flip v, Fin.last _⟩ :=
          Place.ext_val (C.glue_glue _) (by simp [P.count_glue])
        exact e' ▸ this
      have hstep : P.exitSetoid K U (C.rot e) (C.glue (C.flip v)) :=
        Setoid.trans' _ hv (Setoid.symm' _ (Relation.EqvGen.rel _ _
          ⟨(C.kind_glue _).trans hk, hwW, by rw [C.glue_glue, C.flip_flip]⟩))
      obtain ⟨-, -, a', hl'⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inl hstep⟩
      obtain ⟨-, -, _, hl⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inl hv⟩
      refine ⟨C.glue (C.flip v), a', hstep, ?_, ?_⟩
      · have hp : (⟨C.glue (C.flip v), ⟨0, a'⟩⟩ : Point P.count) =
            P.gluePoint (P.flipPoint ⟨v, ⟨0, a⟩⟩) := by
          refine Point.ext_val (by simp) ?_
          rw [P.val_gluePoint (by simpa using hk), val_flipPoint]
          simp [P.count_flip]
        exact Relation.EqvGen.trans _ _ _ hR (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ ⟨hl.1, (h.flip _).2 hl.1, Or.inl rfl⟩)
          (Relation.EqvGen.rel _ _ ⟨(h.flip _).2 hl.1, hl'.1, Or.inr hp⟩))
      · rw [cutGlue, if_pos hk]
        refine congrArg _ (congrArg CutDart.seg (Place.ext_val rfl ?_))
        simp [P.count_flip])
  have hmate : X.boundaryMate (cutEquiv P (.seg (⟨C.rot e, 0⟩ : Place P.count))) =
      cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩) := (hxe.symm.trans (hf v) :)
  have hfix : X.glue (cutEquiv P (.seg (⟨C.flip v, Fin.last _⟩ : Place P.count))) =
      cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩) := by
    rw [← hmate]
    exact apply_chainEnd X.flip_flip X.flip_ne X.glue_glue hd
  exact ⟨v, a, hv, hR, hmate, hfix⟩

/-- A free mate of the tail side is a lake at a mark. -/
private theorem exists_lake_of_tailEnd {e : Fin C.size} (he : P.IsExit K U e)
    (a₀ : 0 < P.count (C.rot e)) {v : Fin C.size} {a : 0 < P.count v}
    (hv : P.exitSetoid K U (C.rot e) v)
    (hR : Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
      ⟨C.rot e, ⟨0, a₀⟩⟩ ⟨v, ⟨0, a⟩⟩)
    (hmate : ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
      (cutEquiv P (.seg ⟨C.rot e, 0⟩)) = cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩))
    (hfix : ((C.cut P).unglue h.isUngluable_frontierRegions).glue
      (cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩)) = cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩))
    (hvW : cutEquiv P (.seg (⟨C.flip v, Fin.last _⟩ : Place P.count)) ∉ P.frontierRegions K U) :
    ∃ q : Point P.count, C.kind q.1 = .lake ∧ U q ∧ P.IsRim U q ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
        (cutEquiv P (.seg ⟨C.rot e, 0⟩)) =
          cutEquiv P (.seg (if s q = b then ⟨q.1, 0⟩ else q.place)) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).mark
        (cutEquiv P (.seg ⟨C.rot e, 0⟩)) = true := by
  classical
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  have hW := h.tailDart_mem he
  obtain ⟨-, k₂, _, hl⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inl hv⟩
  have hk : C.kind (C.flip v) = .lake := by
    cases hk : C.kind (C.flip v) with
    | lake => rfl
    | cap => exact absurd hk k₂
    | glued =>
      exfalso
      rw [glue_unglue, if_neg hvW, cut_glue] at hfix
      exact (P.cutGlue_ne_iff (.seg (⟨C.flip v, Fin.last _⟩ : Place P.count))).2 hk
        ((cutEquiv P).injective hfix)
  have hU := (h.flip (⟨v, ⟨0, a⟩⟩ : Point P.count)).2 hl.1
  refine ⟨P.flipPoint ⟨v, ⟨0, a⟩⟩, by simpa using hk, hU, ?_, ?_, ?_⟩
  · refine ⟨⟨_, Setoid.refl' _ _, hU⟩, P.gluePoint ⟨C.rot e, ⟨0, a₀⟩⟩, ?_, he.2.2.2.2⟩
    refine Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ _))
      (Setoid.trans' _ (Setoid.symm' _ ?_) (circleSetoid_right _ _ _))
    exact Setoid.eqvGen_le (s := circleSetoid P.flipPoint P.gluePoint)
      (fun x y hxy => by
        rcases hxy.2.2 with rfl | rfl
        exacts [circleSetoid_left _ _ _, circleSetoid_right _ _ _]) hR
  · rw [if_neg (by rw [hs.flip, hl.2]; cases b <;> decide)]
    refine hmate.trans
      (congrArg _ (congrArg CutDart.seg (Place.ext_val (by simp [Point.place]) ?_)))
    simp only [Point.place, Fin.val_succ, Fin.val_last, val_flipPoint, P.count_flip]
    omega
  · refine (mark_unglue _ _).2 (Or.inr ⟨_, cutEquiv P (.seg ⟨C.flip v, Fin.last _⟩),
      Setoid.refl' _ _, ?_, hW, hvW, by rw [cut_kind]; exact hk⟩)
    rw [← hmate]
    exact circleSetoid_boundaryMate (C := X) _

/-- **The mate across from the tail side of a quad**: the side of another one, or a lake. -/
theorem exists_mate_tail {e : Fin C.size} (he : P.IsExit K U e)
    (a₀ : 0 < P.count (C.rot e)) :
    (∃ e', P.IsExit K U e' ∧ ∃ a : 0 < P.count (C.rot e'),
        ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
          (cutEquiv P (.seg ⟨C.rot e, 0⟩)) =
            cutEquiv P (.seg ⟨C.flip (C.rot (C.next e')), Fin.last _⟩) ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).mark
          (cutEquiv P (.seg ⟨C.rot e, 0⟩)) = false ∧
        Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
          ⟨C.rot e, ⟨0, a₀⟩⟩ (P.arc ⟨C.rot e', ⟨0, a⟩⟩)) ∨
      ∃ q : Point P.count, C.kind q.1 = .lake ∧ U q ∧ P.IsRim U q ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate
          (cutEquiv P (.seg ⟨C.rot e, 0⟩)) =
            cutEquiv P (.seg (if s q = b then ⟨q.1, 0⟩ else q.place)) ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).mark
          (cutEquiv P (.seg ⟨C.rot e, 0⟩)) = true := by
  classical
  obtain ⟨v, a, hv, hR, hmate, hfix⟩ := h.exists_tailEnd hG hs he a₀
  obtain ⟨-, -, _, hl⟩ := h.exitVertical_spec hG hs ⟨e, he, Or.inl hv⟩
  set W := P.frontierRegions K U
  have hW := h.tailDart_mem he
  by_cases hvW : cutEquiv P (.seg (⟨C.flip v, Fin.last _⟩ : Place P.count)) ∈ W
  · have hk : C.kind (C.flip v) = .glued := by
      simpa [cut_kind, cutKind] using h.isUngluable_frontierRegions.kind _ hvW
    rcases mem_frontierRegions.1 hvW with hq | hq
    · obtain ⟨e', he', rfl⟩ := h.exists_exit_of_quad_last a hq
      refine Or.inl ⟨e', he', h.count_rot_pos he'.1, hmate,
        h.mark_unglue_pair hW hvW hmate ?_, ?_⟩
      · show C.mark (C.rot e) = false
        have hg : C.kind (C.rot e) = .glued := by rw [kind_rot]; exact he.2.1
        exact Bool.eq_false_iff.2 fun hm => by simp [(hG.marksOnSeams _ hm).1] at hg
      · refine Relation.EqvGen.trans _ _ _ hR (Relation.EqvGen.rel _ _
          ⟨hl.1, (h.arc _).2 (h.isLowerPoint_endPoint he'.1 _).1, Or.inl ?_⟩)
        rw [h.arc_endPoint he'.1]
    · exfalso
      rw [cutGlue, if_pos hk] at hq
      have hq' : P.IsEndQuadDart K U (.seg (⟨C.glue (C.flip v), 0⟩ : Place P.count)) := by
        convert hq using 2
        exact Place.ext_val rfl (by simp [P.count_flip])
      obtain ⟨e', he', hv'⟩ := h.exists_exit_of_quad
        (v := C.glue (C.flip v)) (by rwa [P.count_glue, P.count_flip]) hq'
      refine he'.2.2.2.2 ?_
      have hp : P.gluePoint ⟨C.rot e', ⟨0, h.count_rot_pos he'.1⟩⟩ =
          P.flipPoint ⟨v, ⟨0, a⟩⟩ := by
        have hk' : C.kind (C.rot e') = .glued := by rw [kind_rot]; exact he'.2.1
        refine Point.ext_val ?_ ?_
        · rw [fst_gluePoint, fst_flipPoint]
          show C.glue (C.rot e') = C.flip v
          rw [← hv', C.glue_glue]
        · rw [P.val_gluePoint hk', val_flipPoint]
          show P.count (C.rot e') - 1 - 0 = P.count v - 1 - 0
          rw [← hv', P.count_glue, P.count_flip]
      rw [hp, h.flip]
      exact hl.1
  · exact Or.inr (h.exists_lake_of_tailEnd hG hs he a₀ hv hR hmate hfix hvW)

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
