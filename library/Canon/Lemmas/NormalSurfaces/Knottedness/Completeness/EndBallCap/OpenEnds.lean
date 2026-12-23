/-
The quads at the ends of the chain of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Euler
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# The open sides of the quads

A rising segment of a quad is at an end of the chain when the region across it is an old lake. As
the bridges are steady its end is then joined to no other. So the ends joined to quads with a lake
beside them are those of the open sides of the first and of the last quad, and a closed chain has
none.

## Main definitions

* `PatternedComplex.Pattern.IsTailEnd`, `IsHeadEnd`: the exits whose quads have an open side.

## Main results

* `IsEndBall.exists_end_of_exitVertical`: the ends at old lakes.
* `IsEndBall.isTailEnd_iff`, `IsEndBall.isHeadEnd_iff`: the open sides are at the ends of a chain.
* `IsEndBall.card_tailEnd`, `IsEndBall.card_headEnd`: one each, none when the chain is closed.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (K : Finset (Fin C.size))
  (U : Point P.count → Prop)

/-- An exit whose quad has an old lake across the segment rising from its tail. -/
def IsTailEnd (e : Fin C.size) : Prop :=
  P.IsExit K U e ∧ C.kind (C.flip (C.rot e)) = .lake

/-- An exit whose quad has an old lake across the segment rising from its head. -/
def IsHeadEnd (e : Fin C.size) : Prop :=
  P.IsExit K U e ∧ C.kind (C.rot (C.next e)) = .lake

variable {P K U} {s : Point P.count → Bool} {b : Bool}

/-- The head of a list, or what follows another member. -/
private theorem head_or_follows {α : Type*} : ∀ {l : List α} {x : α}, x ∈ l →
    x ∈ l.head? ∨ ∃ p ∈ l.zip l.tail, p.2 = x
  | [], _, hx => absurd hx List.not_mem_nil
  | [_], _, hx => Or.inl (by simp [List.mem_singleton.1 hx])
  | y :: z :: l, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl rfl
    refine Or.inr ?_
    rcases head_or_follows hx with h | ⟨p, hp, hpx⟩
    · exact ⟨(y, z), by simp, Option.some.inj h⟩
    · exact ⟨p, List.mem_cons_of_mem _ hp, hpx⟩

/-- The last of a list, or what another member follows. -/
private theorem last_or_followed {α : Type*} : ∀ {l : List α} {x : α}, x ∈ l →
    x ∈ l.getLast? ∨ ∃ p ∈ l.zip l.tail, p.1 = x
  | [], _, hx => absurd hx List.not_mem_nil
  | [_], _, hx => Or.inl (by simp [List.mem_singleton.1 hx])
  | y :: z :: l, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr ⟨(x, z), by simp, rfl⟩
    rcases last_or_followed hx with h | ⟨p, hp, hpx⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpx⟩

/-- A lowest segment among the quads is the rim or the segment rising at the tail. -/
theorem exists_exit_of_seg_zero {v : Fin C.size}
    (hv : P.IsEndQuadDart K U (.seg ⟨v, 0⟩)) :
    ∃ e, P.IsExit K U e ∧ (v = C.flip e ∨ v = C.rot e) := by
  obtain ⟨e, he, a, hv | hv | hv | hv⟩ := hv
  · exact ⟨e, he, Or.inl (congrArg Sigma.fst (CutDart.seg.inj hv))⟩
  · exact ⟨e, he, Or.inr (congrArg Sigma.fst (CutDart.seg.inj hv))⟩
  · cases hv
  · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj hv)
    simp [Point.place] at this

namespace IsEndBall

variable (h : P.IsEndBall s K b U)
include h

/-- The segment rising from the head of an exit, seen from its quad. -/
theorem seg_arc_place_eq {e : Fin C.size} (he : e ∈ K) (a : 0 < P.count (C.rot e)) :
    CutDart.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place =
      P.cutFlip (.seg ⟨C.rot (C.next e), 0⟩) := by
  obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he a
  refine congrArg CutDart.seg (Place.ext_val h₁ ?_)
  simp only [Point.place, Fin.val_succ, Fin.val_zero, Nat.sub_zero]
  rw [P.count_flip] at h₂
  exact h₂

/-- **An end joined to a quad that has a lake beside it** is that of an open side. -/
theorem exists_end_of_exitVertical (hS : C.HasSteadyBridges) {t : Fin C.size}
    (ht : P.IsExitVertical K U t)
    (hk : C.kind t = .lake ∨ C.kind (C.flip t) = .lake) :
    (∃ e, P.IsTailEnd K U e ∧ t = C.rot e) ∨
      ∃ e, P.IsHeadEnd K U e ∧ t = C.rot (C.next e) := by
  let I : Fin C.size → Prop := fun x => C.kind x ≠ .lake ∧ C.kind (C.flip x) ≠ .lake
  have hI : ∀ x y, P.exitSetoid K U x y → (I x ↔ I y) := fun x y hxy => by
    induction hxy with
    | rel x y hxy =>
      obtain ⟨hx, -, rfl⟩ := hxy
      simp [I, hS x hx, C.flip_flip, C.kind_glue, hx]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hone : ∀ {r : Fin C.size}, (∀ x, C.kind x = .glued →
      cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U → x ≠ r ∧ C.flip (C.glue x) ≠ r) →
      ∀ y, P.exitSetoid K U r y → y = r := by
    intro r hr y hy
    suffices key : ∀ x z, P.exitSetoid K U x z → (x = r ↔ z = r) from (key r y hy).1 rfl
    intro x z hxz
    induction hxz with
    | rel x z hxz =>
      obtain ⟨hx, hW, rfl⟩ := hxz
      exact iff_of_false (hr x hx hW).1 (hr x hx hW).2
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hnI : ¬ I t := fun hI' => hk.elim hI'.1 hI'.2
  obtain ⟨e, he, het | het⟩ := ht
  · have hg : C.kind (C.rot e) = .glued := (kind_rot e).trans he.2.1
    have hr : C.kind (C.flip (C.rot e)) = .lake := by
      by_contra hn
      exact hnI ((hI _ _ het).1 ⟨by simp [hg], hn⟩)
    refine Or.inl ⟨e, ⟨he, hr⟩, hone (fun x hx hW => ⟨?_, ?_⟩) t het⟩
    · rintro rfl
      exact hW (mem_frontierRegions.2
        (Or.inl ⟨e, he, h.count_rot_pos he.1, Or.inr (Or.inl rfl)⟩))
    · intro e'
      rw [← e', C.flip_flip, C.kind_glue, hx] at hr
      cases hr
  · have hg : C.kind (C.flip (C.rot (C.next e))) = .glued := by
      rw [← C.kind_next (C.flip (C.rot (C.next e))), ← next_apply]
      refine Eq.trans ?_ he.2.1
      congr 1
      simp [next_apply, C.flip_flip, C.rot_rot_rot]
    have hr : C.kind (C.rot (C.next e)) = .lake := by
      by_contra hn
      exact hnI ((hI _ _ het).1 ⟨hn, by rw [hg]; decide⟩)
    refine Or.inr ⟨e, ⟨he, hr⟩, hone (fun x hx hW => ⟨?_, ?_⟩) t het⟩
    · rintro rfl
      rw [hr] at hx
      cases hx
    · intro e'
      refine hW (mem_frontierRegions.2 (Or.inr ⟨e, he, h.count_rot_pos he.1,
        Or.inr (Or.inr (Or.inr ?_))⟩))
      rw [h.seg_arc_place_eq he.1, cutGlue, if_pos (show C.kind x = .glued from hx), cutFlip]
      refine congrArg CutDart.seg (Place.ext_val ?_ ?_)
      · show C.glue x = C.flip (C.rot (C.next e))
        rw [← e', C.flip_flip]
      · show P.count x - 0 = P.count (C.rot (C.next e)) - 0
        rw [← e', P.count_flip, P.count_glue]

/-- Across an open side is an old lake. -/
theorem boundaryMate_tailEnd {e : Fin C.size} (he : P.IsTailEnd K U e)
    (a : 0 < P.count (C.rot e)) :
    h.opened.boundaryMate (cutEquiv P (.seg ⟨C.rot e, 0⟩)) =
      cutEquiv P (.seg (P.flipPoint ⟨C.rot e, ⟨0, a⟩⟩).place) := by
  have hW : cutEquiv P (.seg ⟨C.rot e, 0⟩) ∈ P.frontierRegions K U :=
    mem_frontierRegions.2 (Or.inl ⟨e, he.1, a, Or.inr (Or.inl rfl)⟩)
  have hf : h.opened.flip (cutEquiv P (.seg ⟨C.rot e, 0⟩)) =
      cutEquiv P (.seg (P.flipPoint ⟨C.rot e, ⟨0, a⟩⟩).place) := by
    refine (cut_flip P _).trans (congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val ?_ ?_))
    · exact (P.fst_flipPoint ⟨C.rot e, ⟨0, a⟩⟩).symm
    · simp only [Point.place, Fin.val_succ, val_flipPoint, Fin.val_zero]
      omega
  rw [← hf]
  refine boundaryMate_eq_flip (by rw [kind_unglue_of_mem _ hW]; decide) ?_
  rw [hf]
  have hk : (C.cut P).kind (cutEquiv P (.seg (P.flipPoint ⟨C.rot e, ⟨0, a⟩⟩).place)) = .lake := by
    rw [cut_kind]
    show C.kind (P.flipPoint _).1 = _
    rw [fst_flipPoint]
    exact he.2
  rw [kind_unglue_of_not_mem _ (h.isUngluable_frontierRegions.not_mem (by rw [hk]; decide)), hk]
  decide

/-- Across the open side at a head is an old lake. -/
theorem boundaryMate_headEnd {e : Fin C.size} (he : P.IsHeadEnd K U e)
    (a : 0 < P.count (C.rot e)) :
    h.opened.boundaryMate (cutEquiv P (.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place)) =
      cutEquiv P (.seg ⟨C.rot (C.next e), 0⟩) := by
  have hW : cutEquiv P (.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place) ∈ P.frontierRegions K U :=
    mem_frontierRegions.2 (Or.inl ⟨e, he.1, a, Or.inr (Or.inr (Or.inr rfl))⟩)
  have hf : h.opened.flip (cutEquiv P (.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place)) =
      cutEquiv P (.seg ⟨C.rot (C.next e), 0⟩) := by
    refine (cut_flip P _).trans (congrArg _ ?_)
    rw [h.seg_arc_place_eq he.1.1, cutFlip_cutFlip]
  rw [← hf]
  refine boundaryMate_eq_flip (by rw [kind_unglue_of_mem _ hW]; decide) ?_
  rw [hf]
  have hk : (C.cut P).kind (cutEquiv P (.seg ⟨C.rot (C.next e), 0⟩)) = .lake :=
    (cut_kind P _).trans he.2
  rw [kind_unglue_of_not_mem _ (h.isUngluable_frontierRegions.not_mem (by rw [hk]; decide)), hk]
  decide

variable (hG : C.IsGoodStage)
include hG

/-- A rising segment of a quad is marked exactly where an old lake is across it. -/
theorem mark_rising_iff {e : Fin C.size} (he : P.IsExit K U e) (a : 0 < P.count (C.rot e)) :
    (h.opened.mark (cutEquiv P (.seg ⟨C.rot e, 0⟩)) = true ↔ P.IsTailEnd K U e) ∧
      (h.opened.mark (cutEquiv P (.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place)) = true ↔
        P.IsHeadEnd K U e) := by
  have key : ∀ x, P.IsEndQuadDart K U (.seg x) →
      (h.opened.mark (cutEquiv P (.seg x)) = true ↔ C.kind (C.flip x.1) = .lake) := by
    intro x hx
    have hg : C.kind x.1 = .glued := h.cutKind_of_isEndQuadDart hx
    have hm : C.mark x.1 = false := Bool.eq_false_iff.2 fun e' => by
      rw [(hG.marksOnSeams _ e').1] at hg
      cases hg
    rw [mark_unglue, h.isUngluable_frontierRegions.isUnglueMarked_iff (hG.steady.cut P),
      cut_mark, cut_kind, cut_flip, cut_kind]
    simp [mem_frontierRegions.2 (Or.inl hx), cutMark, cutKind, cutFlip, hm, hg]
  refine ⟨?_, ?_⟩
  · exact (key _ ⟨e, he, a, Or.inr (Or.inl rfl)⟩).trans
      ⟨fun hk => ⟨he, hk⟩, fun hk => hk.2⟩
  · refine (key _ ⟨e, he, a, Or.inr (Or.inr (Or.inr rfl))⟩).trans ?_
    show C.kind (C.flip (P.arc _).1) = _ ↔ _
    rw [(h.arc_endPoint_spec he.1 a).1, C.flip_flip]
    exact ⟨fun hk => ⟨he, hk⟩, fun hk => hk.2⟩

variable {out : List (Fin (C.cut P).size)} {closed : Bool}
  (hch : h.opened.IsOuterChain out closed)
  (hout : ∀ o, o ∈ out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩))
include hch hout

/-- **An open side at a tail** is at the first quad of an open chain. -/
theorem isTailEnd_iff (e : Fin C.size) : P.IsTailEnd K U e ↔
    closed = false ∧ cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ out.head? := by
  have hnext : ∀ e, P.IsExit K U e → h.opened.next (cutEquiv P (.seg ⟨C.flip e, 0⟩)) =
      cutEquiv P (.seg ⟨C.rot e, 0⟩) := fun e he => by
    rw [h.unglue_next, (h.cutNext_quad he.1 (h.count_rot_pos he.1)).1]
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? := ⟨_, List.getLast?_eq_some_getLast hch.ne_nil⟩
  constructor
  · intro he
    have hm := (h.mark_rising_iff hG he.1 (h.count_rot_pos he.1.1)).1.2 he
    rw [← hnext e he.1] at hm
    rcases head_or_follows ((hout _).2 ⟨e, he.1, rfl⟩) with hh | ⟨p, hp, hpe⟩
    · refine ⟨?_, hh⟩
      cases closed
      · rfl
      · have := hch.ends _ hh z hz
        simp only [↓reduceIte] at this
        rw [hm] at this
        exact absurd this.1 (by decide)
    · have := (hch.follows p hp).1
      rw [hpe, hm] at this
      cases this
  · rintro ⟨rfl, hh⟩
    obtain ⟨e', he', hee⟩ := (hout _).1 (List.mem_of_mem_head? hh)
    obtain rfl : e = e' := C.flip.injective
      (congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective hee)))
    refine (h.mark_rising_iff hG he' (h.count_rot_pos he'.1)).1.1 ?_
    rw [← hnext e he']
    have := hch.ends _ hh z hz
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    exact this.1

/-- **An open side at a head** is at the last quad of an open chain. -/
theorem isHeadEnd_iff (e : Fin C.size) : P.IsHeadEnd K U e ↔
    closed = false ∧ cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ out.getLast? := by
  have hnext : ∀ e, (he : P.IsExit K U e) →
      h.opened.next (h.opened.next (h.opened.next (cutEquiv P (.seg ⟨C.flip e, 0⟩)))) =
        cutEquiv P (.seg (P.arc ⟨C.rot e, ⟨0, h.count_rot_pos he.1⟩⟩).place) := fun e he => by
    obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 (h.count_rot_pos he.1)
    rw [h.unglue_next, q₁, h.unglue_next, q₂, h.unglue_next, q₃]
  obtain ⟨a, ha⟩ : ∃ a, a ∈ out.head? := ⟨_, List.head?_eq_some_head hch.ne_nil⟩
  constructor
  · intro he
    have hm := (h.mark_rising_iff hG he.1 (h.count_rot_pos he.1.1)).2.2 he
    rw [← hnext e he.1] at hm
    rcases last_or_followed ((hout _).2 ⟨e, he.1, rfl⟩) with hh | ⟨p, hp, hpe⟩
    · refine ⟨?_, hh⟩
      cases closed
      · rfl
      · obtain ⟨e₁, e₂⟩ := by simpa only [↓reduceIte] using hch.ends a ha _ hh
        have := mark_boundaryMate (C := h.opened)
          (h.opened.next (h.opened.next (h.opened.next (cutEquiv P (.seg ⟨C.flip e, 0⟩)))))
        rw [e₂, e₁, hm] at this
        cases this
    · obtain ⟨e₁, e₂⟩ := hch.follows p hp
      have := mark_boundaryMate (C := h.opened)
        (h.opened.next (h.opened.next (h.opened.next p.1)))
      rw [e₂, e₁, hpe, hm] at this
      cases this
  · rintro ⟨rfl, hh⟩
    obtain ⟨e', he', hee⟩ := (hout _).1 (List.mem_of_mem_getLast? hh)
    obtain rfl : e = e' := C.flip.injective
      (congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective hee)))
    refine (h.mark_rising_iff hG he' (h.count_rot_pos he'.1)).2.1 ?_
    rw [← hnext e he']
    have := hch.ends a ha _ hh
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    exact this.2

/-- **One open side at a tail**, none when the chain is closed. -/
theorem card_tailEnd :
    Nat.card {e // P.IsTailEnd K U e} = if closed then 0 else 1 := by
  simp only [h.isTailEnd_iff hG hch hout]
  cases closed
  · obtain ⟨a, ha⟩ : ∃ a, a ∈ out.head? := ⟨_, List.head?_eq_some_head hch.ne_nil⟩
    obtain ⟨e, -, rfl⟩ := (hout a).1 (List.mem_of_mem_head? ha)
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨⟨e, rfl, ha⟩⟩⟩
    refine Subtype.ext (C.flip.injective ?_)
    exact congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective
      (Option.mem_unique x.2.2 y.2.2)))
  · have : IsEmpty {e : Fin C.size // (true : Bool) = false ∧
        cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ out.head?} := ⟨fun x => nomatch x.2.1⟩
    exact Nat.card_of_isEmpty

/-- **One open side at a head**, none when the chain is closed. -/
theorem card_headEnd :
    Nat.card {e // P.IsHeadEnd K U e} = if closed then 0 else 1 := by
  simp only [h.isHeadEnd_iff hG hch hout]
  cases closed
  · obtain ⟨a, ha⟩ : ∃ a, a ∈ out.getLast? := ⟨_, List.getLast?_eq_some_getLast hch.ne_nil⟩
    obtain ⟨e, -, rfl⟩ := (hout a).1 (List.mem_of_mem_getLast? ha)
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨⟨e, rfl, ha⟩⟩⟩
    refine Subtype.ext (C.flip.injective ?_)
    exact congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective
      (Option.mem_unique x.2.2 y.2.2)))
  · have : IsEmpty {e : Fin C.size // (true : Bool) = false ∧
        cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ out.getLast?} := ⟨fun x => nomatch x.2.1⟩
    exact Nat.card_of_isEmpty

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
