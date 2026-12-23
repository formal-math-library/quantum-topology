/-
Colourings of mirrored patterns carried back.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Mirror
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeNull

/-!
# Colours of mirrors

The gaps between mirrored arcs stand for those between their copies: a colouring of a mirrored
pattern that keeps away from the ends of all edges of the unglued regions gives one of the first
pattern, and segments of the two patterns correspond on the side.

## Main definitions

* `PatternedComplex.Pattern.IsMirrorable.sideLift`: a gap of the first pattern seen on the lakes
  of the mirror.

## Main results

* `PatternedComplex.Pattern.IsMirrorable.isColouring_of_mirror`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsMirrorable

open Equiv Function StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)} {hW : C.IsUngluable W}
  {T : (C.unglue hW).Pattern} (h : T.IsMirrorable)
include h

omit h in
/-- The numbers grow. -/
theorem count_le_mirrorCount (d : Fin C.size) : T.count d ≤ T.mirrorCount d :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- An edge and the other side of its partner have one mirrored number. -/
theorem mirrorCount_glue_flip (d : Fin C.size) :
    T.mirrorCount (C.flip (C.glue d)) = T.mirrorCount d := by
  rw [T.mirrorCount_flip, h.mirrorCount_glue]

/-- Gaps on an unglued edge are segments with those on the edge beside the lake. -/
theorem gapSetoid_copy {d : Fin C.size} (hd : d ∈ W) (i : Fin (T.mirrorCount d + 1)) :
    h.mirror.gapSetoid ⟨d, i⟩
      ⟨C.flip (C.glue d), ⟨i.1, i.2.trans_eq
        (congrArg (· + 1) (h.mirrorCount_glue_flip d).symm)⟩⟩ := by
  have hne : C.glue d ≠ d := (C.glue_ne_iff d).2 (hW.kind d hd)
  refine Setoid.trans' _ (Relation.EqvGen.rel _
    (h.mirror.reverseGap C.glue h.mirror.count_glue ⟨d, i⟩) (Or.inr ⟨hne, rfl⟩))
    (Relation.EqvGen.rel _ _ (Or.inl (Place.ext_val rfl ?_)))
  show i.1 = T.mirrorCount (C.glue d) - (T.mirrorCount d - i.1)
  have := i.2
  have := h.mirrorCount_glue d
  omega

open Classical in
/-- A gap of the first pattern seen on the lakes of the mirror. -/
noncomputable def sideLift (x : Place T.count) : Place T.mirrorCount :=
  if x.1 ∈ W then ⟨C.flip (C.glue x.1), ⟨x.2.1, lt_of_lt_of_le x.2.2 (Nat.succ_le_succ
    ((count_le_mirrorCount (T := T) x.1).trans (h.mirrorCount_glue_flip x.1).ge))⟩⟩
  else T.mirrorPlace x

/-- On an unglued edge the lift lies across the gluing. -/
theorem sideLift_of_mem {x : Place T.count} (hx : x.1 ∈ W) :
    (h.sideLift x).1 = C.flip (C.glue x.1) ∧ (h.sideLift x).2.1 = x.2.1 := by
  rw [sideLift, if_pos hx]
  exact ⟨rfl, rfl⟩

/-- Elsewhere the lift is the gap. -/
theorem sideLift_of_notMem {x : Place T.count} (hx : x.1 ∉ W) : h.sideLift x = T.mirrorPlace x :=
  if_neg hx

/-- The lift is in one segment with the gap. -/
theorem gapSetoid_sideLift (x : Place T.count) :
    h.mirror.gapSetoid (T.mirrorPlace x) (h.sideLift x) := by
  rw [sideLift]
  split_ifs with hx
  · exact h.gapSetoid_copy hx ⟨x.2.1, (T.mirrorPlace x).2.2⟩
  · exact Setoid.refl' _ _

open Classical in
/-- A gap of the mirror seen in the first pattern. -/
noncomputable def pullPlace (z : Place T.mirrorCount) : Place T.count :=
  if e : T.mirrorCount z.1 = T.count z.1 then ⟨z.1, ⟨z.2.1, e ▸ z.2.2⟩⟩
  else if hz : z.1 ∈ W then ⟨C.glue z.1, ⟨T.mirrorCount z.1 - z.2.1, by
    have hn : T.count z.1 = 0 := by_contra fun hne => e (h.mirrorCount_of_count hne)
    have hc : T.mirrorCount z.1 = T.count (C.glue z.1) := by
      refine (h.mirrorCount_of_mem hz).trans ?_
      simp only [hn, Nat.zero_add]
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans hc.le) (Nat.lt_succ_self _)⟩⟩
  else ⟨C.glue (C.flip z.1), ⟨z.2.1, by
    have hn : T.count z.1 = 0 := by_contra fun hne => e (h.mirrorCount_of_count hne)
    by_cases hf : C.flip z.1 ∈ W
    · refine lt_of_lt_of_eq z.2.2 (congrArg (· + 1) ?_)
      unfold Pattern.mirrorCount
      simp only [if_neg hz, if_pos hf, hn, Nat.zero_add]
    · refine absurd ?_ e
      unfold Pattern.mirrorCount
      simp only [if_neg hz, if_neg hf, Nat.add_zero]⟩⟩

/-- On an edge that keeps its number the gaps are kept. -/
theorem pullPlace_of_eq {z : Place T.mirrorCount} (e : T.mirrorCount z.1 = T.count z.1) :
    (h.pullPlace z).1 = z.1 ∧ (h.pullPlace z).2.1 = z.2.1 := by
  rw [pullPlace, dif_pos e]
  exact ⟨rfl, rfl⟩

/-- On a mirrored edge the gaps come from across the gluing. -/
theorem pullPlace_of_mem {z : Place T.mirrorCount} (e : T.mirrorCount z.1 ≠ T.count z.1)
    (hz : z.1 ∈ W) :
    (h.pullPlace z).1 = C.glue z.1 ∧ (h.pullPlace z).2.1 = T.mirrorCount z.1 - z.2.1 := by
  rw [pullPlace, dif_neg e, dif_pos hz]
  exact ⟨rfl, rfl⟩

/-- On an edge with copies the gaps are those of the mirrored one. -/
theorem pullPlace_of_notMem {z : Place T.mirrorCount} (e : T.mirrorCount z.1 ≠ T.count z.1)
    (hz : z.1 ∉ W) :
    (h.pullPlace z).1 = C.glue (C.flip z.1) ∧ (h.pullPlace z).2.1 = z.2.1 := by
  rw [pullPlace, dif_neg e, dif_neg hz]
  exact ⟨rfl, rfl⟩

/-- An edge that changes its number receives mirrored arcs or copies. -/
theorem changed_iff (d : Fin C.size) :
    T.mirrorCount d ≠ T.count d →
      T.count d = 0 ∧ (d ∈ W ∧ C.flip d ∉ W ∨ d ∉ W ∧ C.flip d ∈ W ∧ C.kind d = .lake) := by
  intro e
  have hn : T.count d = 0 := by_contra fun hne => e (h.mirrorCount_of_count hne)
  refine ⟨hn, ?_⟩
  by_cases hd : d ∈ W
  · refine .inl ⟨hd, fun hf => ?_⟩
    have hg : T.count (C.glue d) ≠ 0 := fun hz => e <| by
      refine (h.mirrorCount_of_mem hd).trans ?_
      simp only [hz, Nat.add_zero]
    have := hW.kind _ hf
    have h₂ := (h.outer _ (hW.glue_mem _ hd) hg).2
    rw [C.glue_glue] at h₂
    rw [h₂] at this
    cases this
  · by_cases hf : C.flip d ∈ W
    · refine .inr ⟨hd, hf, (h.lake_of_copy hf fun hz => e ?_).2.1⟩
      unfold Pattern.mirrorCount
      simp only [if_neg hd, if_pos hf, hz, Nat.add_zero]
    · refine absurd ?_ e
      unfold Pattern.mirrorCount
      simp only [if_neg hd, if_neg hf, Nat.add_zero]

variable {col' : Place T.mirrorCount → Bool}

section Colour

variable (hc : h.mirror.IsColouring col')
  (hfalse : ∀ w ∈ W, col' ⟨w, 0⟩ = false ∧ col' ⟨w, Fin.last _⟩ = false)
include hc hfalse

/-- The ends of edges receiving arcs are off the side. -/
theorem col_changed {d : Fin C.size} (e : T.mirrorCount d ≠ T.count d) :
    col' ⟨d, 0⟩ = false ∧ col' ⟨d, Fin.last _⟩ = false := by
  rcases (h.changed_iff d e).2 with ⟨hd, -⟩ | ⟨-, hf, -⟩
  · exact hfalse d hd
  · have hs : ∀ i, col' ⟨C.flip d, i⟩ =
        col' (h.mirror.reverseGap C.flip h.mirror.count_flip ⟨C.flip d, i⟩) := fun i =>
      hc.segment _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
    refine ⟨?_, ?_⟩
    · refine Eq.trans ((congrArg col' ?_).trans (hs (Fin.last _)).symm) (hfalse _ hf).2
      exact Place.ext_val (C.flip_flip d).symm (Nat.sub_self _).symm
    · refine Eq.trans ((congrArg col' ?_).trans (hs 0).symm) (hfalse _ hf).1
      refine Place.ext_val (C.flip_flip d).symm ?_
      show T.mirrorCount d = T.mirrorCount (C.flip d) - 0
      rw [T.mirrorCount_flip, Nat.sub_zero]

/-- A step across an edge, seen in the two patterns. -/
theorem mirrorPlace_flip (x : Place T.count) :
    h.mirror.reverseGap C.flip h.mirror.count_flip (T.mirrorPlace x) =
        T.mirrorPlace (T.reverseGap (C.unglue hW).flip T.count_flip x) ∨
      col' (T.mirrorPlace x) = false ∧
        col' (T.mirrorPlace (T.reverseGap (C.unglue hW).flip T.count_flip x)) = false := by
  by_cases e : T.mirrorCount x.1 = T.count x.1
  · exact .inl (Place.ext_val rfl (congrArg (· - x.2.1) e))
  · obtain ⟨hn, -⟩ := h.changed_iff x.1 e
    have e' : T.mirrorCount (C.flip x.1) ≠ T.count (C.flip x.1) := fun he => e <|
      (T.mirrorCount_flip x.1).symm.trans (he.trans (T.count_flip x.1))
    have hx : x.2.1 = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_eq x.2.2 (congrArg (· + 1) hn))
    refine .inr ⟨?_, ?_⟩
    · exact (congrArg col' (Place.ext_val (x := T.mirrorPlace x) (y := ⟨x.1, 0⟩) rfl hx)).trans
        (h.col_changed hc hfalse e).1
    · refine (congrArg col' (Place.ext_val
        (x := T.mirrorPlace (T.reverseGap (C.unglue hW).flip T.count_flip x))
        (y := ⟨C.flip x.1, 0⟩) rfl ?_)).trans
        (h.col_changed hc hfalse e').1
      show T.count x.1 - x.2.1 = 0
      exact Nat.sub_eq_zero_of_le (hn.le.trans (Nat.zero_le _))

omit hc hfalse in
/-- A step across a gluing that stays, seen in the two patterns. -/
theorem mirrorPlace_glue {x : Place T.count} (hx : (C.unglue hW).glue x.1 ≠ x.1) :
    C.glue x.1 ≠ x.1 ∧ h.mirror.reverseGap C.glue h.mirror.count_glue (T.mirrorPlace x) =
      T.mirrorPlace (T.reverseGap (C.unglue hW).glue T.count_glue x) := by
  have hd : x.1 ∉ W := fun hd => hx (if_pos hd)
  have hg : (C.unglue hW).glue x.1 = C.glue x.1 := if_neg hd
  have hne : C.glue x.1 ≠ x.1 := fun e => hx (hg.trans e)
  exact ⟨hne, Place.ext_val hg.symm
    (congrArg (· - x.2.1) (h.mirrorCount_of_glued hd ((C.glue_ne_iff _).1 hne)))⟩

/-- Segments of the first pattern have one colour, and on the side are segments of the mirror. -/
theorem segment_forward {x y : Place T.count} (e : T.gapSetoid x y) :
    col' (T.mirrorPlace x) = col' (T.mirrorPlace y) ∧
      (col' (T.mirrorPlace x) = true →
        h.mirror.gapSetoid (T.mirrorPlace x) (T.mirrorPlace y)) := by
  induction e with
  | rel x y e =>
    rcases e with rfl | ⟨hne, rfl⟩
    · rcases h.mirrorPlace_flip hc hfalse x with e | ⟨e₁, e₂⟩
      · have hr : h.mirror.gapSetoid (T.mirrorPlace x)
            (T.mirrorPlace (T.reverseGap (C.unglue hW).flip T.count_flip x)) :=
          e ▸ Relation.EqvGen.rel _ _ (Or.inl rfl)
        exact ⟨hc.segment _ _ hr, fun _ => hr⟩
      · exact ⟨e₁.trans e₂.symm, fun ht => by rw [e₁] at ht; cases ht⟩
    · obtain ⟨hne', e⟩ := h.mirrorPlace_glue hne
      have hr : h.mirror.gapSetoid (T.mirrorPlace x)
          (T.mirrorPlace (T.reverseGap (C.unglue hW).glue T.count_glue x)) :=
        e ▸ Relation.EqvGen.rel _ _ (Or.inr ⟨hne', rfl⟩)
      exact ⟨hc.segment _ _ hr, fun _ => hr⟩
  | refl x => exact ⟨rfl, fun _ => Setoid.refl' _ _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun ht => Setoid.symm' _ (ih.2 (ih.1.trans ht))⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ht => Setoid.trans' _ (ih.2 ht) (ih'.2 (ih.1.symm.trans ht))⟩

/-- The gaps of the mirror on the side pull back to segments. -/
theorem segment_back {z z' : Place T.mirrorCount} (e : h.mirror.gapSetoid z z') :
    col' z = true → T.gapSetoid (h.pullPlace z) (h.pullPlace z') := by
  induction e with
  | rel z z' e =>
    intro ht
    rcases e with rfl | ⟨hne, rfl⟩
    · by_cases e : T.mirrorCount z.1 = T.count z.1
      · obtain ⟨a₁, a₂⟩ := h.pullPlace_of_eq e
        obtain ⟨b₁, b₂⟩ := h.pullPlace_of_eq
          (z := h.mirror.reverseGap C.flip h.mirror.count_flip z)
          ((T.mirrorCount_flip z.1).trans (e.trans (T.count_flip z.1).symm))
        refine Relation.EqvGen.rel _ _ (Or.inl (Place.ext_val (b₁.trans ?_) (b₂.trans ?_)))
        · exact (congrArg C.flip a₁).symm
        · show T.mirrorCount z.1 - z.2.1 = T.count (h.pullPlace z).1 - (h.pullPlace z).2.1
          have := congrArg T.count a₁
          omega
      · have e' : T.mirrorCount (C.flip z.1) ≠ T.count (C.flip z.1) := fun he => e <|
          (T.mirrorCount_flip z.1).symm.trans (he.trans (T.count_flip z.1))
        have hle : z.2.1 ≤ T.mirrorCount z.1 := Nat.le_of_lt_succ z.2.2
        refine (Eq.subst (motive := fun u => T.gapSetoid (h.pullPlace z) u) ?_ (Setoid.refl' _ _) :)
        rcases (h.changed_iff z.1 e).2 with ⟨hd, hf⟩ | ⟨hd, hf, -⟩
        · obtain ⟨a₁, a₂⟩ := h.pullPlace_of_mem e hd
          obtain ⟨b₁, b₂⟩ := h.pullPlace_of_notMem
            (z := h.mirror.reverseGap C.flip h.mirror.count_flip z) e' hf
          refine Place.ext_val (a₁.trans ((congrArg C.glue ?_).trans b₁.symm)) (a₂.trans b₂.symm)
          exact (C.flip_flip z.1).symm
        · obtain ⟨a₁, a₂⟩ := h.pullPlace_of_notMem e hd
          obtain ⟨b₁, b₂⟩ := h.pullPlace_of_mem
            (z := h.mirror.reverseGap C.flip h.mirror.count_flip z) e' hf
          refine Place.ext_val (a₁.trans b₁.symm) (a₂.trans (Eq.trans ?_ b₂.symm))
          show z.2.1 = T.mirrorCount (C.flip z.1) - (T.mirrorCount z.1 - z.2.1)
          have := T.mirrorCount_flip z.1
          omega
    · by_cases hd : z.1 ∈ W
      · have hle : z.2.1 ≤ T.mirrorCount z.1 := Nat.le_of_lt_succ z.2.2
        by_cases hz : T.mirrorCount z.1 = 0
        · exfalso
          have hz' : z = ⟨z.1, 0⟩ := Place.ext_val rfl (Nat.le_zero.1 (hle.trans hz.le))
          rw [hz', (hfalse z.1 hd).1] at ht
          cases ht
        have hm := h.mirrorCount_of_mem hd
        have hg := h.mirrorCount_glue z.1
        refine (Eq.subst (motive := fun u => T.gapSetoid (h.pullPlace z) u) ?_ (Setoid.refl' _ _) :)
        by_cases e : T.mirrorCount z.1 = T.count z.1
        · obtain ⟨a₁, a₂⟩ := h.pullPlace_of_eq e
          obtain ⟨b₁, b₂⟩ := h.pullPlace_of_mem
            (z := h.mirror.reverseGap C.glue h.mirror.count_glue z)
            (show T.mirrorCount (C.glue z.1) ≠ T.count (C.glue z.1) by omega) (hW.glue_mem _ hd)
          refine Place.ext_val (a₁.trans (Eq.trans ?_ b₁.symm)) (a₂.trans (Eq.trans ?_ b₂.symm))
          · exact (C.glue_glue z.1).symm
          · show z.2.1 = T.mirrorCount (C.glue z.1) - (T.mirrorCount z.1 - z.2.1)
            omega
        · obtain ⟨hn, -⟩ := h.changed_iff z.1 e
          obtain ⟨a₁, a₂⟩ := h.pullPlace_of_mem e hd
          obtain ⟨b₁, b₂⟩ := h.pullPlace_of_eq
            (z := h.mirror.reverseGap C.glue h.mirror.count_glue z)
            (show T.mirrorCount (C.glue z.1) = T.count (C.glue z.1) by omega)
          exact Place.ext_val (a₁.trans b₁.symm) (a₂.trans b₂.symm)
      · have hk : C.kind z.1 = .glued := (C.glue_ne_iff _).1 hne
        obtain ⟨a₁, a₂⟩ := h.pullPlace_of_eq (h.mirrorCount_of_glued hd hk)
        obtain ⟨b₁, b₂⟩ := h.pullPlace_of_eq
          (z := h.mirror.reverseGap C.glue h.mirror.count_glue z)
          (h.mirrorCount_of_glued (fun e => hd ((hW.glue_mem_iff _).1 e))
            ((C.kind_glue _).trans hk))
        have hg' : (C.unglue hW).glue (h.pullPlace z).1 = C.glue z.1 :=
          (congrArg (C.unglue hW).glue a₁).trans (if_neg hd)
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨fun e => hne ?_, Place.ext_val (b₁.trans ?_)
          (b₂.trans ?_)⟩)
        · exact hg'.symm.trans (e.trans a₁)
        · exact hg'.symm
        · show T.mirrorCount z.1 - z.2.1 = T.count (h.pullPlace z).1 - (h.pullPlace z).2.1
          have := congrArg T.count a₁
          have := h.mirrorCount_of_glued hd hk
          omega
  | refl z => exact fun _ => Setoid.refl' _ _
  | symm z z' e ih => exact fun ht => Setoid.symm' _ (ih ((hc.segment _ _ e).trans ht))
  | trans z z' z'' e _ ih ih' =>
    exact fun ht => Setoid.trans' _ (ih ht) (ih' ((hc.segment _ _ e).symm.trans ht))

/-- **The colours of the mirror give colours of the first pattern.** -/
theorem isColouring_of_mirror : T.IsColouring fun x => col' (T.mirrorPlace x) where
  segment x y e := (h.segment_forward hc hfalse e).1
  corner d hd := by
    show col' (T.mirrorPlace ⟨(C.unglue hW).next d, 0⟩) = col' (T.mirrorPlace ⟨d, Fin.last _⟩)
    by_cases hdW : d ∈ W
    · refine ((hfalse _ (hW.next_mem d hdW)).1).trans ?_
      by_cases e : T.mirrorCount d = T.count d
      · exact ((congrArg col' (Place.ext_val (x := T.mirrorPlace ⟨d, Fin.last _⟩)
          (y := ⟨d, Fin.last _⟩) rfl e.symm)).trans (hfalse d hdW).2).symm
      · exact ((congrArg col' (Place.ext_val (x := T.mirrorPlace ⟨d, Fin.last _⟩)
          (y := ⟨d, 0⟩) rfl (h.changed_iff d e).1)).trans
          (hfalse d hdW).1).symm
    · have hk : C.kind d = .lake := (kind_unglue_of_not_mem hW hdW).symm.trans hd
      refine (hc.corner d hk).trans ?_
      by_cases e : T.mirrorCount d = T.count d
      · exact congrArg col' (Place.ext_val rfl e)
      · exact (h.col_changed hc hfalse e).2.trans
          ((congrArg col' (Place.ext_val (x := T.mirrorPlace ⟨d, Fin.last _⟩)
            (y := ⟨d, 0⟩) rfl (h.changed_iff d e).1)).trans
            (h.col_changed hc hfalse e).1).symm
  point p hp := by
    show col' (T.mirrorPlace p.place) = !col' (T.mirrorPlace (T.gapBefore p))
    by_cases hpW : p.1 ∈ W
    · have hk : C.kind (h.copied p).1 = .lake := by
        rw [(h.mirrored_spec hpW).2.2.2.1]
        exact (h.outer p.1 hpW (Nat.ne_zero_of_lt p.2.2)).2
      obtain ⟨-, -, -, e₁, e₂, -⟩ := h.mirrored_spec hpW
      rw [hc.segment _ _ (h.gapSetoid_sideLift p.place),
        hc.segment _ _ (h.gapSetoid_sideLift (T.gapBefore p))]
      obtain ⟨s₁, s₂⟩ := h.sideLift_of_mem (x := p.place) hpW
      obtain ⟨t₁, t₂⟩ := h.sideLift_of_mem (x := T.gapBefore p) hpW
      refine Eq.trans ?_ ((hc.point (h.copied p) hk).trans (congrArg (fun z => !col' z) ?_))
      · exact congrArg col' (Place.ext_val (s₁.trans e₁.symm)
          (s₂.trans (congrArg (· + 1) e₂.symm)))
      · exact Place.ext_val (e₁.trans t₁.symm) (e₂.trans t₂.symm)
    · exact hc.point (T.mirrorPoint p) ((kind_unglue_of_not_mem hW hpW).symm.trans hp)
  arc p hp := by
    show col' (T.mirrorPlace (T.arc p).place) = col' (T.mirrorPlace (T.gapBefore p))
    by_cases hpW : p.1 ∈ W
    · have hk : C.kind (h.copied p).1 = .lake := by
        rw [(h.mirrored_spec hpW).2.2.2.1]
        exact (h.outer p.1 hpW (Nat.ne_zero_of_lt p.2.2)).2
      obtain ⟨-, -, -, e₁, e₂, -⟩ := h.mirrored_spec hpW
      obtain ⟨-, -, -, a₁, a₂, -⟩ := h.mirrored_spec (h.arc_mem hpW)
      rw [hc.segment _ _ (h.gapSetoid_sideLift (T.arc p).place),
        hc.segment _ _ (h.gapSetoid_sideLift (T.gapBefore p))]
      obtain ⟨s₁, s₂⟩ := h.sideLift_of_mem (x := (T.arc p).place) (h.arc_mem hpW)
      obtain ⟨t₁, t₂⟩ := h.sideLift_of_mem (x := T.gapBefore p) hpW
      refine Eq.trans ?_ ((hc.arc (h.copied p) hk).trans (congrArg col' ?_))
      · refine congrArg col' (?_ : _ = (h.arcMirror (h.copied p)).place)
        rw [h.arcMirror_copied hpW]
        exact Place.ext_val (s₁.trans a₁.symm) (s₂.trans (congrArg (· + 1) a₂.symm))
      · exact Place.ext_val (e₁.trans t₁.symm) (e₂.trans t₂.symm)
    · have := hc.arc (T.mirrorPoint p) ((kind_unglue_of_not_mem hW hpW).symm.trans hp)
      rw [h.arc_point] at this
      exact this

end Colour

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsMirrorable
