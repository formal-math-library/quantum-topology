/-
The height of a two-sided surface on the cells into which it cuts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.DualHeight
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutCell

/-!
# Heights of the cut cells

A level of a two-sided surface extends to the places on the edges by the signed numbers of the
points before them. It is then one number on each cell into which the surface cuts, and across a
glued region of the cut complex it changes by the jump of the old region.

## Main definitions

* `PatternedComplex.Pattern.signedHeight`, `PatternedComplex.Pattern.cutHeight`.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.cutHeight_eq_of_sameCutCell`.
* `PatternedComplex.Pattern.IsCoorientation.cutHeight_cutGlue`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

open scoped Classical

variable {C : PatternedComplex} (P : C.Pattern) (t : Point P.count → Bool) (h : Fin C.size → ℤ)

/-- The level after a place: that at the tail with the signed number of the points before it. -/
def signedHeight (x : Place P.count) : ℤ :=
  h x.1 + ∑ i : Fin (P.count x.1) with i.1 < x.2.1, sideSign (t ⟨x.1, i⟩)

/-- The height of a dart of the cut complex. -/
def cutHeight : P.CutDart → ℤ
  | .seg x => P.signedHeight t h x
  | .along q => P.signedHeight t h (P.gapBefore q)
  | .beside q => P.signedHeight t h (P.gapBefore q)

variable {P t h}

/-- The height at the tail is the level. -/
theorem signedHeight_zero (d : Fin C.size) : P.signedHeight t h ⟨d, 0⟩ = h d := by
  simp [signedHeight]

/-- A point changes the height by its sign. -/
theorem signedHeight_place (q : Point P.count) :
    P.signedHeight t h q.place = P.signedHeight t h (P.gapBefore q) + sideSign (t q) := by
  show h q.1 + _ = h q.1 + _ + _
  rw [add_assoc]
  exact congrArg (h q.1 + ·) (sum_filter_val_lt_succ (fun i => sideSign (t ⟨q.1, i⟩)) q.2)

/-- Seen reversed, the points before a place are those after it. -/
theorem sum_lt_reverse {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, P.count (f d) = P.count d) {d : Fin C.size} (hne : f d ≠ d)
    (hs : ∀ i, t (reversePoint f hf hc ⟨d, i⟩) = !t ⟨d, i⟩) (k : ℕ) :
    (∑ i : Fin (P.count (f d)) with i.1 < P.count d - k, sideSign (t ⟨f d, i⟩)) =
      (∑ i : Fin (P.count d) with i.1 < k, sideSign (t ⟨d, i⟩)) - P.signedCount t d := by
  have hrev : (∑ i : Fin (P.count (f d)) with i.1 < P.count d - k, sideSign (t ⟨f d, i⟩)) =
      ∑ i : Fin (P.count d) with ¬ i.1 < k, -sideSign (t ⟨d, i⟩) := by
    refine Finset.sum_equiv ((finCongr (hc d)).trans Fin.revPerm) (fun i => ?_) fun i _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
        Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
      have := i.2
      have := hc d
      omega
    · rw [← sideSign_not, ← hs]
      refine congrArg (fun p => sideSign (t p)) (Point.ext_val ?_ ?_)
      · rw [fst_reversePoint]
      · rw [val_reversePoint hf hc (by exact hne)]
        have := i.2
        have := hc d
        simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
        omega
  rw [hrev, Finset.sum_neg_distrib, signedCount,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (P.count d)))
      (fun i => i.1 < k) fun i => sideSign (t ⟨d, i⟩)]
  ring

namespace IsCoorientation

variable (ht : P.IsCoorientation t) (hh : C.IsLevel h)
  (hn : ∀ d, h (C.next d) = h d + P.signedCount t d)
include ht hh hn

omit ht hh in
/-- Round a corner the height is kept. -/
theorem signedHeight_succ_corner {x : Place P.count} (hx : x.2.1 = P.count x.1) :
    P.signedHeight t h ⟨C.next x.1, 0⟩ = P.signedHeight t h x := by
  rw [signedHeight_zero, hn, signedHeight, signedCount,
    Finset.filter_true_of_mem fun i _ => by have := i.2; omega]

/-- A place has one height seen from both regions at its edge. -/
theorem signedHeight_flip {x y : Place P.count} (hy : y.1 = C.flip x.1)
    (hy' : y.2.1 = P.count x.1 - x.2.1) : P.signedHeight t h y = P.signedHeight t h x := by
  obtain ⟨d, i⟩ := x
  obtain ⟨e, j⟩ := y
  obtain rfl : e = C.flip d := hy
  simp only [signedHeight] at hy' ⊢
  rw [hy', sum_lt_reverse C.flip_flip P.count_flip (C.flip_ne d) (fun _ => ht.flip _),
    hh.apply_flip, hn]
  ring

omit hh in
/-- Across a glued region the height changes by the jump. -/
theorem signedHeight_glue {x y : Place P.count} (hk : C.kind x.1 = .glued)
    (hy : y.1 = C.glue x.1) (hy' : y.2.1 = P.count x.1 - x.2.1) :
    P.signedHeight t h y = P.signedHeight t h x + C.levelJump h x.1 := by
  obtain ⟨d, i⟩ := x
  obtain ⟨e, j⟩ := y
  obtain rfl : e = C.glue d := hy
  simp only [signedHeight] at hk hy' ⊢
  rw [hy', sum_lt_reverse C.glue_glue P.count_glue ((C.glue_ne_iff d).2 hk)
    (fun _ => ht.glue _ hk), levelJump_of_glued hk, hn, ht.isCocycle.glue d hk]
  ring

omit ht hh in
/-- The height of a place on a rim by the points before it. -/
theorem signedHeight_rimPlace (d : Fin C.size) :
    ∀ n, n < rimLength P.count d → P.signedHeight t h (rimPlace P.count d n) =
      h d + ∑ r : Point P.count with C.SameRegion d r.1 ∧ rimPos d r ≤ n, sideSign (t r) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.filter_false_of_mem fun r _ h => by simp [rimPos] at h, Finset.sum_empty, add_zero]
    exact signedHeight_zero d
  | succ n ih =>
    intro hlt
    have hprev := ih (by omega)
    have hsucc : rimPlace P.count d (n + 1) = succPlace P.count (rimPlace P.count d n) :=
      iterate_succ_apply' _ _ _
    have hreg : C.SameRegion d (rimPlace P.count d n).1 :=
      sameRegion_iterate_succPlace (⟨d, 0⟩ : Place P.count) n
    have hplace : ∀ r : Point P.count, C.SameRegion d r.1 → rimPos d r = n + 1 →
        r.place = succPlace P.count (rimPlace P.count d n) := fun r hr e => by
      rw [← hsucc, ← e, rimPlace_rimPos hr]
    rw [hsucc]
    generalize rimPlace P.count d n = x at hprev hsucc hreg hplace ⊢
    -- the points up to the next place are those up to this one and perhaps one more
    have hset : ∀ s : Finset (Point P.count),
        (∀ r, r ∈ s ↔ C.SameRegion d r.1 ∧ rimPos d r = n + 1) →
          ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n + 1} : Finset (Point P.count)) =
            ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n} : Finset (Point P.count)) ∪ s :=
        fun s hs => by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hs,
        Nat.le_succ_iff, and_or_left]
    by_cases hx : x.2.1 < P.count x.1
    · let q : Point P.count := ⟨x.1, ⟨x.2.1, hx⟩⟩
      have hq : succPlace P.count x = q.place := by rw [succPlace, dif_pos hx]; rfl
      have hpos : rimPos d q = n + 1 := rimPlace_injOn d (rimPos_lt (p := q) hreg) hlt (by
        rw [rimPlace_rimPos (p := q) hreg, hsucc, hq])
      rw [hset {q} fun r => by
        rw [Finset.mem_singleton]
        exact ⟨fun e => e ▸ ⟨hreg, hpos⟩,
          fun ⟨hr, e⟩ => Pattern.place_injective ((hplace r hr e).trans hq)⟩,
        Finset.sum_union (by simp [hpos]), Finset.sum_singleton, hq, signedHeight_place,
        show P.gapBefore q = x from Place.ext_val rfl rfl, hprev]
      ring
    · rw [hset ∅ fun r => ⟨fun e => absurd e (Finset.notMem_empty r), fun ⟨hr, e⟩ => by
        have he := congrArg (fun y : Place P.count => y.2.1) (hplace r hr e)
        rw [succPlace, dif_neg hx] at he
        simp [Point.place] at he⟩, Finset.union_empty, succPlace, dif_neg hx,
        signedHeight_succ_corner hn (by have := x.2.2; omega), hprev]

omit hh in
/-- **The two places beside an arc have one height.** -/
theorem signedHeight_arc (q : Point P.count) :
    P.signedHeight t h (P.arc q).place = P.signedHeight t h (P.gapBefore q) := by
  have key : ∀ (d : Fin C.size) (q : Point P.count), C.SameRegion d q.1 →
      rimPos d q < rimPos d (P.arc q) →
      P.signedHeight t h (P.arc q).place = P.signedHeight t h (P.gapBefore q) := by
    intro d q hq hlt
    have ha : C.SameRegion d (P.arc q).1 := hq.trans (P.sameRegion_arc q)
    have hinj : ∀ {x y : Point P.count}, C.SameRegion d x.1 → C.SameRegion d y.1 →
        rimPos d x = rimPos d y → x = y := fun hx hy e => Pattern.place_injective (by
      rw [← rimPlace_rimPos hx, ← rimPlace_rimPos hy, e])
    set a := rimPos d q with hadef
    set b := rimPos d (P.arc q) with hbdef
    have hA := signedHeight_rimPlace hn d a (rimPos_lt hq)
    have hB := signedHeight_rimPlace hn d b (rimPos_lt ha)
    rw [rimPlace_rimPos hq] at hA
    rw [rimPlace_rimPos ha] at hB
    -- the points strictly between the ends pair off along their arcs
    have hinner : ∑ r : Point P.count with C.SameRegion d r.1 ∧ a < rimPos d r ∧ rimPos d r < b,
        sideSign (t r) = 0 := by
      refine Finset.sum_involution (fun r _ => P.arc r) (fun r _ => ?_)
        (fun r _ _ => P.arc_ne r) (fun r hr => ?_) fun r _ => P.arc_arc r
      · rw [ht.arc, sideSign_not, add_neg_cancel]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        obtain ⟨hr, har, hrb⟩ := hr
        have hr' : C.SameRegion d (P.arc r).1 := hr.trans (P.sameRegion_arc r)
        have := (between_place_iff hq ha hr').1
          (P.between_arc q r ((between_place_iff hq ha hr).2 (Or.inl ⟨har, hrb⟩)))
        exact ⟨hr', by omega, by omega⟩
    have hsplit : ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ b} : Finset (Point P.count)) =
        insert (P.arc q) (({r | C.SameRegion d r.1 ∧ rimPos d r ≤ a} : Finset (Point P.count)) ∪
          ({r | C.SameRegion d r.1 ∧ a < rimPos d r ∧ rimPos d r < b} : Finset _)) := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hr, hle⟩
        rcases Nat.lt_or_eq_of_le hle with h' | h'
        · refine Or.inr ?_
          rcases le_or_gt (rimPos d r) a with h'' | h''
          · exact Or.inl ⟨hr, h''⟩
          · exact Or.inr ⟨hr, h'', h'⟩
        · exact Or.inl (hinj hr ha h')
      · rintro (rfl | ⟨hr, hle⟩ | ⟨hr, -, hle⟩)
        · exact ⟨ha, le_rfl⟩
        · exact ⟨hr, by omega⟩
        · exact ⟨hr, by omega⟩
    rw [hsplit, Finset.sum_insert (by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_and, ← hbdef]
        exact ⟨fun _ => by omega, fun _ _ => by omega⟩),
      Finset.sum_union (Finset.disjoint_filter.2 fun r _ h₁ h₂ => by omega), hinner, ht.arc,
      sideSign_not] at hB
    rw [signedHeight_place] at hA
    linarith
  have hq : C.SameRegion q.1 q.1 := Perm.SameCycle.refl _ _
  have ha : C.SameRegion q.1 (P.arc q).1 := P.sameRegion_arc q
  rcases lt_trichotomy (rimPos q.1 q) (rimPos q.1 (P.arc q)) with h' | h' | h'
  · exact key q.1 q hq h'
  · refine absurd (Pattern.place_injective ?_) (P.arc_ne q)
    rw [← rimPlace_rimPos ha, ← rimPlace_rimPos hq, h']
  · have := key q.1 (P.arc q) ha (by rwa [P.arc_arc])
    rw [P.arc_arc, signedHeight_place] at this
    rw [signedHeight_place, ht.arc, sideSign_not, ← this]
    ring

/-- **A cell of the cut complex has one height.** -/
theorem cutHeight_eq_of_sameCutCell {u v : P.CutDart} (huv : P.SameCutCell u v) :
    P.cutHeight t h u = P.cutHeight t h v := by
  refine huv.apply_eq (f := P.cutHeight t h) (fun w => ?_) fun w => ?_
  · rcases w with x | q | q
    · by_cases hi : x.2.1 < P.count x.1
      · rw [P.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hi⟩⟩) rfl rfl]
        exact congrArg (P.signedHeight t h) (Place.ext_val rfl rfl)
      · have := x.2.2
        rw [P.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl]
        exact signedHeight_succ_corner hn (by omega)
    · exact ht.signedHeight_arc hn q
    · show P.signedHeight t h (P.gapBefore (P.arc (P.flipPoint q))) =
        P.signedHeight t h (P.gapBefore q)
      rw [← ht.signedHeight_arc hn (P.arc (P.flipPoint q)), P.arc_arc]
      refine ht.signedHeight_flip hh hn (x := P.gapBefore q) (y := (P.flipPoint q).place)
        (P.fst_flipPoint q) ?_
      have := q.2.2
      simp only [Point.place, Fin.val_succ, gapBefore, Fin.val_castSucc, P.val_flipPoint]
      omega
  · rcases w with x | q | q
    · exact ht.signedHeight_flip hh hn rfl rfl
    · rfl
    · rfl

/-- **Across a glued region of the cut complex the height changes by the jump of its old
region.** -/
theorem cutHeight_cutGlue {u : P.CutDart} (hu : P.cutKind u = .glued) :
    P.cutHeight t h (P.cutGlue u) = P.cutHeight t h u + C.levelJump h (P.origin u) := by
  rcases u with x | p | p
  · rw [cutGlue, if_pos (show C.kind x.1 = .glued from hu)]
    exact ht.signedHeight_glue hn hu rfl rfl
  · replace hu : C.kind p.1 = .glued := hu
    have hk : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hu
    rw [cutGlue, if_pos hu]
    show P.signedHeight t h (P.gapBefore (P.gluePoint (P.arc p))) =
      P.signedHeight t h (P.gapBefore p) + C.levelJump h p.1
    rw [ht.signedHeight_glue hn (x := (P.arc p).place) hk (P.fst_gluePoint _) ?_,
      ht.signedHeight_arc hn,
      show C.levelJump h (P.arc p).place.1 = C.levelJump h p.1 from
        levelJump_eq_of_sameRegion hh hu (P.sameRegion_arc p)]
    · have := (P.arc p).2.2
      simp only [Point.place, Fin.val_succ, gapBefore, Fin.val_castSucc, P.val_gluePoint hk]
      omega
  · cases hu

end IsCoorientation

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
