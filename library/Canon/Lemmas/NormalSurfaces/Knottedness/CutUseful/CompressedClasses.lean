/-
The parts of a compressed set of regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.SheetSide

/-!
# The parts of a compressed set

One side of the cut along a connected two-sided surface is connected. If a connected surface `D`
meets connected lakes `S` without common edges, then every piece of `S` is joined to one of the
two copies of `D`, so the pieces and copies make up one connected set or two.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.isJoined_sheetLakes`: one side is connected.
* `PatternedComplex.Pattern.free_compressedRegions`: no corner has three compressed regions.
* `PatternedComplex.Pattern.exists_compressed_parts`: the one or two connected parts, and
  `PatternedComplex.Pattern.isJoined_compressed_or_exists_part` with a copy of `D` in each.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {L : Finset (Fin C.size)}

/-- Two darts of a set are joined through its regions, edges inside and glued regions. -/
abbrev IsJoined (L : Finset (Fin C.size)) (a b : {d // d ∈ L}) : Prop :=
  Relation.EqvGen (fun a b : {d // d ∈ L} => b.1 = C.next a.1 ∨ b.1 = C.flip a.1 ∨
    b.1 = C.flip (C.glue (C.flip a.1))) a b

/-- A part holds joined darts together. -/
theorem IsPushablePart.mem_iff_of_isJoined {M : Finset (Fin C.size)} (hM : C.IsPushablePart L M)
    {a b : {d // d ∈ L}} (e : IsJoined L a b) : a.1 ∈ M ↔ b.1 ∈ M := by
  induction e with
  | rel a b e =>
    rcases e with e | e | e
    · rw [e, hM.next_mem]
    · exact ⟨fun ha => e ▸ hM.flip_mem _ ha (e ▸ b.2), fun hb => by
        have := hM.flip_mem _ hb (by rw [e, C.flip_flip]; exact a.2)
        rwa [e, C.flip_flip] at this⟩
    · refine ⟨fun ha => e ▸ hM.glue_mem _ (by rwa [C.flip_flip]), fun hb => ?_⟩
      have := hM.glue_mem (C.glue (C.flip a.1)) (e ▸ hb)
      rwa [C.glue_glue, C.flip_flip] at this
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **A set joined to two darts** falls into at most two connected parts. -/
theorem exists_isPushablePart_of_joined_two (h : C.IsPushable L) {y z : {d // d ∈ L}}
    (hall : ∀ a, IsJoined L y a ∨ IsJoined L z a) :
    ∃ M, C.IsPushablePart L M ∧ y.1 ∈ M ∧ (∀ a b, IsJoined M a b) ∧
      (∀ a b, IsJoined (L \ M) a b) ∧ (M ≠ L → z.1 ∈ L \ M) := by
  classical
  obtain ⟨M, hM, hy, hMj⟩ := exists_isPushablePart h y.2
  have hclosed := fun a b (e : IsJoined L a b) => hM.mem_iff_of_isJoined e
  have hrest : ∀ a : {d // d ∈ L}, a.1 ∈ L \ M → IsJoined L z a := fun a ha =>
    (hall a).resolve_left fun e => (Finset.mem_sdiff.1 ha).2 ((hclosed _ _ e).1 hy)
  have hres : ∀ a b, IsJoined L a b → ∀ (ha : a.1 ∈ L \ M) (hb : b.1 ∈ L \ M),
      IsJoined (L \ M) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := fun a b e => by
    induction e with
    | rel a b e => exact fun _ _ => .rel _ _ e
    | refl a => exact fun _ _ => .refl _
    | symm a b _ ih => exact fun ha hb => .symm _ _ (ih hb ha)
    | trans a b c hab _ ih ih' =>
      intro ha hc
      have hb : b.1 ∈ L \ M := Finset.mem_sdiff.2
        ⟨b.2, fun e => (Finset.mem_sdiff.1 ha).2 ((hclosed _ _ hab).2 e)⟩
      exact .trans _ _ _ (ih ha hb) (ih' hb hc)
  refine ⟨M, hM, hy, hMj, fun a b => ?_, fun hne => ?_⟩
  · have ha := (Finset.mem_sdiff.1 a.2).1
    have hb := (Finset.mem_sdiff.1 b.2).1
    exact hres ⟨a.1, ha⟩ ⟨b.1, hb⟩
      (.trans _ _ _ (.symm _ _ (hrest ⟨a.1, ha⟩ a.2)) (hrest ⟨b.1, hb⟩ b.2)) a.2 b.2
  · obtain ⟨d, hd, hdM⟩ := Finset.exists_of_ssubset (hM.subset.ssubset_of_ne hne)
    have hd' : d ∈ L \ M := Finset.mem_sdiff.2 ⟨hd, hdM⟩
    exact Finset.mem_sdiff.2
      ⟨z.2, fun e => hdM ((hclosed _ _ (hrest ⟨d, hd⟩ hd')).1 e)⟩

namespace Pattern

variable {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}

/-- **One side of the cut along a connected two-sided surface is connected.** -/
theorem IsCoorientation.isJoined_sheetLakes (hs : P.IsCoorientation s) (hP : P.IsConnected)
    (u v : {d // d ∈ P.sheetLakes s b}) : IsJoined (P.sheetLakes s b) u v := by
  let g : Point P.count → {d // d ∈ P.sheetLakes s b} := fun p =>
    if h : s p = b then ⟨cutEquiv P (.beside p), mem_sheetLakes.2 h⟩
    else ⟨cutEquiv P (.beside (P.arc p)), mem_sheetLakes.2 (by
      show s (P.arc p) = b
      rw [hs.arc]
      revert h
      cases s p <;> cases b <;> simp)⟩
  have hg : ∀ p, s p = b → (g p).1 = cutEquiv P (.beside p) := fun p h => by simp [g, dif_pos h]
  have hg' : ∀ p, ¬ s p = b → (g p).1 = cutEquiv P (.beside (P.arc p)) := fun p h => by
    simp [g, dif_neg h]
  have hne : ∀ {p q : Point P.count}, s q = !s p → (s q = b ↔ ¬ s p = b) := fun {p q} e => by
    rw [e]
    cases s p <;> cases b <;> simp
  have hnext : ∀ p, (C.cut P).next (cutEquiv P (.beside p)) =
      cutEquiv P (.beside (P.arc (P.flipPoint p))) := fun p => cut_next P _
  have hstep : ∀ p q, (q = P.arc p ∨ q = P.flipPoint p ∨ q = P.gluePoint p) →
      IsJoined (P.sheetLakes s b) (g p) (g q) := by
    rintro p q (rfl | rfl | rfl)
    · have e : g (P.arc p) = g p := Subtype.ext (by
        by_cases h : s p = b
        · rw [hg p h, hg' _ (fun e => (hne (hs.arc p)).1 e h), P.arc_arc]
        · rw [hg' p h, hg _ ((hne (hs.arc p)).2 h)])
      rw [e]
      exact .refl _
    · by_cases h : s p = b
      · refine .rel _ _ (.inl ?_)
        rw [hg p h, hg' _ (fun e => (hne (hs.flip p)).1 e h), hnext]
      · refine .symm _ _ (.rel _ _ (.inl ?_))
        rw [hg' p h, hg _ ((hne (hs.flip p)).2 h), hnext, P.flipPoint_flipPoint]
    · by_cases hk : C.kind p.1 = .glued
      swap
      · rw [P.gluePoint_eq_self hk]
        exact .refl _
      have hglue : ∀ r : Point P.count, C.kind r.1 = .glued →
          (C.cut P).flip ((C.cut P).glue ((C.cut P).flip (cutEquiv P (.beside r)))) =
            cutEquiv P (.beside (P.gluePoint (P.arc r))) := fun r hr => by
        rw [cut_flip, cut_glue, cut_flip]
        simp only [cutFlip, cutGlue, if_pos hr]
      by_cases h : s p = b
      · refine .rel _ _ (.inr (.inr ?_))
        rw [hg p h, hg' _ (fun e => (hne (hs.glue p hk)).1 e h), hglue p hk, P.arc_gluePoint]
      · refine .rel _ _ (.inr (.inr ?_))
        rw [hg' p h, hg _ ((hne (hs.glue p hk)).2 h), hglue _ ((P.kind_arc p).trans hk), P.arc_arc]
  have hall : ∀ p q, IsJoined (P.sheetLakes s b) (g p) (g q) := fun p q => by
    induction hP p q with
    | rel p q e => exact hstep p q e
    | refl p => exact .refl _
    | symm p q _ ih => exact .symm _ _ ih
    | trans p q r _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hsurj : ∀ u, ∃ p, g p = u := fun ⟨d, hd⟩ => by
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective d
    have hw := mem_sheetLakes.1 hd
    rcases w with x | q | q
    exacts [hw.elim, hw.elim, ⟨q, Subtype.ext (hg q hw)⟩]
  obtain ⟨p, hp⟩ := hsurj u
  obtain ⟨q, hq⟩ := hsurj v
  rw [← hp, ← hq]
  exact hall p q

variable {D : C.Pattern} {S : Finset (Fin C.size)}

/-- **No corner has three compressed regions.** -/
theorem free_compressedRegions (hS : C.IsPushable S) (hA : C.IsApart S)
    (d : Fin (C.cut D).size) (hd : d ∈ D.compressedRegions S)
    (hd' : (C.cut D).flip d ∈ D.compressedRegions S) :
    (C.cut D).flip ((C.cut D).next d) ∉ D.compressedRegions S := by
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  rw [cut_next, cut_flip, mem_compressedRegions]
  rw [cut_flip, mem_compressedRegions] at hd'
  rw [mem_compressedRegions] at hd
  rcases u with x | q | q
  · exact absurd hd' (hA x.1 hd)
  · show ¬ C.flip (D.arc q).1 ∈ S
    exact hA _ ((hS.mem_iff_of_sameRegion (D.sameRegion_arc q)).2 hd)
  · show ¬ (D.arc (D.flipPoint q)).1 ∈ S
    intro e
    have := (hS.mem_iff_of_sameRegion (D.sameRegion_arc (D.flipPoint q))).1 e
    exact hA _ hd' (by rwa [D.fst_flipPoint] at this)

/-- A copy of a point of the surface, in the compressed set. -/
noncomputable def besideDart (D : C.Pattern) (S : Finset (Fin C.size)) (q : Point D.count) :
    {u // u ∈ D.compressedRegions S} :=
  ⟨cutEquiv D (.beside q), mem_compressedRegions.2 trivial⟩

/-- **The copies of a connected surface are joined to two of them**, those at a point and at its
neighbour along the arc. -/
theorem isJoined_besideDart (hD : D.IsConnected) (q₀ q : Point D.count) :
    let J := fun p r => IsJoined (D.compressedRegions S) (besideDart D S p) (besideDart D S r)
    J q₀ q ∧ J (D.arc q₀) (D.arc q) ∨ J q₀ (D.arc q) ∧ J (D.arc q₀) q := by
  intro J
  have hflip : ∀ p, J p (D.arc (D.flipPoint p)) := fun p =>
    .rel _ _ (.inl (cut_next D (.beside p)).symm)
  have hglue : ∀ p, C.kind p.1 = .glued → J p (D.gluePoint (D.arc p)) := fun p hp => by
    refine .rel _ _ (.inr (.inr ?_))
    show cutEquiv D _ = (C.cut D).flip ((C.cut D).glue ((C.cut D).flip (cutEquiv D (.beside p))))
    rw [cut_flip, cut_glue, cut_flip]
    simp only [cutFlip, cutGlue, if_pos hp]
  -- the two classes at a point are those at its neighbours
  have hpair : ∀ p r, (r = D.arc p ∨ r = D.flipPoint p ∨ r = D.gluePoint p) →
      J p r ∧ J (D.arc p) (D.arc r) ∨ J p (D.arc r) ∧ J (D.arc p) r := by
    rintro p r (rfl | rfl | rfl)
    · exact .inr ⟨by rw [D.arc_arc]; exact .refl _, .refl _⟩
    · refine .inr ⟨hflip p, .symm _ _ ?_⟩
      simpa only [D.flipPoint_flipPoint] using hflip (D.flipPoint p)
    · by_cases hk : C.kind p.1 = .glued
      · refine .inr ⟨?_, ?_⟩
        · rw [D.arc_gluePoint]
          exact hglue p hk
        · simpa only [D.arc_arc] using hglue (D.arc p) ((D.kind_arc p).trans hk)
      · rw [D.gluePoint_eq_self hk]
        exact .inl ⟨.refl _, .refl _⟩
  have hall : ∀ p r, J p r ∧ J (D.arc p) (D.arc r) ∨ J p (D.arc r) ∧ J (D.arc p) r := fun p r => by
    induction hD p r with
    | rel p r e => exact hpair p r e
    | refl p => exact .inl ⟨.refl _, .refl _⟩
    | symm p r _ ih =>
      exact ih.imp (fun e => ⟨.symm _ _ e.1, .symm _ _ e.2⟩)
        fun e => ⟨.symm _ _ e.2, .symm _ _ e.1⟩
    | trans p r w _ _ ih ih' =>
      rcases ih with e | e <;> rcases ih' with e' | e'
      · exact .inl ⟨.trans _ _ _ e.1 e'.1, .trans _ _ _ e.2 e'.2⟩
      · exact .inr ⟨.trans _ _ _ e.1 e'.1, .trans _ _ _ e.2 e'.2⟩
      · exact .inr ⟨.trans _ _ _ e.1 e'.2, .trans _ _ _ e.2 e'.1⟩
      · exact .inl ⟨.trans _ _ _ e.1 e'.2, .trans _ _ _ e.2 e'.1⟩
  exact hall q₀ q

/-- **A compressed set is one connected set or two**, when the surface is connected and meets the
connected lakes. -/
theorem exists_compressed_parts (hS : C.IsPushable S) (hA : C.IsApart S)
    (hconn : ∀ u v, IsJoined S u v) (hD : D.IsConnected) (hmeet : ∃ d ∈ S, D.count d ≠ 0)
    (q₀ : Point D.count) :
    ∃ M, (C.cut D).IsPushablePart (D.compressedRegions S) M ∧ (besideDart D S q₀).1 ∈ M ∧
      (∀ u v, IsJoined M u v) ∧ (∀ u v, IsJoined (D.compressedRegions S \ M) u v) ∧
      (M ≠ D.compressedRegions S →
        (besideDart D S (D.arc q₀)).1 ∈ D.compressedRegions S \ M) := by
  refine exists_isPushablePart_of_joined_two (isPushable_compressedRegions hS) fun a => ?_
  let seg : ∀ x : Place D.count, x.1 ∈ S → {u // u ∈ D.compressedRegions S} :=
    fun x h => ⟨cutEquiv D (.seg x), mem_compressedRegions.2 h⟩
  let Good : {u // u ∈ D.compressedRegions S} → Prop := fun u =>
    ∃ q, IsJoined (D.compressedRegions S) (besideDart D S q) u
  have good_of : ∀ {u v}, IsJoined (D.compressedRegions S) u v → (Good u ↔ Good v) := fun e =>
    ⟨fun ⟨q, hq⟩ => ⟨q, .trans _ _ _ hq e⟩, fun ⟨q, hq⟩ => ⟨q, .trans _ _ _ hq (.symm _ _ e)⟩⟩
  have good_along : ∀ q (h : q.1 ∈ S), Good ⟨cutEquiv D (.along q), mem_compressedRegions.2 h⟩ :=
    fun q _ => ⟨q, .rel _ _ (.inr (.inl (cut_flip D (.beside q)).symm))⟩
  have good_mem : ∀ (x : Place D.count) h, D.count x.1 ≠ 0 → Good (seg x h) := fun x h hc => by
    by_cases hx : x.2.1 < D.count x.1
    · refine (good_of ?_).2 (good_along ⟨x.1, ⟨x.2.1, hx⟩⟩ h)
      refine .rel _ _ (.inl ?_)
      exact ((cut_next D _).trans (congrArg _ (D.cutNext_seg_eq_along rfl rfl))).symm
    · have hlt : D.count x.1 - 1 < D.count x.1 := by omega
      let r : Point D.count := ⟨x.1, ⟨D.count x.1 - 1, hlt⟩⟩
      refine (good_of ?_).1 (good_along (D.arc r)
        ((hS.mem_iff_of_sameRegion (D.sameRegion_arc r)).2 h))
      refine .rel _ _ (.inl (Eq.trans ?_ (cut_next D _).symm))
      refine congrArg (fun z => cutEquiv D (CutDart.seg z)) ?_
      rw [D.arc_arc]
      have := x.2.2
      have e : r.place = x := Place.ext_val rfl (show D.count x.1 - 1 + 1 = x.2.1 by omega)
      exact e.symm
  -- all segments on a dart go together
  let All : {d // d ∈ S} → Prop := fun d => ∀ i, Good (seg ⟨d.1, i⟩ d.2)
  have all_iff : ∀ d : {d // d ∈ S}, All d ↔ Good (seg ⟨d.1, 0⟩ d.2) := fun d => by
    refine ⟨fun e => e 0, fun e i => ?_⟩
    by_cases hc : D.count d.1 = 0
    · rwa [show i = 0 from Fin.ext (by have := i.2; rw [Fin.val_zero]; omega)]
    · exact good_mem _ d.2 hc
  have hallS : ∀ u v : {d // d ∈ S}, IsJoined S u v → (All u ↔ All v) := fun u v e => by
    induction e with
    | rel u v e =>
      obtain ⟨u, hu⟩ := u
      obtain ⟨v, hv⟩ := v
      rcases e with e | e | e
      · obtain rfl : v = C.next u := e
        have hj : IsJoined (D.compressedRegions S) (seg ⟨u, Fin.last _⟩ hu)
            (seg ⟨C.next u, 0⟩ hv) :=
          .rel _ _ (.inl ((cut_next D _).trans
            (congrArg _ (D.cutNext_seg_eq_seg (y := ⟨C.next u, 0⟩) rfl rfl rfl))).symm)
        refine ⟨fun h => (all_iff _).2 ((good_of hj).1 (h _)), fun h => (all_iff _).2 ?_⟩
        by_cases hc : D.count u = 0
        · rw [show (0 : Fin (D.count u + 1)) = Fin.last _ from Fin.ext hc.symm]
          exact (good_of hj).2 (h 0)
        · exact good_mem _ hu hc
      · exact absurd (e ▸ hv) (hA u hu)
      · obtain rfl : v = C.flip (C.glue (C.flip u)) := e
        by_cases hc : D.count u = 0
        swap
        · have hc' : D.count (C.flip (C.glue (C.flip u))) ≠ 0 := by
            rwa [D.count_flip, D.count_glue, D.count_flip]
          exact iff_of_true (fun i => good_mem _ hu hc) fun i => good_mem _ hv hc'
        by_cases hk : C.kind (C.flip u) = .glued
        · rw [all_iff, all_iff]
          refine good_of (.rel _ _ (.inr (.inr ?_)))
          show cutEquiv D _ = (C.cut D).flip ((C.cut D).glue ((C.cut D).flip (cutEquiv D _)))
          rw [cut_flip, cut_glue, cut_flip]
          simp only [cutFlip, cutGlue, if_pos hk]
          exact congrArg (fun z => cutEquiv D (CutDart.seg z)) (Place.ext_val rfl
            (by simp [D.count_glue, D.count_flip, hc]))
        · simp only [C.glue_eq_self hk, C.flip_flip]
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  have hgood : Good a := by
    obtain ⟨d, hd, hc⟩ := hmeet
    obtain ⟨u, hu⟩ := a
    obtain ⟨w, rfl⟩ := (cutEquiv D).surjective u
    rcases w with x | q | q
    · exact (hallS ⟨d, hd⟩ ⟨x.1, mem_compressedRegions.1 hu⟩ (hconn _ _)).1
        (fun i => good_mem _ hd hc) x.2
    · exact good_along q (mem_compressedRegions.1 hu)
    · exact ⟨q, .refl _⟩
  obtain ⟨q, hq⟩ := hgood
  exact (isJoined_besideDart hD q₀ q).imp (fun e => .trans _ _ _ e.1 hq)
    fun e => .trans _ _ _ e.2 hq

/-- **A compressed set is connected, or two connected parts with one copy of `D` each.** -/
theorem isJoined_compressed_or_exists_part (hS : C.IsPushable S) (hA : C.IsApart S)
    (hconn : ∀ u v, IsJoined S u v) (hD : D.IsConnected) (hmeet : ∃ d ∈ S, D.count d ≠ 0) :
    (∀ u v, IsJoined (D.compressedRegions S) u v) ∨
      ∃ M, (C.cut D).IsPushablePart (D.compressedRegions S) M ∧ (∀ u v, IsJoined M u v) ∧
        (∀ u v, IsJoined (D.compressedRegions S \ M) u v) ∧
        ∀ q, (besideDart D S (D.flipPoint q)).1 ∈ M ↔ (besideDart D S q).1 ∉ M := by
  obtain ⟨d, hdS, hd⟩ := hmeet
  let q₀ : Point D.count := ⟨d, ⟨0, Nat.pos_of_ne_zero hd⟩⟩
  obtain ⟨M, hM, hq₀, hMj, hRj, hne⟩ :=
    exists_compressed_parts hS hA hconn hD ⟨d, hdS, hd⟩ q₀
  by_cases hML : M = D.compressedRegions S
  · exact .inl (hML ▸ hMj)
  refine .inr ⟨M, hM, hMj, hRj, fun q => ?_⟩
  have hq₁ := (Finset.mem_sdiff.1 (hne hML)).2
  have hflip : (besideDart D S (D.flipPoint q)).1 ∈ M ↔ (besideDart D S (D.arc q)).1 ∈ M :=
    hM.mem_iff_of_isJoined (.rel _ _ (.inl (by
      show cutEquiv D _ = (C.cut D).next (cutEquiv D _)
      rw [cut_next]
      simp only [cutNext, D.flipPoint_flipPoint])))
  rw [hflip]
  rcases isJoined_besideDart (S := S) hD q₀ q with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact iff_of_false (fun h => hq₁ ((hM.mem_iff_of_isJoined e').2 h))
      (not_not.2 ((hM.mem_iff_of_isJoined e).1 hq₀))
  · exact iff_of_true ((hM.mem_iff_of_isJoined e).1 hq₀)
      fun h => hq₁ ((hM.mem_iff_of_isJoined e').2 h)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
