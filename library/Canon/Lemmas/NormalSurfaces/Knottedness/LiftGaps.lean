/-
The gaps of a surface that avoids the cuts, in the cut complex and in the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Lift

/-!
# The gaps of a lifted surface

A surface of the complex cut along a pattern that stays on the segments of the old edges has gaps
on these segments, and a gap each on the sides of the cuts. Put end to end, the gaps of the
segments of an edge are those of the lifted surface, except that the two gaps at a point of the
pattern become one. Walking round faces, reversing edges and passing to the other lake at an edge
commute with this.

## Main definitions

* `PatternedComplex.Pattern.SegGap`, `cutGap`, `liftGap`: a gap on a segment in both complexes.
* `PatternedComplex.Pattern.pointGap`: the gap of the lifted surface that holds a point of the
  pattern.

## Main results

* `PatternedComplex.Pattern.nextGap_cases`: faces are walked alike, up to the points of the
  pattern.
* `PatternedComplex.Pattern.exists_reverseGap`, `pointGap_reversePoint`: reversing edges commutes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

/-- Values on the points that cancel along the arcs cancel over a set of darts kept by going
along the rims. -/
theorem sum_eq_zero_of_pairing {A : Type*} [AddCommMonoid A] (R : C.Pattern)
    {h : Point R.count → A} (harc : ∀ p, h p + h (R.arc p) = 0) (S : Finset (Fin C.size))
    (hS : ∀ d ∈ S, C.next d ∈ S) : ∑ d ∈ S, ∑ i, h ⟨d, i⟩ = 0 := by
  classical
  have hclosed : ∀ d e, C.SameRegion d e → d ∈ S → e ∈ S := fun d e hde hd => by
    obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
    clear hde
    induction n with
    | zero => exact hd
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hS _ ih
  rw [← Finset.sum_sigma S (fun d => (Finset.univ : Finset (Fin (R.count d)))) h]
  refine Finset.sum_involution (fun p _ => R.arc p) (fun p _ => harc p)
    (fun p _ _ => R.arc_ne p) (fun p hp => ?_) fun p _ => R.arc_arc p
  simp only [Finset.mem_sigma, Finset.mem_univ, and_true] at hp ⊢
  exact hclosed _ _ (R.sameRegion_arc p) hp

variable {P : C.Pattern} {Q : (C.cut P).Pattern}

/-- Nothing comes before the first segment. -/
theorem segOffset_zero (d : Fin C.size) : segOffset Q (⟨d, 0⟩ : Place P.count) = 0 :=
  Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (by simp)

/-- The segments before the next one are those before a segment and the segment. -/
theorem segOffset_succ {x y : Place P.count} (h₁ : y.1 = x.1) (h₂ : y.2.1 = x.2.1 + 1) :
    segOffset Q y = segOffset Q x + segCount Q x := by
  obtain ⟨d, i⟩ := x
  obtain ⟨e, j⟩ := y
  replace h₁ : e = d := h₁
  subst h₁
  simp only at h₂
  simp only [segOffset]
  refine Eq.trans ?_ (Nat.add_comm _ _)
  rw [← Finset.sum_insert (a := i) (f := fun l => segCount Q ⟨_, l⟩) (by simp)]
  refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
    Fin.ext_iff]
  omega

/-- The last segment ends the edge. -/
theorem segOffset_last (d : Fin C.size) :
    segOffset Q ⟨d, Fin.last _⟩ + segCount Q ⟨d, Fin.last (P.count d)⟩ = liftCount Q d := by
  unfold segOffset liftCount
  rw [Nat.add_comm, ← Finset.sum_insert (a := Fin.last (P.count d))
    (f := fun l => segCount Q ⟨_, l⟩) (by simp)]
  refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact (Fin.le_last l).eq_or_lt

/-- A segment ends within its edge. -/
theorem segOffset_add_segCount_le (x : Place P.count) :
    segOffset Q x + segCount Q x ≤ liftCount Q x.1 := by
  obtain ⟨d, i⟩ := x
  rcases (Fin.le_last i).eq_or_lt with rfl | h
  · exact (segOffset_last d).le
  · have := segOffset_add_le Q h
    have := segOffset_last (Q := Q) d
    simp only at *
    omega

variable (Q) in
/-- A gap on a segment of an old edge. -/
abbrev SegGap : Type :=
  Σ x : Place P.count, Fin (segCount Q x + 1)

/-- A gap on a segment as a gap of the cut complex. -/
noncomputable def cutGap (s : SegGap Q) : Place Q.count :=
  ⟨cutEquiv P (.seg s.1), s.2⟩

variable (hQ : IsOnSegments Q)

/-- A gap on a segment as a gap of the lifted surface. -/
noncomputable def liftGap (s : SegGap Q) : Place (lift hQ).count :=
  ⟨s.1.1, ⟨segOffset Q s.1 + s.2.1, by
    have := segOffset_add_segCount_le (Q := Q) s.1
    have := s.2.2
    show _ < liftCount Q s.1.1 + 1
    omega⟩⟩

/-- The gap of the lifted surface in which a point of the pattern lies. -/
noncomputable def pointGap (r : Point P.count) : Place (lift hQ).count :=
  liftGap hQ ⟨r.place, 0⟩

/-- Gaps on segments are told apart in the cut complex. -/
theorem cutGap_injective : Injective (cutGap (Q := Q)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  obtain rfl : x = y := by
    injection (cutEquiv P).injective (congrArg Sigma.fst h :)
  have hij : i = j := Fin.ext (congrArg (fun p : Place Q.count => p.2.1) h :)
  rw [hij]

/-- Every gap of the lifted surface is one of a segment. -/
theorem exists_liftGap (y : Place (lift hQ).count) : ∃ s, liftGap hQ s = y := by
  obtain ⟨d, k, hk⟩ := y
  replace hk : k < liftCount Q d + 1 := hk
  by_cases h : k < liftCount Q d
  · obtain ⟨p, hp⟩ := (liftPoint hQ).surjective ⟨d, ⟨k, h⟩⟩
    obtain ⟨⟨x, j⟩, rfl⟩ := hQ.segPoint_surjective p
    refine ⟨⟨x, j.castSucc⟩, Place.ext_val ?_ ?_⟩
    · exact (fst_liftPoint_segPoint hQ ⟨x, j⟩).symm.trans (congrArg Sigma.fst hp :)
    · show segOffset Q x + j.1 = k
      rw [← val_liftPoint_segPoint hQ ⟨x, j⟩, hp]
  · refine ⟨⟨⟨d, Fin.last _⟩, Fin.last _⟩, Place.ext_val rfl ?_⟩
    show segOffset Q ⟨d, Fin.last _⟩ + segCount Q _ = k
    rw [segOffset_last]
    omega

/-- Only at the points of the pattern do two gaps of segments become one. -/
theorem eq_or_exists_pointGap {s t : SegGap Q} (h : liftGap hQ s = liftGap hQ t) :
    s = t ∨ ∃ r : Point P.count, r.1 = s.1.1 ∧ pointGap hQ r = liftGap hQ s := by
  suffices ∀ (d : Fin C.size) (i i' : Fin (P.count d + 1)) (j : Fin (segCount Q ⟨d, i⟩ + 1))
      (j' : Fin (segCount Q ⟨d, i'⟩ + 1)), i < i' →
      segOffset Q ⟨d, i⟩ + j.1 = segOffset Q ⟨d, i'⟩ + j'.1 →
      ∃ r : Point P.count, r.1 = d ∧ segOffset Q r.place = segOffset Q ⟨d, i⟩ + j.1 by
    obtain ⟨⟨d, i⟩, j⟩ := s
    obtain ⟨⟨e, i'⟩, j'⟩ := t
    obtain rfl : d = e := congrArg Sigma.fst h
    have hv : segOffset Q ⟨d, i⟩ + j.1 = segOffset Q ⟨d, i'⟩ + j'.1 :=
      congrArg (fun y : Place (lift hQ).count => y.2.1) h
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · obtain ⟨r, hr, he⟩ := this d i i' j j' hlt hv
      exact Or.inr ⟨r, hr, Place.ext_val hr he⟩
    · refine Or.inl ?_
      obtain rfl : j = j' := Fin.ext (by omega)
      rfl
    · obtain ⟨r, hr, he⟩ := this d i' i j' j hlt hv.symm
      exact Or.inr ⟨r, hr, Place.ext_val hr (he.trans hv.symm)⟩
  intro d i i' j j' hlt he
  have h1 := segOffset_add_le Q hlt
  have h2 := j.2
  have h3 : i.1 < P.count d := by
    have := i'.2
    have := Fin.lt_def.1 hlt
    omega
  refine ⟨⟨d, ⟨i.1, h3⟩⟩, rfl, ?_⟩
  have := segOffset_succ (Q := Q) (x := ⟨d, i⟩) (y := Point.place ⟨d, ⟨i.1, h3⟩⟩) rfl rfl
  omega

/-- The gap after a point of a segment. -/
theorem place_liftPoint (z : Σ x : Place P.count, Fin (segCount Q x)) :
    (liftPoint hQ (segPoint z)).place = liftGap hQ ⟨z.1, z.2.succ⟩ :=
  Place.ext_val (fst_liftPoint_segPoint hQ z) (by
    show (liftPoint hQ (segPoint z)).2.1 + 1 = segOffset Q z.1 + (z.2.1 + 1)
    rw [val_liftPoint_segPoint]
    omega)

/-- The gap before a point of a segment. -/
theorem gapBefore_liftPoint (z : Σ x : Place P.count, Fin (segCount Q x)) :
    (lift hQ).gapBefore (liftPoint hQ (segPoint z)) = liftGap hQ ⟨z.1, z.2.castSucc⟩ :=
  Place.ext_val (fst_liftPoint_segPoint hQ z) (val_liftPoint_segPoint hQ z)

/-- **Faces are walked alike**, but where a segment ends at a point of the pattern the face of
the cut complex follows the cut. -/
theorem nextGap_cases (s : SegGap Q) :
    (∃ t, Q.nextGap (cutGap s) = cutGap t ∧
      (lift hQ).nextGap (liftGap hQ s) = liftGap hQ t) ∨
    ∃ r : Point P.count, r.1 = s.1.1 ∧ liftGap hQ s = pointGap hQ r ∧
      Q.nextGap (cutGap s) = ⟨cutEquiv P (.along r), 0⟩ := by
  obtain ⟨x, j⟩ := s
  by_cases hj : j.1 < segCount Q x
  · refine Or.inl ?_
    obtain ⟨z, hz⟩ := hQ.segPoint_surjective (Q.arc (segPoint ⟨x, ⟨j.1, hj⟩⟩))
    refine ⟨⟨z.1, z.2.succ⟩, ?_, ?_⟩
    · rw [nextGap, dif_pos (show (cutGap ⟨x, j⟩).2.1 < Q.count (cutGap ⟨x, j⟩).1 from hj)]
      exact (congrArg Point.place hz.symm :)
    · have hlt : (liftGap hQ ⟨x, j⟩).2.1 < (lift hQ).count (liftGap hQ ⟨x, j⟩).1 := by
        have := segOffset_add_segCount_le (Q := Q) x
        show segOffset Q x + j.1 < liftCount Q x.1
        omega
      rw [nextGap, dif_pos hlt]
      have he : (⟨(liftGap hQ ⟨x, j⟩).1, ⟨(liftGap hQ ⟨x, j⟩).2.1, hlt⟩⟩ :
          Point (lift hQ).count) = liftPoint hQ (segPoint ⟨x, ⟨j.1, hj⟩⟩) :=
        Point.ext_val (fst_liftPoint_segPoint hQ ⟨x, ⟨j.1, hj⟩⟩).symm
          (val_liftPoint_segPoint hQ ⟨x, ⟨j.1, hj⟩⟩).symm
      rw [he, lift_arc, ← hz]
      exact place_liftPoint hQ z
  · have hjl : j.1 = segCount Q x := by have := j.2; omega
    have hQn : Q.nextGap (cutGap ⟨x, j⟩) = ⟨cutEquiv P (P.cutNext (.seg x)), 0⟩ := by
      rw [nextGap, dif_neg (show ¬ (cutGap ⟨x, j⟩).2.1 < Q.count (cutGap ⟨x, j⟩).1 from hj)]
      exact Place.ext_val (cut_next P _) rfl
    by_cases hi : x.2.1 < P.count x.1
    · refine Or.inr ⟨⟨x.1, ⟨x.2.1, hi⟩⟩, rfl, Place.ext_val rfl ?_, ?_⟩
      · show segOffset Q x + j.1 = segOffset Q (Point.place ⟨x.1, ⟨x.2.1, hi⟩⟩) + 0
        rw [segOffset_succ (x := x) (y := Point.place ⟨x.1, ⟨x.2.1, hi⟩⟩) rfl rfl, hjl,
          Nat.add_zero]
      · rw [hQn]
        exact Place.ext_val (by rw [cutNext, dif_pos hi]) rfl
    · refine Or.inl ⟨⟨⟨C.next x.1, 0⟩, 0⟩, ?_, ?_⟩
      · rw [hQn]
        exact Place.ext_val (by rw [cutNext, dif_neg hi]; rfl) rfl
      · have hxl : x = ⟨x.1, Fin.last _⟩ :=
          Place.ext_val rfl (by have := x.2.2; simp only [Fin.val_last]; omega)
        have htot : segOffset Q x + j.1 = liftCount Q x.1 := by
          rw [hjl, hxl]
          exact segOffset_last _
        have hnlt : ¬ (liftGap hQ ⟨x, j⟩).2.1 < (lift hQ).count (liftGap hQ ⟨x, j⟩).1 := by
          show ¬ segOffset Q x + j.1 < liftCount Q x.1
          omega
        rw [nextGap, dif_neg hnlt]
        refine Place.ext_val rfl ?_
        show 0 = segOffset Q ⟨C.next x.1, 0⟩ + 0
        rw [segOffset_zero]

/-- **Reversing edges commutes with lifting the gaps.** -/
theorem exists_reverseGap {s : SegGap Q} (f : Perm (Fin C.size))
    (hc : ∀ d, P.count (f d) = P.count d) (hl : ∀ d, (lift hQ).count (f d) = (lift hQ).count d)
    (g : Perm (Fin (C.cut P).size)) (hgc : ∀ u, Q.count (g u) = Q.count u)
    (hg : g (cutEquiv P (.seg s.1)) =
      cutEquiv P (.seg ⟨f s.1.1, ⟨P.count s.1.1 - s.1.2.1, by rw [hc]; omega⟩⟩))
    (hseg : ∀ i : Fin (P.count s.1.1 + 1),
      segCount Q ⟨f s.1.1, ⟨P.count s.1.1 - i.1, by rw [hc]; omega⟩⟩ = segCount Q ⟨s.1.1, i⟩) :
    ∃ t, cutGap t = Q.reverseGap g hgc (cutGap s) ∧
      liftGap hQ t = (lift hQ).reverseGap f hl (liftGap hQ s) := by
  obtain ⟨⟨d, i⟩, j⟩ := s
  dsimp only at hg hseg ⊢
  have hcount := hseg i
  obtain ⟨-, hsum⟩ := segCount_reverse hc d hseg
  have hsum := hsum i
  refine ⟨⟨⟨f d, ⟨P.count d - i.1, by rw [hc]; omega⟩⟩,
    ⟨segCount Q ⟨d, i⟩ - j.1, by rw [hcount]; omega⟩⟩, Place.ext_val hg.symm rfl,
    Place.ext_val rfl ?_⟩
  have := j.2
  show segOffset Q _ + (segCount Q ⟨d, i⟩ - j.1) = liftCount Q d - (segOffset Q ⟨d, i⟩ + j.1)
  dsimp only at hsum ⊢
  omega

/-- Reversing edges carries the gap of a point of the pattern to that of its other side. -/
theorem pointGap_reversePoint (f : Perm (Fin C.size)) (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, P.count (f d) = P.count d) (hl : ∀ d, (lift hQ).count (f d) = (lift hQ).count d)
    {r : Point P.count} (hr : f r.1 ≠ r.1)
    (hseg : ∀ i : Fin (P.count r.1 + 1),
      segCount Q ⟨f r.1, ⟨P.count r.1 - i.1, by rw [hc]; omega⟩⟩ = segCount Q ⟨r.1, i⟩) :
    pointGap hQ (reversePoint f hf hc r) = (lift hQ).reverseGap f hl (pointGap hQ r) := by
  obtain ⟨d, i⟩ := r
  obtain ⟨-, hsum⟩ := segCount_reverse hc d hseg
  have hsum := hsum i.castSucc
  have hsucc := segOffset_succ (Q := Q) (x := ⟨d, i.castSucc⟩) (y := Point.place ⟨d, i⟩) rfl rfl
  refine Place.ext_val (fst_reversePoint f hf hc _) ?_
  have he : (reversePoint f hf hc ⟨d, i⟩).place =
      (⟨f d, ⟨P.count d - i.castSucc.1, by rw [hc]; omega⟩⟩ : Place P.count) := by
    refine Place.ext_val (fst_reversePoint f hf hc _) ?_
    show (reversePoint f hf hc ⟨d, i⟩).2.1 + 1 = P.count d - i.1
    rw [val_reversePoint hf hc hr]
    have := i.2
    simp only
    omega
  show segOffset Q (reversePoint f hf hc ⟨d, i⟩).place + 0 =
    liftCount Q d - (segOffset Q (Point.place ⟨d, i⟩) + 0)
  rw [he]
  omega

variable (hs : C.HasSteadyBridges)
include hs

/-- The segments seen from the other lake at their edge. -/
theorem segCount_boundaryMate {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (i : Fin (P.count d + 1)) :
    segCount Q ⟨C.boundaryMate d, ⟨P.count d - i.1, by rw [P.count_boundaryMate]; omega⟩⟩ =
      segCount Q ⟨d, i⟩ := by
  rw [segCount, segCount, ← P.boundaryMate_seg hs (x := ⟨d, i⟩) hd rfl rfl,
    Q.count_boundaryMate]

/-- The other lake at an edge commutes with lifting the gaps. -/
theorem exists_mateGap {s : SegGap Q} (hd : C.kind s.1.1 ≠ .glued) :
    ∃ t, cutGap t = Q.mateGap (cutGap s) ∧ liftGap hQ t = (lift hQ).mateGap (liftGap hQ s) :=
  exists_reverseGap hQ C.boundaryMate P.count_boundaryMate (lift hQ).count_boundaryMate
    (C.cut P).boundaryMate Q.count_boundaryMate (P.boundaryMate_seg hs hd rfl rfl)
    (segCount_boundaryMate hs hd)

/-- The gap of a point seen from the other lake. -/
theorem pointGap_matePoint {r : Point P.count} (hr : C.kind r.1 ≠ .glued) :
    pointGap hQ (P.matePoint r) = (lift hQ).mateGap (pointGap hQ r) :=
  pointGap_reversePoint hQ C.boundaryMate boundaryMate_boundaryMate P.count_boundaryMate
    (lift hQ).count_boundaryMate (boundaryMate_ne hr) (segCount_boundaryMate hs hr)

omit hs

/-- The first segments at one vertex of the complex are at one vertex of the cut complex. -/
theorem vertexSetoid_seg_zero_iff {d e : Fin C.size} :
    (C.cut P).vertexSetoid (cutEquiv P (.seg ⟨d, 0⟩)) (cutEquiv P (.seg ⟨e, 0⟩)) ↔
      C.vertexSetoid d e := by
  classical
  constructor
  · let τ : P.CutDart → Option (Quotient C.vertexSetoid) := fun u => match u with
      | .seg x => if x.2.1 = 0 then some ⟦x.1⟧ else none
      | _ => none
    have key : ∀ u v, (C.cut P).vertexSetoid u v →
        τ ((cutEquiv P).symm u) = τ ((cutEquiv P).symm v) := by
      intro u v h
      induction h with
      | rel a b hab =>
        obtain ⟨w, rfl⟩ := (cutEquiv P).surjective a
        rcases hab with rfl | ⟨hk, rfl⟩
        · rw [cut_rot, symm_apply_apply, symm_apply_apply]
          rcases w with x | p | p
          · by_cases hx : x.2.1 = 0
            · have e1 : P.cutNext (P.cutFlip (.seg x)) = .seg ⟨C.rot x.1, 0⟩ :=
                P.cutNext_seg_eq_seg (by simp [hx, P.count_flip]) (C.next_flip x.1).symm rfl
              rw [e1]
              simp only [τ, hx, if_true, Fin.val_zero]
              exact congrArg some (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl)))
            · simp only [cutFlip, cutNext]
              rw [dif_pos (by
                have := x.2.2
                rw [P.count_flip]
                omega)]
              simp [τ, Fin.val_eq_zero_iff.not.1 hx]
          · simp [τ, cutFlip, cutNext]
          · simp [τ, cutFlip, cutNext, Point.place]
        · rw [cut_kind] at hk
          rw [cut_glue, cut_next, symm_apply_apply, symm_apply_apply]
          rcases w with x | p | p
          · replace hk : C.kind x.1 = .glued := hk
            by_cases hx : x.2.1 = 0
            · have e1 : P.cutNext (P.cutGlue (.seg x)) = .seg ⟨C.next (C.glue x.1), 0⟩ := by
                rw [cutGlue, if_pos hk]
                exact P.cutNext_seg_eq_seg (by simp [hx, P.count_glue]) rfl rfl
              rw [e1]
              simp only [τ, hx, if_true, Fin.val_zero]
              exact congrArg some (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)))
            · simp only [cutGlue, if_pos hk, cutNext]
              rw [dif_pos (by
                have := x.2.2
                rw [P.count_glue]
                omega)]
              simp [τ, Fin.val_eq_zero_iff.not.1 hx]
          · replace hk : C.kind p.1 = .glued := hk
            simp [τ, cutGlue, if_pos hk, cutNext, Point.place]
          · cases hk
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    intro h
    have := key _ _ h
    simp only [symm_apply_apply, τ, Fin.val_zero, if_true] at this
    exact Quotient.exact (Option.some.inj this)
  · intro h
    induction h with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ?_
      rcases hab with rfl | ⟨hk, rfl⟩
      · refine Or.inl (Eq.trans ?_ (cut_rot P _).symm)
        refine congrArg (cutEquiv P) (Eq.symm ?_)
        simp only [cutFlip]
        exact P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip a).symm rfl
      · refine Or.inr ⟨(cut_kind P _).trans hk, ?_⟩
        rw [cut_glue, cut_next, cutGlue, if_pos (show C.kind a = .glued from hk)]
        exact congrArg (cutEquiv P)
          (P.cutNext_seg_eq_seg (by simp [P.count_glue]) rfl rfl).symm
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
