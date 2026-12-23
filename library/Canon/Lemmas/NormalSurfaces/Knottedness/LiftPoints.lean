/-
Points of surfaces of the cut complex, seen in the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.FaceWalk
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful
import Mathlib.Algebra.BigOperators.Fin

/-!
# Points on the segments of a cut

A surface in the complex cut along a pattern that has no point on the sides of the cuts has its
points on segments of old edges. So they are points of the complex, and on the rim of an old
region they come in the order of their gaps.

## Main definitions

* `PatternedComplex.Pattern.IsOnSegments`: no points on the sides of the cuts.
* `PatternedComplex.Pattern.liftPoint`: a point as a point of the complex.

## Main results

* `PatternedComplex.Pattern.gapPos_lt_gapPos`, `PatternedComplex.Pattern.rimPos_liftPoint_lt`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

/-- The iterates of the next dart of the cut complex. -/
theorem iterate_cut_next (u : P.CutDart) (n : ℕ) :
    (C.cut P).next^[n] (cutEquiv P u) = cutEquiv P (P.cutNext^[n] u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, cut_next, ih, ← iterate_succ_apply]

/-- A segment leads to the segment at the next gap of its face in one step or in two, with no
segment in between. -/
theorem cutNext_seg_cases (x : Place P.count) :
    P.cutNext (.seg x) = .seg (P.nextGap x) ∨
      ∃ p, P.cutNext (.seg x) = .along p ∧ P.cutNext (.along p) = .seg (P.nextGap x) := by
  unfold nextGap
  by_cases h : x.2.1 < P.count x.1
  · rw [dif_pos h]
    exact Or.inr ⟨⟨x.1, ⟨x.2.1, h⟩⟩, by rw [cutNext, dif_pos h], rfl⟩
  · rw [dif_neg h]
    exact Or.inl (by rw [cutNext, dif_neg h])

/-- Segments met along a rim of the cut complex are gaps of one face. -/
theorem exists_iterate_nextGap {x y : Place P.count} {n : ℕ}
    (h : P.cutNext^[n] (.seg x) = .seg y) : ∃ k, P.nextGap^[k] x = y := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    match n, h with
    | 0, h =>
      injection h with h
      exact ⟨0, h⟩
    | n + 1, h =>
      rw [iterate_succ_apply] at h
      rcases cutNext_seg_cases x with e | ⟨p, e, e'⟩
      · rw [e] at h
        obtain ⟨k, hk⟩ := ih n (by omega) h
        exact ⟨k + 1, by rw [iterate_succ_apply, hk]⟩
      · match n, h with
        | 0, h =>
          rw [e] at h
          simp at h
        | n + 1, h =>
          rw [e, iterate_succ_apply, e'] at h
          obtain ⟨k, hk⟩ := ih n (by omega) h
          exact ⟨k + 1, by rw [iterate_succ_apply, hk]⟩

/-- The gaps of one face begin segments of one region of the cut complex. -/
theorem sameRegion_iterate_nextGap (x : Place P.count) (k : ℕ) :
    (C.cut P).SameRegion (cutEquiv P (.seg x)) (cutEquiv P (.seg (P.nextGap^[k] x))) := by
  induction k with
  | zero => exact Perm.SameCycle.refl _ _
  | succ k ih =>
    refine ih.trans ?_
    rw [iterate_succ_apply']
    rcases cutNext_seg_cases (P.nextGap^[k] x) with e | ⟨p, e, e'⟩
    · exact ⟨1, by rw [zpow_one, cut_next, e]⟩
    · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply,
        cut_next, cut_next, e, e']⟩

/-- A gap comes back along its face. -/
theorem exists_iterate_nextGap_symm (x : Place P.count) (k : ℕ) :
    ∃ j, P.nextGap^[j] (P.nextGap^[k] x) = x := by
  obtain ⟨n, hn⟩ := (sameRegion_iterate_nextGap x k).symm.exists_nat_pow_eq
  rw [Perm.coe_pow, iterate_cut_next] at hn
  exact exists_iterate_nextGap ((cutEquiv P).injective hn)

/-- The position of a gap along the rim from a dart. -/
noncomputable def gapPos (d : Fin C.size) (x : Place P.count) : ℕ :=
  rimOffset P.count d (dartDist d x.1) + x.2.1

/-- The place at the position of a gap is the gap. -/
theorem rimPlace_gapPos {d : Fin C.size} {x : Place P.count} (h : C.SameRegion d x.1) :
    rimPlace P.count d (gapPos d x) = x :=
  (rimPlace_offset_add d _ _ (by rw [(dartDist_spec h).2]; exact Nat.le_of_lt_succ x.2.2)).trans
    (Place.ext_val (dartDist_spec h).2 rfl)

/-- The position of a gap is below the length of the rim. -/
theorem gapPos_lt {d : Fin C.size} {x : Place P.count} (h : C.SameRegion d x.1) :
    gapPos d x < rimLength P.count d :=
  rimOffset_add_lt (dartDist_spec h).1
    (by rw [(dartDist_spec h).2]; exact Nat.le_of_lt_succ x.2.2)

/-- Gaps with one position are equal. -/
theorem gapPos_injective {d : Fin C.size} {x y : Place P.count} (hx : C.SameRegion d x.1)
    (hy : C.SameRegion d y.1) (h : gapPos d x = gapPos d y) : x = y := by
  rw [← rimPlace_gapPos hx, h, rimPlace_gapPos hy]

/-- A point is a point on the rim of a region from a dart at a position. -/
def IsPointPos (P : C.Pattern) (d : Fin C.size) (a : ℕ) : Prop :=
  ∃ r : Point P.count, C.SameRegion d r.1 ∧ rimPos d r = a

open Classical in
/-- The chords of a region in positions from a dart. -/
noncomputable def chordSystem (P : C.Pattern) (d : Fin C.size) :
    ChordSystem (rimLength P.count d) where
  isPoint a := decide (IsPointPos P d a)
  mate a := if h : IsPointPos P d a then rimPos d (P.arc h.choose) else a
  bounds a h := by
    obtain ⟨r, hr, rfl⟩ := of_decide_eq_true h
    exact ⟨by simp only [rimPos]; omega, rimPos_lt hr⟩
  isPoint_mate a h := by
    have h' := of_decide_eq_true h
    rw [dif_pos h']
    exact decide_eq_true ⟨_, h'.choose_spec.1.trans (P.sameRegion_arc _), rfl⟩
  mate_mate a h := by
    have h' := of_decide_eq_true h
    have hs : C.SameRegion d (P.arc h'.choose).1 := h'.choose_spec.1.trans (P.sameRegion_arc _)
    have h'' : IsPointPos P d (rimPos d (P.arc h'.choose)) := ⟨_, hs, rfl⟩
    rw [dif_pos h', dif_pos h'', eq_of_rimPos_eq h''.choose_spec.1 hs h''.choose_spec.2, P.arc_arc,
      h'.choose_spec.2]
  mate_ne a h := by
    have h' := of_decide_eq_true h
    rw [dif_pos h']
    intro e
    exact P.arc_ne _ (eq_of_rimPos_eq (h'.choose_spec.1.trans (P.sameRegion_arc _))
      h'.choose_spec.1 (e.trans h'.choose_spec.2.symm))
  noncrossing a c ha hc hac hcm := by
    have ha' := of_decide_eq_true ha
    have hc' := of_decide_eq_true hc
    rw [dif_pos ha'] at hcm ⊢
    rw [dif_pos hc']
    obtain ⟨hr, hra⟩ := ha'.choose_spec
    obtain ⟨hs, hsc⟩ := hc'.choose_spec
    have h1 := (between_place_iff hr (hr.trans (P.sameRegion_arc _)) hs).2
      (Or.inl ⟨by omega, by omega⟩)
    rcases (between_place_iff hr (hr.trans (P.sameRegion_arc _))
      (hs.trans (P.sameRegion_arc _))).1 (P.between_arc _ _ h1) with h | h <;> omega

/-- The next gap of a face, in positions. -/
theorem chordSystem_step {d : Fin C.size} {x : Place P.count} (hx : C.SameRegion d x.1) :
    C.SameRegion d (P.nextGap x).1 ∧
      (chordSystem P d).step (gapPos d x) = gapPos d (P.nextGap x) := by
  classical
  unfold nextGap ChordSystem.step
  by_cases h : x.2.1 < P.count x.1
  · have hqa : C.SameRegion d (P.arc ⟨x.1, ⟨x.2.1, h⟩⟩).1 :=
      hx.trans (P.sameRegion_arc ⟨x.1, ⟨x.2.1, h⟩⟩)
    have hpos : rimPos d (⟨x.1, ⟨x.2.1, h⟩⟩ : Point P.count) = gapPos d x + 1 := by
      simp only [rimPos, gapPos]
      omega
    have hp : IsPointPos P d (gapPos d x + 1) := ⟨⟨x.1, ⟨x.2.1, h⟩⟩, hx, hpos⟩
    rw [dif_pos h, if_pos (show (chordSystem P d).isPoint _ = true from decide_eq_true hp)]
    refine ⟨hqa, ?_⟩
    change (if h : IsPointPos P d _ then rimPos d (P.arc h.choose) else _) = _
    rw [dif_pos hp, eq_of_rimPos_eq hp.choose_spec.1 (q := ⟨x.1, ⟨x.2.1, h⟩⟩) hx
      (hp.choose_spec.2.trans hpos.symm)]
    simp only [rimPos, gapPos, Point.place, Fin.val_succ]
  · have hxi : x.2.1 = P.count x.1 := by omega
    have hn : C.SameRegion d (C.next x.1) := hx.apply_right
    rw [dif_neg h]
    refine ⟨hn, ?_⟩
    obtain ⟨hk, hke⟩ := dartDist_spec hx
    have hg : gapPos d x + 1 = rimOffset P.count d (dartDist d x.1 + 1) := by
      rw [gapPos, rimOffset_succ, hke, hxi]
      omega
    have hnp : ¬ (chordSystem P d).isPoint (gapPos d x + 1) = true := by
      intro hp
      obtain ⟨r, hr, e⟩ := of_decide_eq_true hp
      have h1 := rimPlace_rimPos hr
      rw [e, hg, ← Nat.add_zero (rimOffset _ _ _),
        rimPlace_offset_add d _ 0 (Nat.zero_le _)] at h1
      simpa [Point.place] using congrArg (fun y : Place P.count => y.2.1) h1
    rw [if_neg hnp]
    obtain ⟨hk', hke'⟩ := dartDist_spec hn
    rcases (Nat.succ_le_of_lt hk).eq_or_lt with hlast | hlt
    · have hnd : C.next x.1 = d := by
        conv_lhs => rw [← hke]
        rw [← iterate_succ_apply' C.next, hlast, iterate_minimalPeriod]
      rw [if_neg (by rw [hg, ← Nat.succ_eq_add_one, hlast, rimLength]; exact lt_irrefl _)]
      simp [gapPos, hnd, dartDist_self]
    · have hd : dartDist d (C.next x.1) = dartDist d x.1 + 1 :=
        iterate_injOn_Iio_minimalPeriod hk' hlt
          (by simp only [hke', iterate_succ_apply', hke])
      have := gapPos_lt (P := P) (x := ⟨C.next x.1, 0⟩) hn
      simp only [gapPos, hd, Fin.val_zero, Nat.add_zero] at this
      rw [if_pos (hg ▸ this), hg]
      simp only [gapPos, hd, Fin.val_zero, Nat.add_zero]

/-- The gaps of a face, in positions. -/
theorem chordSystem_iterate_step {d : Fin C.size} {x : Place P.count} (hx : C.SameRegion d x.1)
    (k : ℕ) : C.SameRegion d (P.nextGap^[k] x).1 ∧
      (chordSystem P d).step^[k] (gapPos d x) = gapPos d (P.nextGap^[k] x) := by
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih =>
    simp only [iterate_succ_apply', ih.2]
    exact chordSystem_step ih.1

/-- In positions every gap comes back along its face. -/
theorem chordSystem_periodic (d : Fin C.size) {n : ℕ} (hn : n < rimLength P.count d) (k : ℕ) :
    ∃ j, (chordSystem P d).step^[j] ((chordSystem P d).step^[k] n) = n := by
  set x := rimPlace P.count d n with hxn
  have hx : C.SameRegion d x.1 := sameRegion_iterate_succPlace ⟨d, 0⟩ n
  have hpos : gapPos d x = n := rimPlace_injOn d (gapPos_lt hx) hn (rimPlace_gapPos hx)
  obtain ⟨j, hj⟩ := exists_iterate_nextGap_symm x k
  refine ⟨j, ?_⟩
  rw [← hpos, (chordSystem_iterate_step hx k).2,
    (chordSystem_iterate_step (chordSystem_iterate_step hx k).1 j).2, hj]

variable (Q : (C.cut P).Pattern)

/-- No point lies on the side of a cut. -/
def IsOnSegments : Prop :=
  ∀ p : Point P.count, Q.count (cutEquiv P (.along p)) = 0

/-- The number of points on a segment. -/
noncomputable def segCount (x : Place P.count) : ℕ :=
  Q.count (cutEquiv P (.seg x))

/-- The number of points on an old edge. -/
noncomputable def liftCount (d : Fin C.size) : ℕ :=
  ∑ i, segCount Q ⟨d, i⟩

/-- The number of points on the earlier segments of the edge. -/
noncomputable def segOffset (x : Place P.count) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (P.count x.1 + 1) => i < x.2), segCount Q ⟨x.1, i⟩

/-- An earlier segment comes wholly before a later one. -/
theorem segOffset_add_le {d : Fin C.size} {i j : Fin (P.count d + 1)} (h : i < j) :
    segOffset Q ⟨d, i⟩ + segCount Q ⟨d, i⟩ ≤ segOffset Q ⟨d, j⟩ := by
  rw [segOffset, segOffset, Nat.add_comm,
    ← Finset.sum_insert (a := i) (f := fun l => segCount Q ⟨d, l⟩) (by simp)]
  exact Finset.sum_le_sum_of_subset fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rcases hl with rfl | hl
    · exact h
    · exact hl.trans h

variable {Q}

/-- The sides of the cuts seen from the new lakes have no points either. -/
theorem IsOnSegments.count_beside (hQ : IsOnSegments Q) (p : Point P.count) :
    Q.count (cutEquiv P (.beside p)) = 0 := by
  rw [← hQ p, ← Q.count_flip (cutEquiv P (.along p)), cut_flip]
  rfl

/-- The point with a number on a segment. -/
noncomputable def segPoint (x : Σ x : Place P.count, Fin (segCount Q x)) : Point Q.count :=
  ⟨cutEquiv P (.seg x.1), x.2⟩

/-- Points on segments are told apart. -/
theorem segPoint_injective : Injective (segPoint (Q := Q)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  obtain rfl : x = y := by
    injection (cutEquiv P).injective (congrArg Sigma.fst h :)
  have hij : i = j := Fin.ext (congrArg (fun p : Point Q.count => p.2.1) h :)
  rw [hij]

/-- Every point is on a segment. -/
theorem IsOnSegments.segPoint_surjective (hQ : IsOnSegments Q) :
    Surjective (segPoint (Q := Q)) := by
  rintro ⟨u, i⟩
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective u
  rcases v with x | p | p
  · exact ⟨⟨x, i⟩, rfl⟩
  · exact (i.cast (hQ p)).elim0
  · exact (i.cast (hQ.count_beside p)).elim0

variable (hQ : IsOnSegments Q)

/-- A point of the cut complex as a point of the complex. -/
noncomputable def liftPoint : Point Q.count ≃ Point (liftCount Q) :=
  (Equiv.ofBijective _ ⟨segPoint_injective, hQ.segPoint_surjective⟩).symm.trans
    ((Equiv.sigmaAssoc fun d (i : Fin (P.count d + 1)) => Fin (segCount Q ⟨d, i⟩)).trans
      (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv))

/-- The point of the complex at a point of a segment. -/
theorem liftPoint_segPoint (x : Σ x : Place P.count, Fin (segCount Q x)) :
    liftPoint hQ (segPoint x) =
      ⟨x.1.1, finSigmaFinEquiv (n := fun i => segCount Q ⟨x.1.1, i⟩) ⟨x.1.2, x.2⟩⟩ := by
  simp only [liftPoint, Equiv.trans_apply]
  rw [show (Equiv.ofBijective _ ⟨segPoint_injective, hQ.segPoint_surjective⟩).symm (segPoint x) = x
    from Equiv.ofBijective_symm_apply_apply _ _ x]
  rfl

/-- The dart of a lifted point. -/
@[simp]
theorem fst_liftPoint_segPoint (x : Σ x : Place P.count, Fin (segCount Q x)) :
    (liftPoint hQ (segPoint x)).1 = x.1.1 := by
  rw [liftPoint_segPoint]

/-- The number of a lifted point. -/
theorem val_liftPoint_segPoint (x : Σ x : Place P.count, Fin (segCount Q x)) :
    (liftPoint hQ (segPoint x)).2.1 = segOffset Q x.1 + x.2.1 := by
  rw [liftPoint_segPoint]
  show ((finSigmaFinEquiv (n := fun i => segCount Q ⟨x.1.1, i⟩) ⟨x.1.2, x.2⟩ : Fin _) : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  congr 1
  refine Finset.sum_bij (fun i _ => Fin.castLE x.1.2.2.le i) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun l hl => ?_) fun i _ => rfl
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Fin.lt_def.2 i.2⟩
  · exact Fin.castLE_injective _ h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact ⟨⟨l.1, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Reversing an edge reverses the points of its segments and keeps their number. -/
theorem segCount_reverse {f : Perm (Fin C.size)} (hc : ∀ d, P.count (f d) = P.count d)
    (d : Fin C.size) (hd : ∀ i : Fin (P.count d + 1),
      segCount Q ⟨f d, ⟨P.count d - i.1, by rw [hc]; omega⟩⟩ = segCount Q ⟨d, i⟩) :
    (liftCount Q) (f d) = (liftCount Q) d ∧ ∀ i : Fin (P.count d + 1),
      segOffset Q ⟨f d, ⟨P.count d - i.1, by rw [hc]; omega⟩⟩ + segCount Q ⟨d, i⟩ +
        segOffset Q ⟨d, i⟩ = (liftCount Q) d := by
  have hcd := hc d
  let e : Fin (P.count d + 1) ≃ Fin (P.count (f d) + 1) :=
    { toFun := fun i => ⟨P.count d - i.1, by omega⟩
      invFun := fun i => ⟨P.count d - i.1, by omega⟩
      left_inv := fun i => Fin.ext (by simp only; omega)
      right_inv := fun i => Fin.ext (by simp only; omega) }
  refine ⟨(Fintype.sum_equiv e _ _ fun i => (hd i).symm).symm, fun i => ?_⟩
  have h1 : segOffset Q ⟨f d, ⟨P.count d - i.1, by omega⟩⟩ =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (P.count d + 1) => i < l), segCount Q ⟨d, l⟩ := by
    refine (Finset.sum_equiv e (fun l => ?_) fun l _ => (hd l).symm).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    show i.1 < l.1 ↔ P.count d - l.1 < P.count d - i.1
    omega
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun l : Fin (P.count d + 1) => l < i) fun l => segCount Q ⟨d, l⟩
  have hins : Finset.univ.filter (fun l : Fin (P.count d + 1) => ¬ l < i) =
      insert i (Finset.univ.filter fun l => i < l) := by
    ext l
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => (h.eq_or_lt).imp (fun e => e.symm) id,
      fun h => h.elim (fun e => e.ge) le_of_lt⟩
  rw [hins, Finset.sum_insert (by simp)] at hsplit
  rw [h1, liftCount, ← hsplit, segOffset]
  simp only
  omega

/-- The segments of an edge seen from the other region of its cell. -/
theorem segCount_flip (d : Fin C.size) (i : Fin (P.count d + 1)) :
    segCount Q ⟨C.flip d, ⟨P.count d - i.1, by rw [P.count_flip]; omega⟩⟩ = segCount Q ⟨d, i⟩ := by
  rw [segCount, segCount, ← Q.count_flip (cutEquiv P (.seg ⟨d, i⟩)), cut_flip]
  rfl

/-- The segments of a glued edge seen from the other region. -/
theorem segCount_glue (d : Fin C.size) (hd : C.kind d = .glued) (i : Fin (P.count d + 1)) :
    segCount Q ⟨C.glue d, ⟨P.count d - i.1, by rw [P.count_glue]; omega⟩⟩ = segCount Q ⟨d, i⟩ := by
  rw [segCount, segCount, ← Q.count_glue (cutEquiv P (.seg ⟨d, i⟩)), cut_glue]
  simp only [cutGlue, hd, if_true]

variable (Q)

/-- An old edge has one number of points. -/
theorem liftCount_flip (d : Fin C.size) : (liftCount Q) (C.flip d) = (liftCount Q) d :=
  (segCount_reverse P.count_flip d (segCount_flip d)).1

/-- Glued old edges have one number of points. -/
theorem liftCount_glue (d : Fin C.size) : (liftCount Q) (C.glue d) = (liftCount Q) d := by
  by_cases hd : C.kind d = .glued
  · exact (segCount_reverse P.count_glue d (segCount_glue d hd)).1
  · rw [C.glue_eq_self hd]

variable {Q}

/-- Reversing commutes with the lift. -/
theorem liftPoint_reversePoint (f : Perm (Fin C.size)) (hf : ∀ d, f (f d) = d)
    (hl : ∀ d, (liftCount Q) (f d) = (liftCount Q) d) (hc : ∀ d, P.count (f d) = P.count d)
    (g : Perm (Fin (C.cut P).size)) (hg : ∀ u, g (g u) = u) (hgc : ∀ u, Q.count (g u) = Q.count u)
    (x : Σ x : Place P.count, Fin (segCount Q x))
    (hfix : f x.1.1 = x.1.1 → g (cutEquiv P (.seg x.1)) = cutEquiv P (.seg x.1))
    (hmove : f x.1.1 ≠ x.1.1 → g (cutEquiv P (.seg x.1)) =
      cutEquiv P (.seg ⟨f x.1.1, ⟨P.count x.1.1 - x.1.2.1, by rw [hc]; omega⟩⟩))
    (hseg : f x.1.1 ≠ x.1.1 → ∀ i : Fin (P.count x.1.1 + 1),
      segCount Q ⟨f x.1.1, ⟨P.count x.1.1 - i.1, by rw [hc]; omega⟩⟩ = segCount Q ⟨x.1.1, i⟩) :
    liftPoint hQ (reversePoint g hg hgc (segPoint x)) =
      reversePoint f hf hl (liftPoint hQ (segPoint x)) := by
  by_cases h : f x.1.1 = x.1.1
  · rw [reversePoint_apply_of_eq (p := segPoint x) (hfix h),
      reversePoint_apply_of_eq (by rw [fst_liftPoint_segPoint]; exact h)]
  · obtain ⟨-, hsum⟩ := segCount_reverse hc x.1.1 (hseg h)
    have hg' := hmove h
    have hx2 := x.2.2
    have hcount : segCount Q ⟨f x.1.1, ⟨P.count x.1.1 - x.1.2.1, by rw [hc]; omega⟩⟩ =
        segCount Q x.1 := hseg h x.1.2
    have hrev : reversePoint g hg hgc (segPoint x) =
        segPoint ⟨⟨f x.1.1, ⟨P.count x.1.1 - x.1.2.1, by rw [hc]; omega⟩⟩,
          ⟨segCount Q x.1 - 1 - x.2.1, by omega⟩⟩ := by
      have hne : g (segPoint x).1 ≠ (segPoint x).1 := fun e => by
        rw [show (segPoint x).1 = cutEquiv P (.seg x.1) from rfl, hg'] at e
        injection (cutEquiv P).injective e with e
        exact h (congrArg Sigma.fst e)
      rw [reversePoint_apply_of_ne hne]
      refine Point.ext_val hg' ?_
      rfl
    have hne : f (liftPoint hQ (segPoint x)).1 ≠ (liftPoint hQ (segPoint x)).1 := by
      rw [fst_liftPoint_segPoint]
      exact h
    rw [hrev, reversePoint_apply_of_ne hne]
    refine Point.ext_val (by simp) ?_
    simp only [val_liftPoint_segPoint, fst_liftPoint_segPoint]
    have h1 := hsum x.1.2
    change _ + segCount Q x.1 + segOffset Q x.1 = _ at h1
    omega

include hQ in
/-- The lift commutes with flipping. -/
theorem liftPoint_flipPoint (p : Point Q.count) :
    liftPoint hQ (Q.flipPoint p) =
      reversePoint C.flip C.flip_flip (liftCount_flip Q) (liftPoint hQ p) := by
  obtain ⟨x, rfl⟩ := hQ.segPoint_surjective p
  refine liftPoint_reversePoint hQ C.flip C.flip_flip _ P.count_flip _ _ _ x
    (fun e => absurd e (C.flip_ne _)) (fun _ => ?_) fun _ i => segCount_flip _ i
  rw [cut_flip]
  rfl

include hQ in
/-- The lift commutes with gluing. -/
theorem liftPoint_gluePoint (p : Point Q.count) :
    liftPoint hQ (Q.gluePoint p) =
      reversePoint C.glue C.glue_glue (liftCount_glue Q) (liftPoint hQ p) := by
  obtain ⟨x, rfl⟩ := hQ.segPoint_surjective p
  refine liftPoint_reversePoint hQ C.glue C.glue_glue _ P.count_glue _ _ _ x (fun e => ?_)
    (fun h => ?_) fun h i => segCount_glue _ ((C.glue_ne_iff _).1 h) i
  · have hk : ¬ C.kind x.1.1 = .glued := fun hk => (C.glue_ne_iff _).2 hk e
    rw [cut_glue]
    simp only [cutGlue, hk, if_false]
  · rw [cut_glue]
    simp only [cutGlue, (C.glue_ne_iff _).1 h, if_true]

include hQ in
/-- Points of one region of the cut complex lie in one old region. -/
theorem sameRegion_liftPoint {p q : Point Q.count} (h : (C.cut P).SameRegion p.1 q.1) :
    C.SameRegion (liftPoint hQ p).1 (liftPoint hQ q).1 := by
  obtain ⟨x, rfl⟩ := hQ.segPoint_surjective p
  obtain ⟨y, rfl⟩ := hQ.segPoint_surjective q
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow, show (segPoint x).1 = cutEquiv P (.seg x.1) from rfl, iterate_cut_next] at hn
  have := (P.sameRegion_origin_iterate (u := .seg x.1) (by simp) n).1
  rw [(cutEquiv P).injective hn] at this
  simpa [origin] using this

/-- On a face, from its first gap, the order of the cut complex gives the order of the gaps. -/
theorem gapPos_lt_gapPos {d : Fin C.size} {x y z : Place P.count} (hx : C.SameRegion d x.1)
    (hmin : ∀ k, gapPos d x ≤ gapPos d (P.nextGap^[k] x)) :
    ∀ {n n' : ℕ}, n < n' → n' < minimalPeriod (C.cut P).next (cutEquiv P (.seg x)) →
      P.cutNext^[n] (.seg x) = .seg y → P.cutNext^[n'] (.seg x) = .seg z →
      gapPos d y < gapPos d z := by
  intro n n' hnn'
  induction hk : n' - n using Nat.strong_induction_on generalizing n y with
  | _ m ih =>
    intro hper hy hz
    obtain ⟨k, hky⟩ := exists_iterate_nextGap hy
    have hyd := (chordSystem_iterate_step hx k).1
    rw [hky] at hyd
    obtain ⟨t, ht, ht', hty⟩ : ∃ t, 0 < t ∧ t + n ≤ n' ∧
        P.cutNext^[t + n] (.seg x) = .seg (P.nextGap y) := by
      rcases cutNext_seg_cases y with e | ⟨p, e, e'⟩
      · exact ⟨1, one_pos, by omega, by rw [Nat.add_comm, iterate_succ_apply', hy, e]⟩
      · refine ⟨2, two_pos, ?_, ?_⟩
        · by_contra hlt
          rw [show n' = n + 1 by omega, iterate_succ_apply', hy, e] at hz
          simp at hz
        · rw [show 2 + n = n + 1 + 1 by omega, iterate_succ_apply', iterate_succ_apply', hy, e, e']
    have hstep : gapPos d y < gapPos d (P.nextGap y) := by
      have hmin' : ∀ i, gapPos d x ≤ (chordSystem P d).step^[i] (gapPos d x) := fun i =>
        (hmin i).trans_eq (chordSystem_iterate_step hx i).2.symm
      rcases (chordSystem P d).step_gt_or_eq (gapPos_lt hx) hmin' k with h | h
      · rwa [(chordSystem_iterate_step hx k).2, (chordSystem_iterate_step hx (k + 1)).2,
          iterate_succ_apply', hky] at h
      · exfalso
        rw [(chordSystem_iterate_step hx (k + 1)).2, iterate_succ_apply', hky] at h
        have hxy : P.nextGap y = x := gapPos_injective (chordSystem_step hyd).1 hx h
        rw [hxy] at hty
        have e : (C.cut P).next^[t + n] (cutEquiv P (.seg x)) = cutEquiv P (.seg x) := by
          rw [iterate_cut_next, hty]
        have := iterate_injOn_Iio_minimalPeriod (f := (C.cut P).next) (x := cutEquiv P (.seg x))
          (show t + n < _ by omega) (show 0 < _ by omega) (by simpa using e)
        omega
    rcases eq_or_lt_of_le ht' with e | hlt
    · rw [e, hz] at hty
      injection hty with hty
      rwa [hty]
    · exact hstep.trans (ih (n' - (t + n)) (by omega) hlt rfl hper hty hz)

include hQ in
/-- Points in the order of their gaps are in the order of the rim. -/
theorem rimPos_liftPoint_lt {d : Fin C.size} {x y : Σ x : Place P.count, Fin (segCount Q x)}
    (hx : C.SameRegion d x.1.1) (hy : C.SameRegion d y.1.1)
    (h : gapPos d x.1 < gapPos d y.1 ∨ x.1 = y.1 ∧ x.2.1 < y.2.1) :
    rimPos d (liftPoint hQ (segPoint x)) < rimPos d (liftPoint hQ (segPoint y)) := by
  obtain ⟨⟨d₁, i⟩, a⟩ := x
  obtain ⟨⟨d₂, j⟩, b⟩ := y
  dsimp only at hx hy h
  rcases h with h | ⟨he, hab⟩
  · rcases lt_trichotomy (dartDist d d₁) (dartDist d d₂) with hlt | heq | hgt
    · exact rimPos_lt_rimPos_of_dartDist_lt (by simpa using hx) (by simpa using hlt)
    · obtain rfl : d₁ = d₂ := by rw [← (dartDist_spec hx).2, heq, (dartDist_spec hy).2]
      simp only [gapPos] at h
      have := segOffset_add_le Q (show i < j from Fin.lt_def.2 (by omega))
      have ha := a.2
      simp only [rimPos, fst_liftPoint_segPoint, val_liftPoint_segPoint]
      omega
    · simp only [gapPos] at h
      have := rimOffset_add_lt (count := P.count) (i := j.1) hgt
        (by rw [(dartDist_spec hy).2]; exact Nat.le_of_lt_succ j.2)
      omega
  · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1 he
    obtain rfl := eq_of_heq he'
    simp only [rimPos, fst_liftPoint_segPoint, val_liftPoint_segPoint]
    omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
