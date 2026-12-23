/-
The side of a cut that a disc of the cut complex meets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.SheetSide

/-!
# The side that a disc meets

The points of a surface of a cut complex on the seams round one side of the cut are even in number.
When there is none, a disc with a point on that side has its whole boundary there, as it has one
circle. So a disc crossing the pattern at most three times avoids the cuts or meets one side only,
and then it lies on that side without crossings or crosses twice the seams round it.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.even_sum_sheetSeams`.
* `PatternedComplex.Pattern.IsDisc.isOnSegments_or_exists_sheetSide`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {D : (C.cut P).Pattern}

/-- The darts of one side are the copies beside its points. -/
theorem exists_beside_of_mem_sheetLakes {d : Fin (C.cut P).size} (hd : d ∈ P.sheetLakes s b) :
    ∃ p, s p = b ∧ cutEquiv P (.beside p) = d := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [mem_sheetLakes] at hd
  rcases u with x | p | p
  exacts [hd.elim, hd.elim, ⟨p, hd, rfl⟩]

open Classical in
/-- The seams round one side are at the points of lakes. -/
theorem sum_sheetSeams (f : Fin (C.cut P).size → ℕ) :
    ∑ d ∈ P.sheetLakes s b with (C.cut P).kind ((C.cut P).flip d) ≠ .glued, f d =
      ∑ p with s p = b ∧ C.kind p.1 ≠ .glued, f (cutEquiv P (.beside p)) := by
  refine (Finset.sum_bij (fun p _ => cutEquiv P (.beside p)) (fun p hp => ?_)
    (fun p _ q _ e => CutDart.beside.inj ((cutEquiv P).injective e)) (fun d hd => ?_)
    fun _ _ => rfl).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_filter, mem_sheetLakes, cut_flip, cut_kind]
    exact hp
  · rw [Finset.mem_filter] at hd
    obtain ⟨p, hp, rfl⟩ := exists_beside_of_mem_sheetLakes hd.1
    rw [cut_flip, cut_kind] at hd
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, hd.2⟩, rfl⟩

namespace IsCoorientation

variable (hs : P.IsCoorientation s)
include hs

open Classical in
/-- **The points on the seams round one side are even in number.** -/
theorem even_sum_sheetSeams (D : (C.cut P).Pattern) :
    Even (∑ p with s p = b ∧ C.kind p.1 ≠ .glued, D.count (cutEquiv P (.beside p))) := by
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  let w : Point P.count → ZMod 2 := fun p => (D.count (cutEquiv P (.beside p)) : ZMod 2)
  -- all points on the side cancel along their arcs
  have hall : ∑ p with s p = b, w p = 0 := by
    refine Eq.trans ?_ (sum_eq_zero_of_pairing D (h := fun _ => (1 : ZMod 2))
      (fun _ => CharTwo.add_self_eq_zero _) (P.sheetLakes s b) fun d hd =>
        (hs.isLakeSheet_sheetLakes.pushable.next_mem d).2 hd)
    refine Finset.sum_bij (fun p _ => cutEquiv P (.beside p))
      (fun p hp => mem_sheetLakes.2 (Finset.mem_filter.1 hp).2)
      (fun p _ q _ e => CutDart.beside.inj ((cutEquiv P).injective e)) (fun d hd => ?_)
      fun p _ => ?_
    · obtain ⟨p, hp, rfl⟩ := exists_beside_of_mem_sheetLakes hd
      exact ⟨p, by simpa using hp, rfl⟩
    · simp [w]
  -- those beside glued regions are in pairs across them
  have hglued : ∑ p with s p = b ∧ ¬ C.kind p.1 ≠ .glued, w p = 0 := by
    refine Finset.sum_involution (fun p _ => P.gluePoint (P.arc p)) (fun p hp => ?_)
      (fun p hp _ e => ?_) (fun p hp => ?_) (fun p _ => ?_)
    all_goals try simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp ⊢
    · have e : D.count (cutEquiv P (.beside (P.gluePoint (P.arc p)))) =
          D.count (cutEquiv P (.beside p)) := by
        have h₁ := D.count_glue (cutEquiv P (.along p))
        rw [cut_glue, show P.cutGlue (.along p) = .along (P.gluePoint (P.arc p)) from
          if_pos hp.2, ← D.count_flip] at h₁
        rw [← D.count_flip (cutEquiv P (.beside p))]
        simpa [cutFlip] using h₁
      simp only [w, e, CharTwo.add_self_eq_zero]
    · refine C.glue_not_sameCycle (P.arc p).1 ((P.kind_arc p).trans hp.2) ?_
      rw [← P.fst_gluePoint, e]
      exact (P.sameRegion_arc p).symm
    · exact ⟨by rw [hs.glue _ ((P.kind_arc p).trans hp.2), hs.arc, Bool.not_not]; exact hp.1,
        by rw [fst_gluePoint, C.kind_glue, P.kind_arc]; exact hp.2⟩
    · rw [P.arc_gluePoint, P.arc_arc, gluePoint_gluePoint]
  have hsplit := Finset.sum_filter_add_sum_filter_not ({p | s p = b} : Finset (Point P.count))
    (fun p => C.kind p.1 ≠ .glued) w
  rw [Finset.filter_filter, Finset.filter_filter, hall, hglued, add_zero] at hsplit
  exact hsplit

/-- A disc with a point on a side without points on its seams has its whole boundary there. -/
theorem mem_sheetLakes_of_isDisc (hb : C.HasSteadyBridges) (hD : D.IsDisc)
    (hzero : ∀ p, s p = b → C.kind p.1 ≠ .glued → D.count (cutEquiv P (.beside p)) = 0)
    {q₀ : Point D.count} (hq₀ : q₀.1 ∈ P.sheetLakes s b) {q : Point D.count}
    (hq : (C.cut P).kind q.1 = .lake) : q.1 ∈ P.sheetLakes s b := by
  have hmate : ∀ y : Point D.count, y.1 ∈ P.sheetLakes s b →
      (D.matePoint y).1 ∈ P.sheetLakes s b := fun y hy => by
    obtain ⟨p, hp, e⟩ := exists_beside_of_mem_sheetLakes hy
    by_cases hk : C.kind p.1 = .glued
    · rw [fst_matePoint, ← e, (hb.cut P).boundaryMate_eq_flip_glue_flip
        (by rw [cut_kind]; exact RegionKind.noConfusion)
        (by rw [cut_flip, cut_kind]; exact hk), cut_flip, cut_glue, cut_flip,
        show P.cutGlue (P.cutFlip (.beside p)) = .along (P.gluePoint (P.arc p)) from if_pos hk]
      refine mem_sheetLakes.2 (show s (P.gluePoint (P.arc p)) = b from ?_)
      rw [hs.glue _ ((P.kind_arc p).trans hk), hs.arc, Bool.not_not, hp]
    · have := y.2.2
      have := hzero p hp hk
      rw [e] at this
      omega
  have hturn : ∀ {y z : Point D.count}, D.turnPoint.SameCycle y z →
      y.1 ∈ P.sheetLakes s b → z.1 ∈ P.sheetLakes s b := by
    intro y z h hy
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, turnPoint_apply]
      exact (hs.isLakeSheet_sheetLakes.pushable.mem_iff_of_sameRegion
        (D.sameRegion_arc (D.matePoint _))).2 (hmate _ ih)
  have hk₀ : (C.cut P).kind q₀.1 = .lake := by
    obtain ⟨p, -, e⟩ := exists_beside_of_mem_sheetLakes hq₀
    rw [← e, cut_kind]
    rfl
  exact (hD.sameCycle_turnPoint_or hk₀ hq).elim (hturn · hq₀) (hturn · (hmate _ hq₀))

end IsCoorientation

open Classical in
/-- **A disc crossing at most three times meets one side of a cut at most**, either with its whole
boundary and without crossings or crossing twice the seams round it. -/
theorem IsDisc.isOnSegments_or_exists_sheetSide (hD : D.IsDisc) (hs : P.IsCoorientation s)
    (hb : C.HasSteadyBridges) (hcr : D.crossings ≤ 3) :
    IsOnSegments D ∨ ∃ b, (∀ p, s p ≠ b → D.count (cutEquiv P (.beside p)) = 0) ∧
      ((∀ q : Point D.count, (C.cut P).kind q.1 = .lake → q.1 ∈ P.sheetLakes s b) ∧
          D.crossings = 0 ∨
        2 ≤ D.crossings ∧
          ∑ d ∈ P.sheetLakes s b with (C.cut P).kind ((C.cut P).flip d) ≠ .glued,
            D.count d = 2) := by
  refine or_iff_not_imp_left.2 fun hoff => ?_
  obtain ⟨p₀, hp₀⟩ := not_forall.1 hoff
  rw [← D.count_flip, cut_flip] at hp₀
  replace hp₀ : D.count (cutEquiv P (.beside p₀)) ≠ 0 := hp₀
  let N : Bool → ℕ := fun b =>
    ∑ p with s p = b ∧ C.kind p.1 ≠ .glued, D.count (cutEquiv P (.beside p))
  have hzero : ∀ b, N b = 0 → ∀ p, s p = b → C.kind p.1 ≠ .glued →
      D.count (cutEquiv P (.beside p)) = 0 := fun b h p hp hk =>
    Finset.sum_eq_zero_iff.1 h p (by simpa using And.intro hp hk)
  -- the seams round the two sides are crossed
  have hle : ∀ b, N b + N (!b) ≤ D.crossings := fun b => by
    let T : Finset (Point P.count) := {p | C.kind p.1 ≠ .glued}
    have hT : ∑ p ∈ T, D.count (cutEquiv P (.beside p)) = N b + N (!b) := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun p => s p = b)]
      simp only [T, Finset.filter_filter, N]
      congr 1 <;> refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
        cases s p <;> cases b <;> simp
    let e₁ : Point P.count ↪ Fin (C.cut P).size :=
      ⟨fun p => cutEquiv P (.beside p), fun p q e => CutDart.beside.inj ((cutEquiv P).injective e)⟩
    let e₂ : Point P.count ↪ Fin (C.cut P).size :=
      ⟨fun p => cutEquiv P (.along p), fun p q e => CutDart.along.inj ((cutEquiv P).injective e)⟩
    have hdisj : Disjoint (T.map e₁) (T.map e₂) := Finset.disjoint_left.2 fun d h₁ h₂ => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 h₁
      obtain ⟨q, -, e⟩ := Finset.mem_map.1 h₂
      exact absurd ((cutEquiv P).injective e) (by simp)
    have hsub : T.map e₁ ∪ T.map e₂ ⊆
        Finset.univ.filter fun d => (C.cut P).mark d ∧ (C.cut P).kind d = .lake := by
      intro d hd
      have hlake : ∀ p ∈ T, C.kind p.1 = .lake := fun p hp => by
        have hg : C.kind p.1 ≠ .glued := by simpa [T] using hp
        have := P.kind_ne_cap p
        cases h : C.kind p.1 <;> simp_all
      have key : ∀ p ∈ T, ∀ u, (u = .beside p ∨ u = .along p) →
          (C.cut P).mark (cutEquiv P u) = true ∧ (C.cut P).kind (cutEquiv P u) = .lake := by
        rintro p hp u (rfl | rfl) <;> simp [cutMark, cutKind, hlake p hp]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 hd with h | h <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 h
      exacts [key p hp _ (.inl rfl), key p hp _ (.inr rfl)]
    have h₂ : ∑ d ∈ T.map e₂, D.count d = ∑ d ∈ T.map e₁, D.count d := by
      rw [Finset.sum_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      show D.count (cutEquiv P (.along p)) = D.count (cutEquiv P (.beside p))
      rw [← D.count_flip, cut_flip]
      rfl
    have h := Finset.sum_le_sum_of_subset (f := D.count) hsub
    rw [Finset.sum_union hdisj, h₂, Finset.sum_map, ← D.two_mul_crossings] at h
    change ∑ p ∈ T, D.count (cutEquiv P (.beside p)) +
      ∑ p ∈ T, D.count (cutEquiv P (.beside p)) ≤ _ at h
    omega
  have hlake : ∀ b, N b = 0 → (∃ p, s p = b ∧ D.count (cutEquiv P (.beside p)) ≠ 0) →
      ∀ q : Point D.count, (C.cut P).kind q.1 = .lake → q.1 ∈ P.sheetLakes s b :=
    fun b hN ⟨p, hp, hc⟩ q hq => hs.mem_sheetLakes_of_isDisc hb hD (hzero b hN)
      (q₀ := ⟨cutEquiv P (.beside p), ⟨0, Nat.pos_of_ne_zero hc⟩⟩) (mem_sheetLakes.2 hp) hq
  -- a side with its seams free holds all points of lakes
  have honly : ∀ b, N b = 0 → (∃ p, s p = b ∧ D.count (cutEquiv P (.beside p)) ≠ 0) →
      ∀ p, s p ≠ b → D.count (cutEquiv P (.beside p)) = 0 := fun b hN hne p hp =>
    not_not.1 fun hc => hp <| mem_sheetLakes.1
      (hlake b hN hne ⟨cutEquiv P (.beside p), ⟨0, Nat.pos_of_ne_zero hc⟩⟩ (cut_kind P _))
  refine ⟨s p₀, ?_⟩
  have he := fun b => hs.even_sum_sheetSeams (b := b) D
  by_cases hN : N (s p₀) = 0
  · refine ⟨honly _ hN ⟨p₀, rfl, hp₀⟩, .inl ⟨hlake _ hN ⟨p₀, rfl, hp₀⟩, ?_⟩⟩
    have h := D.two_mul_crossings
    rw [Finset.sum_eq_zero fun d hd => not_not.1 fun hc => ?_] at h
    · omega
    obtain ⟨hmark, hkind⟩ := (Finset.mem_filter.1 hd).2
    obtain ⟨p, hp, rfl⟩ := exists_beside_of_mem_sheetLakes
      (hlake _ hN ⟨p₀, rfl, hp₀⟩ ⟨d, ⟨0, Nat.pos_of_ne_zero hc⟩⟩ hkind)
    rw [cut_mark] at hmark
    exact hc (hzero _ hN p hp (by rw [of_decide_eq_true hmark]; exact RegionKind.noConfusion))
  · have h₁ : 2 ≤ N (s p₀) := by
      obtain ⟨k, hk⟩ := he (s p₀)
      have : N (s p₀) = k + k := hk
      omega
    have h₂ := hle (s p₀)
    have h₃ : N (!s p₀) = 0 := by
      obtain ⟨k, hk⟩ := he (!s p₀)
      have : N (!s p₀) = k + k := hk
      omega
    refine ⟨fun p hp => not_not.1 fun hc => ?_, .inr ⟨by omega, ?_⟩⟩
    · have hp' : s p = !s p₀ := by revert hp; cases s p <;> cases s p₀ <;> simp
      exact hp₀ (honly _ h₃ ⟨p, hp', hc⟩ p₀ (Bool.not_ne_self (s p₀)).symm)
    · rw [sum_sheetSeams]
      obtain ⟨k, hk⟩ := he (s p₀)
      have : N (s p₀) = k + k := hk
      show N (s p₀) = 2
      omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
