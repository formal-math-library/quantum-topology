/-
The class of a band disc and its facing sheet.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.InwardCounts
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor

/-!
# A band disc and its facing sheet have class zero

In a best surface let a band disc with inward frontier be doubled, and the sheet facing it be left
out, with connected result. Fold the disc onto the sheet instead and remove the pairs along the
rim. The part of the pattern left in the disc and the sheet costs no more than the surface, as the
disc has at most three arcs in the lakes, and it has fewer points. So no component of it has a
class that is not zero, and the disc and the sheet together have class zero.

## Main results

* `PatternedComplex.Pattern.IsFacingSheet.isNull_sheets`: the class of the disc and the sheet.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex}

/-- A part of non-zero class has a component of non-zero class that is a component of the
whole. -/
theorem exists_component_part_not_isNull {T : C.Pattern} {k : Point T.count → Prop}
    (hk : T.IsPartition k) {t : Point T.count → Bool}
    (hn : ¬ C.IsNull ((part hk).signedCount (t ∘ oldPoint k))) :
    ∃ (j : Point T.count → Prop) (hj : T.IsPartition j), (part hj).IsConnected ∧
      (∀ q, j q → k q) ∧ ¬ C.IsNull ((part hj).signedCount (t ∘ oldPoint j)) := by
  classical
  obtain ⟨k₂, hk₂, hconn, hn₂⟩ := exists_component_not_isNull hn
  obtain ⟨v₀⟩ : Nonempty (Point (part hk₂).count) := by
    by_contra hemp
    refine hn₂ ?_
    exact cast (congrArg C.IsNull (funext fun d => (Finset.sum_eq_zero fun i _ =>
      absurd ⟨(⟨d, i⟩ : Point (part hk₂).count)⟩ hemp).symm)) isNull_zero
  let R := fun x y : Point T.count => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  let f : Point (part hk₂).count → Point T.count := fun v => oldPoint k (oldPoint k₂ v)
  refine ⟨Relation.EqvGen R (f v₀), T.isPartition_component _, T.isConnected_component _, ?_⟩
  -- the component is the part
  have hin : ∀ v, Relation.EqvGen R (f v₀) (f v) := fun v => by
    induction hconn v₀ v with
    | rel x y e =>
      refine .rel _ _ ?_
      rcases e with rfl | rfl | rfl
      · exact Or.inl ((congrArg _ (oldPoint_partArc hk₂ x)).trans (oldPoint_partArc hk _))
      · exact Or.inr (Or.inl
          ((congrArg _ (oldPoint_flipPoint hk₂ x)).trans (oldPoint_flipPoint hk _)))
      · exact Or.inr (Or.inr
          ((congrArg _ (oldPoint_gluePoint hk₂ x)).trans (oldPoint_gluePoint hk _)))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hout : ∀ q, Relation.EqvGen R (f v₀) q → ∃ u, k₂ u ∧ oldPoint k u = q := fun q hq => by
    suffices ∀ x y, Relation.EqvGen R x y →
        ((∃ u, k₂ u ∧ oldPoint k u = x) ↔ ∃ u, k₂ u ∧ oldPoint k u = y) from
      (this _ q hq).1 ⟨_, keep_oldPoint k₂ v₀, rfl⟩
    intro x y hxy
    induction hxy with
    | rel x y e =>
      rcases e with rfl | rfl | rfl
      · exact ⟨fun ⟨u, hu, e⟩ => ⟨_, (hk₂.arc u).2 hu, (oldPoint_partArc hk u).trans (e ▸ rfl)⟩,
          fun ⟨u, hu, e⟩ => ⟨_, (hk₂.arc u).2 hu,
            (oldPoint_partArc hk u).trans (by rw [e, T.arc_arc])⟩⟩
      · exact ⟨fun ⟨u, hu, e⟩ => ⟨_, (hk₂.flip u).2 hu, (oldPoint_flipPoint hk u).trans (e ▸ rfl)⟩,
          fun ⟨u, hu, e⟩ => ⟨_, (hk₂.flip u).2 hu,
            (oldPoint_flipPoint hk u).trans (by rw [e, T.flipPoint_flipPoint])⟩⟩
      · exact ⟨fun ⟨u, hu, e⟩ => ⟨_, (hk₂.glue u).2 hu, (oldPoint_gluePoint hk u).trans (e ▸ rfl)⟩,
          fun ⟨u, hu, e⟩ => ⟨_, (hk₂.glue u).2 hu,
            (oldPoint_gluePoint hk u).trans (by rw [e, T.gluePoint_gluePoint])⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun q hq => ?_, fun hnull => hn₂ ?_⟩
  · obtain ⟨u, -, rfl⟩ := hout q hq
    exact keep_oldPoint k u
  refine cast (congrArg C.IsNull (funext fun d => ?_)) hnull
  rw [signedCount_part, signedCount_part]
  refine (Finset.sum_bij (fun i _ => (oldPoint k ⟨d, i⟩).2) (fun i hi => ?_) (fun i _ j _ e => ?_)
    (fun i hi => ?_) fun i _ => rfl).symm
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨v, hv⟩ := exists_oldPoint k₂ (Finset.mem_filter.1 hi).2
    show Relation.EqvGen R (f v₀) (oldPoint k ⟨d, i⟩)
    exact (congrArg (oldPoint k) hv : f v = _) ▸ hin v
  · exact eq_of_heq (Sigma.mk.inj (oldPoint_injective k
      (show oldPoint k ⟨d, i⟩ = oldPoint k ⟨d, j⟩ from Sigma.ext rfl (heq_of_eq e)))).2
  · obtain ⟨⟨d', j⟩, hj, e⟩ := hout _ (Finset.mem_filter.1 hi).2
    obtain rfl : d' = d := congrArg Sigma.fst e
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, eq_of_heq (Sigma.mk.inj e).2⟩

namespace IsFacingSheet

variable {P : C.Pattern} {s : Point P.count → Bool} {A I u : Point P.count → Prop}
  (h : P.IsFacingSheet s A I u)
include h

omit h in
open Classical in
/-- A set of points with marked lake darts is no larger than twice the crossings. -/
private theorem natCard_marked_le (Q : Point P.count → Prop) :
    Nat.card {x // Q x ∧ C.mark x.1 = true ∧ C.kind x.1 = .lake} ≤ 2 * P.crossings := by
  rw [P.two_mul_crossings, Finset.sum_subtype (F := inferInstance)
    (p := fun d => C.mark d = true ∧ C.kind d = .lake) _ (by simp)]
  refine le_trans (Nat.card_le_card_of_injective (β := Σ d : {d // C.mark d = true ∧
    C.kind d = .lake}, Fin (P.count d.1)) (fun x => ⟨⟨x.1.1, x.2.2⟩, x.1.2⟩) ?_) ?_
  · rintro ⟨⟨d, i⟩, hx⟩ ⟨⟨d', i'⟩, hx'⟩ e
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
    obtain rfl : d = d' := congrArg Subtype.val e₁
    cases eq_of_heq e₂
    rfl
  · simp

open Classical in
/-- The points left in the disc and the sheet have the class of the disc and the sheet. -/
private theorem signedCount_left (hA : IsArcSystem P.arc) (d : Fin C.size) :
    ∑ i : Fin ((h.isPairRemoval hA).pattern.count d) with
        A (oldPoint (fun p => h.pairPerm p = p) ⟨d, i⟩) ∨
          u (oldPoint (fun p => h.pairPerm p = p) ⟨d, i⟩),
      sideSign (s (oldPoint (fun p => h.pairPerm p = p) ⟨d, i⟩)) =
    ∑ i : Fin (P.count d) with A ⟨d, i⟩ ∨ u ⟨d, i⟩, sideSign (s ⟨d, i⟩) := by
  have hR := h.isPairRemoval hA
  let old : Point hR.pattern.count → Point P.count := oldPoint fun p => h.pairPerm p = p
  let s' : Point P.count → Bool := fun p => if A p ∨ u p then !s p else s p
  have e₁ : ∑ i : Fin (hR.pattern.count d), sideSign (s (old ⟨d, i⟩)) =
      ∑ i : Fin (P.count d), sideSign (s ⟨d, i⟩) :=
    hR.signedCount_pattern s h.sign_pairPerm d
  have e₂ : ∑ i : Fin (hR.pattern.count d), sideSign (s' (old ⟨d, i⟩)) =
      ∑ i : Fin (P.count d), sideSign (s' ⟨d, i⟩) :=
    hR.signedCount_pattern s' (fun p hp => by
      simp only [s', h.or_pairPerm_iff, h.sign_pairPerm p hp]
      split <;> rfl) d
  have e₃ : ∀ p, sideSign (s p) - sideSign (s' p) =
      2 * if A p ∨ u p then sideSign (s p) else 0 := fun p => by
    by_cases hp : A p ∨ u p <;> cases hb : s p <;> simp [s', hp, hb, sideSign]
  have e₄ := congrArg₂ (· - ·) e₁ e₂
  simp only [← Finset.sum_sub_distrib, e₃, ← Finset.mul_sum, ← Finset.sum_filter] at e₄
  exact mul_left_cancel₀ two_ne_zero e₄

omit h in
/-- A connected surface has Euler characteristic at most two, and at most one when it has a point
in a lake. -/
private theorem eulerChar_blow_le {hA : IsArcSystem P.arc} {w : Point P.count → ℕ}
    {hw : (P.selfCarrier hA).SolvesMatching w} (hconn : (Carrier.blow hw).IsConnected) :
    (Carrier.blow hw).eulerChar ≤ 2 ∧
      ∀ p, 0 < w p → C.kind p.1 = .lake → (Carrier.blow hw).eulerChar ≤ 1 := by
  have hνb := (Carrier.blow hw).isBorderedSurface
  refine ⟨?_, fun p hp hpk => ?_⟩
  · have hle := hνb.eulerChar_le_two_mul
    have hone : Nat.card (Quotient (flagSetoid (Carrier.blow hw).arc (Carrier.blow hw).flipPoint
        (Carrier.blow hw).gluePoint)) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.2 ⟨fun v w => by
        induction v using Quotient.inductionOn
        induction w using Quotient.inductionOn
        exact Quotient.sound (hconn.flags _ _)⟩
    change (Carrier.blow hw).eulerChar ≤ _ at hle
    omega
  · let x : Point (Carrier.blow hw).count := (P.selfCarrier hA).copyPoint w ⟨p, ⟨0, hp⟩⟩
    refine hνb.eulerChar_le_one hconn.flags (φ₀ := x) ((Carrier.blow hw).gluePoint_eq_self ?_)
    have hx : x.1 = p.1 := Carrier.copyPoint_fst _ _ _ _
    rw [hx, hpk]
    decide

open Classical in
/-- **The disc and the sheet facing it have class zero** in a best surface, when doubling the
disc in place of the sheet gives a connected surface. -/
theorem isNull_sheets (hP : P.IsBestSurface s) (hG : C.IsGoodStage) {hA : IsArcSystem P.arc}
    {hnu : (P.selfCarrier hA).SolvesMatching fun p => 2 - P.layerWeight A u p}
    (hconn : (Carrier.blow hnu).IsConnected) :
    C.IsNull fun d =>
      ∑ i : Fin (P.count d) with A ⟨d, i⟩ ∨ u ⟨d, i⟩, sideSign (s ⟨d, i⟩) := by
  by_contra hnull
  have hR := h.isPairRemoval hA
  let old : Point hR.pattern.count → Point P.count := oldPoint fun p => h.pairPerm p = p
  let k : Point hR.pattern.count → Prop := fun q => A (old q) ∨ u (old q)
  have hk : hR.pattern.IsPartition k := by
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
    · show (A (old _) ∨ u (old _)) ↔ _
      rw [show old _ = _ from hR.oldPoint_arc q]
      have hle : circleSetoid P.arc h.pairPerm ≤ Setoid.ker fun p => A p ∨ u p := circleSetoid_le
        (fun p => propext (or_congr (h.disc.arc p) (h.arc p)).symm)
        fun p => propext (h.or_pairPerm_iff p).symm
      exact (iff_of_eq (hle
        (hR.otherEnd_spec (partEquiv (fun p => h.pairPerm p = p) q)).2)).symm
    · show (A (old _) ∨ u (old _)) ↔ _
      rw [show old _ = _ from hR.oldPoint_flipPoint q]
      exact or_congr (h.disc.flip _) (h.flip _)
    · show (A (old _) ∨ u (old _)) ↔ _
      rw [show old _ = _ from hR.oldPoint_gluePoint q]
      exact h.or_foldPerm_iff _
  -- the part left in the disc and the sheet has their class
  have hn : ¬ C.IsNull ((part hk).signedCount ((s ∘ old) ∘ oldPoint k)) := fun e => hnull <| by
    refine cast (congrArg C.IsNull (funext fun d => ?_)) e
    rw [signedCount_part]
    refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (h.signedCount_left hA d)
    exact Finset.filter_congr_decidable _ _ _
  obtain ⟨j, hj, hjc, hjk, hjn⟩ := exists_component_part_not_isNull hk hn
  have ht := (h.isCoorientation_pattern hA).part hj
  obtain ⟨q₀, -⟩ := exists_lake_point_of_not_isNull hG hjc ht hjn
  let y₀ := old (oldPoint j q₀)
  have hy₀ : A y₀ ∨ u y₀ := hjk _ (keep_oldPoint j q₀)
  -- it costs no more than the surface
  have hflag := h.flagSetoid_iff hP.isLeast.isConnected hy₀
  have hcr := hR.crossings_part_le h.exists_fold hj hjc q₀
  have hχ := hR.eulerChar_le_part h.exists_fold hj hjc q₀
  rw [show reversePoint C.flip C.flip_flip P.count_flip = P.flipPoint from rfl] at hχ
  have hkept : Nat.card {x // x ∈ IsPairRemoval.foldClass P.count_flip P.arc h.foldPerm y₀ ∧
      h.pairPerm x = x ∧ C.mark x.1 = true ∧ C.kind x.1 = .lake} ≤ 2 * P.crossings :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun x => and_assoc.symm)).trans_le
      (natCard_marked_le _)
  have hsum := h.four_mul_eulerChar_component hP.isLeast.isConnected hnu hy₀
  have hL3 := h.disc.crossings_le
  obtain ⟨l, hl⟩ := h.even_card_lake_rim
  obtain ⟨hν2, hν1'⟩ := eulerChar_blow_le hconn
  have hν1 : 0 < Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ I p ∧ P.IsCutRim A I p} →
      (Carrier.blow hnu).eulerChar ≤ 1 := fun hpos => by
    obtain ⟨⟨p, hpA, hpk, -⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    refine hν1' p ?_ hpk
    rw [layerWeight, if_neg (h.disjoint p hpA), if_pos hpA]
    exact Nat.zero_lt_two
  have hcost : (part hj).linearCost ≤ P.linearCost := by
    have : 4 * P.eulerChar ≤ 4 * FlagSurface.eulerChar
        (FlagMove.componentPerm₀ P.arc P.flipPoint h.foldPerm y₀)
        (FlagMove.componentPerm₁ P.arc P.flipPoint h.foldPerm y₀)
        (FlagMove.componentPerm₂ P.arc P.flipPoint h.foldPerm y₀) := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · omega
      · have := hν1 (by omega)
        omega
    have hcr' : 2 * (part hj).crossings ≤ 2 * P.crossings := hcr.trans hkept
    rw [linearCost, linearCost]
    change FlagSurface.eulerChar (FlagMove.componentPerm₀ P.arc P.flipPoint h.foldPerm y₀)
        (FlagMove.componentPerm₁ P.arc P.flipPoint h.foldPerm y₀)
        (FlagMove.componentPerm₂ P.arc P.flipPoint h.foldPerm y₀) ≤ (part hj).eulerChar at hχ
    zify at hcr'
    linarith
  have e₁ := cost_eq_linearCost_add hG hjc ht hjn
  have e₂ := cost_eq_linearCost_add hG hP.isLeast.isConnected hP.coorientation hP.not_isNull
  -- and it has fewer points
  obtain ⟨a, ha, haI⟩ := h.disc.exists_frontier
  have hmoved : h.pairPerm a ≠ a := fun e => (h.pairPerm_eq_self_iff a).1 e
    ⟨a, rfl, a, Setoid.refl' _ a, ha, haI⟩
  have hcount : ∀ d, (part hj).count d ≤ partCount (fun p => h.pairPerm p = p) d := fun d => by
    have := count_eq_add (P := hR.pattern) (keep := j) d
    show partCount j d ≤ _
    have e : hR.pattern.count d = partCount (fun p => h.pairPerm p = p) d := rfl
    omega
  refine hP.isLeast.false_of_rank_lt ht hjn
    (rank_lt_of_count_le (by omega) (fun d => (hcount d).trans ?_)
      ⟨a.1, (hcount a.1).trans_lt ?_⟩)
  · have := count_eq_add (P := P) (keep := fun p => h.pairPerm p = p) d
    omega
  · have := count_eq_add (P := P) (keep := fun p => h.pairPerm p = p) a.1
    have : 0 < partCount (fun p => ¬ h.pairPerm p = p) a.1 :=
      Finset.card_pos.2 ⟨a.2, by simpa [keptNumbers] using hmoved⟩
    omega

end IsFacingSheet

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
