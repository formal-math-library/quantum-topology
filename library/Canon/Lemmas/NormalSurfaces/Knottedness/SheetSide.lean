/-
The new lakes on one side of a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedKey
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftSign
import Canon.Lemmas.NormalSurfaces.Knottedness.RunSign

/-!
# One side of a cut

Of a two-sided surface the new lakes on one side of the cut are lakes without common edges, and
the surface parallel to them has the numbers of points of the surface and, up to one sign, its
signed numbers. So its key is at most the weight of the surface.

## Main definitions

* `PatternedComplex.Pattern.sheetLakes`: the new lakes on one side.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.isLakeSheet_sheetLakes`.
* `PatternedComplex.Pattern.IsCoorientation.pushoffKey_sheetLakes_le`.
* `PatternedComplex.Pattern.IsCoorientation.signedCount_pushoff_sheetLakes`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)

/-- The darts of the new lakes on one side. -/
def IsSheetDart : P.CutDart → Prop
  | .seg _ => False
  | .along _ => False
  | .beside p => s p = b

open Classical in
/-- The new lakes on one side of the cut. -/
noncomputable def sheetLakes : Finset (Fin (C.cut P).size) :=
  Finset.univ.filter fun u => P.IsSheetDart s b ((cutEquiv P).symm u)

variable {P s b}

/-- Membership in one side. -/
@[simp]
theorem mem_sheetLakes {u : P.CutDart} :
    cutEquiv P u ∈ P.sheetLakes s b ↔ P.IsSheetDart s b u := by
  simp [sheetLakes]

/-- **One side of a cut is a lake sheet.** -/
theorem IsCoorientation.isLakeSheet_sheetLakes (hs : P.IsCoorientation s) :
    IsLakeSheet (P.sheetLakes s b) := by
  refine ⟨⟨fun d => ?_, fun d hd => ?_, fun d hd => ?_, fun d => ?_⟩, fun d hd => ?_,
    fun d hd => ?_, fun d hd hc => ?_⟩ <;> obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  · rw [cut_next, mem_sheetLakes, mem_sheetLakes]
    rcases u with x | q | q
    · rw [cutNext]
      split_ifs <;> exact Iff.rfl
    · exact Iff.rfl
    · simp only [cutNext, IsSheetDart, hs.arc, hs.flip, Bool.not_not]
  · rw [mem_sheetLakes] at hd
    rw [cut_kind]
    rcases u with x | q | q
    · exact hd.elim
    · exact hd.elim
    · exact RegionKind.noConfusion
  · rw [cut_kind] at hd
    rw [cut_flip, mem_sheetLakes]
    rcases u with x | q | q
    · exact not_false
    · exact (q.2.cast (P.count_eq_zero_of_cap _ hd)).elim0
    · exact not_false
  · rw [cut_glue, cut_flip, cut_flip, mem_sheetLakes, mem_sheetLakes]
    rcases u with x | q | q
    · rw [cutGlue]
      split_ifs <;> exact Iff.rfl
    · by_cases h : C.kind q.1 = .glued
      · simp only [cutGlue, if_pos h, cutFlip, IsSheetDart,
          hs.glue (P.arc q) ((P.kind_arc q).trans h), hs.arc, Bool.not_not]
      · simp only [cutGlue, if_neg h]
    · exact Iff.rfl
  · rw [cut_flip, mem_sheetLakes]
    rw [mem_sheetLakes] at hd
    rcases u with x | q | q
    · exact hd.elim
    · exact hd.elim
    · exact not_false
  · rw [mem_sheetLakes] at hd
    rw [cut_kind]
    rcases u with x | q | q
    · exact hd.elim
    · exact hd.elim
    · rfl
  · rw [mem_sheetLakes] at hd
    rw [cut_mark, cut_flip, cut_kind]
    rcases u with x | q | q
    · exact hd.elim
    · exact hd.elim
    · simp [cutMark, cutFlip, cutKind]

/-- A segment has a point near its head when the surface crosses there towards the chosen side. -/
theorem isHeadMark_sheetLakes_of_lt {d : Fin C.size} (i : Fin (P.count d + 1))
    (h : i.1 < P.count d) :
    IsHeadMark (P.sheetLakes s b) (cutEquiv P (.seg ⟨d, i⟩)) ↔ s ⟨d, ⟨i.1, h⟩⟩ = b := by
  rw [IsHeadMark, cut_flip, cut_next, P.cutNext_seg_eq_along (q := ⟨d, ⟨i.1, h⟩⟩) rfl rfl,
    cut_flip, mem_sheetLakes, mem_sheetLakes, mem_sheetLakes]
  simp [cutFlip, IsSheetDart]

/-- The last segment of an edge has no point near its head. -/
theorem not_isHeadMark_sheetLakes_last (d : Fin C.size) :
    ¬ IsHeadMark (P.sheetLakes s b) (cutEquiv P (.seg ⟨d, Fin.last _⟩)) := by
  rw [IsHeadMark, cut_flip, cut_next, P.cutNext_seg_eq_seg (y := ⟨C.next d, 0⟩) rfl rfl rfl,
    cut_flip, mem_sheetLakes, mem_sheetLakes, mem_sheetLakes]
  exact fun h => h.2.2

/-- The first segment of an edge has no point near its tail. -/
theorem not_isTailMark_sheetLakes_zero (hs : P.IsCoorientation s) (d : Fin C.size) :
    ¬ IsTailMark (P.sheetLakes s b) (cutEquiv P (.seg ⟨d, 0⟩)) := by
  rw [← hs.isLakeSheet_sheetLakes.pushable.isHeadMark_flip, cut_flip]
  intro h
  refine not_isHeadMark_sheetLakes_last (C.flip d) (Eq.mp (congrArg (fun x =>
    IsHeadMark (P.sheetLakes s b) (cutEquiv P (CutDart.seg x))) ?_) h)
  exact Place.ext_val rfl (by simp [P.count_flip])

/-- A segment has a point near its tail when the surface crosses there away from the chosen
side. -/
theorem isTailMark_sheetLakes_succ (hs : P.IsCoorientation s) {d : Fin C.size}
    (i : Fin (P.count d)) :
    IsTailMark (P.sheetLakes s b) (cutEquiv P (.seg ⟨d, i.succ⟩)) ↔ ¬ s ⟨d, i⟩ = b := by
  have hi := i.2
  have hc := P.count_flip d
  rw [← hs.isLakeSheet_sheetLakes.pushable.isHeadMark_flip, cut_flip]
  refine (isHeadMark_sheetLakes_of_lt (d := C.flip d) ⟨P.count d - (i.1 + 1), by omega⟩
    (by show P.count d - (i.1 + 1) < _; omega)).trans ?_
  have : (⟨C.flip d, ⟨P.count d - (i.1 + 1), by omega⟩⟩ : Point P.count) = P.flipPoint ⟨d, i⟩ :=
    Point.ext_val (by simp) (by rw [val_flipPoint]; dsimp only; omega)
  rw [this, hs.flip]
  cases s ⟨d, i⟩ <;> cases b <;> simp

/-- The surface parallel to one side stays on the segments. -/
theorem isOnSegments_pushoff_sheetLakes (hs : P.IsCoorientation s) :
    IsOnSegments (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable) := by
  intro p
  have hS := (hs.isLakeSheet_sheetLakes (b := b)).pushable
  refine markCount_eq_zero ?_ ?_
  · rw [← hS.isHeadMark_flip, cut_flip, IsHeadMark, cut_flip, cut_next, cut_flip, mem_sheetLakes,
      mem_sheetLakes, mem_sheetLakes]
    exact fun h => h.2.2
  · rw [IsHeadMark, cut_flip, cut_next, cut_flip, mem_sheetLakes, mem_sheetLakes, mem_sheetLakes]
    exact fun h => h.2.2

/-- **The points of the surface parallel to one side** are those of the surface. -/
theorem liftCount_pushoff_sheetLakes (hs : P.IsCoorientation s) (d : Fin C.size) :
    (lift (isOnSegments_pushoff_sheetLakes (b := b) hs)).count d = P.count d := by
  classical
  show ∑ i, markCount (IsTailMark (P.sheetLakes s b)) (IsHeadMark (P.sheetLakes s b))
    (cutEquiv P (.seg ⟨d, i⟩)) = P.count d
  simp only [markCount, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (f := fun i => if IsTailMark _ _ then 1 else 0),
    Fin.sum_univ_castSucc (f := fun i => if IsHeadMark _ _ then 1 else 0)]
  simp only [not_isTailMark_sheetLakes_zero hs, not_isHeadMark_sheetLakes_last,
    isTailMark_sheetLakes_succ hs, if_false, zero_add, add_zero, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    ((Finset.sum_const 1).trans (by simp))
  have := isHeadMark_sheetLakes_of_lt (s := s) (b := b) (d := d) i.castSucc i.2
  by_cases h : s ⟨d, i⟩ = b <;> simp_all

/-- **The signed numbers of the surface parallel to one side** are those of the surface or their
negatives. -/
theorem IsCoorientation.signedCount_pushoff_sheetLakes (hs : P.IsCoorientation s) (d : Fin C.size) :
    ∑ i, (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable).signedCount markSide
        (cutEquiv P (.seg ⟨d, i⟩)) =
      sideSign (!b) * P.signedCount s d := by
  classical
  have hS := (hs.isLakeSheet_sheetLakes (b := b)).pushable
  simp only [pushoff, signedCount_markSide, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => if IsTailMark _ _ then (1 : ℤ) else 0),
    Fin.sum_univ_castSucc (f := fun i => if IsHeadMark _ _ then (1 : ℤ) else 0)]
  simp only [not_isTailMark_sheetLakes_zero hs, not_isHeadMark_sheetLakes_last,
    isTailMark_sheetLakes_succ hs, if_false, zero_add, add_zero, ← Finset.sum_sub_distrib,
    signedCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := isHeadMark_sheetLakes_of_lt (s := s) (b := b) (d := d) i.castSucc i.2
  by_cases h : s ⟨d, i⟩ = b <;> cases b <;> simp_all [sideSign]

/-- **The key of one side is at most the weight of the surface.** -/
theorem IsCoorientation.pushoffKey_sheetLakes_le (hs : P.IsCoorientation s) :
    pushoffKey (hs.isLakeSheet_sheetLakes (b := b)).pushable ≤
      P.crossings - 4 * P.eulerChar := by
  classical
  have hQ := isOnSegments_pushoff_sheetLakes (b := b) hs
  have hc : (Pattern.lift hQ).count = P.count := funext (liftCount_pushoff_sheetLakes hs)
  have hlin : (C.cut P).linKey (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable).count =
      C.linKey P.count := by
    rw [← linKey_lift hQ, hc]
  have hcr : (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable).crossings = P.crossings := by
    have h1 := (Pattern.lift hQ).two_mul_crossings
    have h2 := P.two_mul_crossings
    simp only [hc] at h1
    rw [crossings_lift hQ] at h1
    omega
  have hR : numCircles P.flipPoint P.arc ≤ (C.cut P).regionCount (P.sheetLakes s b) := by
    have hb : ∀ v : {v // v ∈ P.sheetLakes s b}, ∃ p, v.1 = cutEquiv P (.beside p) := by
      rintro ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective v
      have hu := mem_sheetLakes.1 hv
      rcases u with x | p | p
      exacts [hu.elim, hu.elim, ⟨p, rfl⟩]
    choose g hg using hb
    have hgp : ∀ p hp, g ⟨cutEquiv P (.beside p), hp⟩ = p := fun p hp => by
      simpa using ((cutEquiv P).injective (hg ⟨cutEquiv P (.beside p), hp⟩)).symm
    have key : ∀ n p, ∃ q, P.cutNext^[n] (.beside p) = .beside q ∧
        circleSetoid P.flipPoint P.arc p q := by
      intro n p
      induction n with
      | zero => exact ⟨p, rfl, Setoid.refl' _ _⟩
      | succ n ih =>
        obtain ⟨q, hq, hpq⟩ := ih
        exact ⟨P.arc (P.flipPoint q), by rw [iterate_succ_apply', hq]; rfl,
          Setoid.trans' _ hpq (Setoid.trans' _ (circleSetoid_left _ _ q)
            (circleSetoid_right _ _ _))⟩
    refine Nat.card_le_card_of_surjective (Quotient.map g fun v w h => ?_) fun q => ?_
    · change (C.cut P).next.SameCycle v.1 w.1 at h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [hg v, hg w, Perm.coe_pow, iterate_cut_next] at hn
      obtain ⟨q, hq, hpq⟩ := key n (g v)
      rw [hq] at hn
      have e : q = g w := by simpa using (cutEquiv P).injective hn
      exact e ▸ hpq
    induction q using Quotient.inductionOn with | _ p => ?_
    by_cases h : s p = b
    · exact ⟨⟦⟨cutEquiv P (.beside p), mem_sheetLakes.2 h⟩⟧, congrArg _ (hgp p _)⟩
    · refine ⟨⟦⟨cutEquiv P (.beside (P.flipPoint p)), mem_sheetLakes.2 ?_⟩⟧, ?_⟩
      · show s _ = b
        rw [hs.flip]
        revert h
        cases s p <;> cases b <;> simp
      · rw [Quotient.map_mk, hgp]
        exact Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ p))
  have hI0 : (C.cut P).innerEdgeEnds (P.sheetLakes s b) = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun d hd =>
      (hs.isLakeSheet_sheetLakes (b := b)).apart d hd)
  have hχ := P.four_mul_eulerChar_eq
  rw [Contraction.numCircles_comm P.arc P.flipPoint] at hχ
  simp only [pushoffKey, hlin, hcr, hI0]
  push_cast
  linarith [Int.ofNat_le.2 hR]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
