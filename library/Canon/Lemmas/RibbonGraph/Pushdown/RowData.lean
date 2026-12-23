/-
Row pictures given by lists of labelled positions.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.RowOrder

/-!
# Row pictures from lists

A row picture is given by listing, for every block, the labelled positions of the ribbons that
pass the coupon and of its legs below and above. It is ordered when in every block the lists
increase and stand apart, and the blocks stand in disjoint intervals that follow each other.

## Main definitions

* `RibbonGraphB.RowData`: the lists.
* `RibbonGraphB.RowData.shape`, `RibbonGraphB.RowData.picture`: their shape and picture.

## Main results

* `RibbonGraphB.RowData.mem_figure_iff`: the ribbons of the picture, entry by entry.
* `RibbonGraphB.RowData.isOrdered`: a criterion for the picture to be ordered.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open RibbonDiagramB (signedObj)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- Lists of labelled positions for a row of `m` coupons. -/
structure RowData (m : ℕ) where
  /-- The ribbons that pass on the left of each coupon. -/
  through : Fin m → List ((C × Bool) × (ℝ → ℝ))
  /-- The legs of the bottom bases. -/
  below : Fin m → List ((C × Bool) × (ℝ → ℝ))
  /-- The legs of the top bases. -/
  above : Fin m → List ((C × Bool) × (ℝ → ℝ))
  /-- The left edges of the coupons. -/
  left : Fin m → ℝ
  /-- The right edges of the coupons. -/
  right : Fin m → ℝ
  /-- The colours of the coupons. -/
  coupon : ∀ k, tensorList (((below k).map Prod.fst).map signedObj) ⟶
    tensorList (((above k).map Prod.fst).map signedObj)

namespace RowData

variable {m : ℕ} (R : RowData C m)

/-- The shape of the lists. -/
def shape (k : Fin m) : CouponBlock C where
  through := (R.through k).map Prod.fst
  below := (R.below k).map Prod.fst
  above := (R.above k).map Prod.fst
  coupon := R.coupon k

/-- The picture of the lists. -/
def picture : RowPicture R.shape where
  left := R.left
  right := R.right
  through k i := ((R.through k).get (i.cast (List.length_map _))).2
  below k i := ((R.below k).get (i.cast (List.length_map _))).2
  above k i := ((R.above k).get (i.cast (List.length_map _))).2

/-- Something holds at an index of the first members of a list of pairs exactly when it holds at
a member. -/
theorem exists_fin_map_fst {α β : Type*} (l : List (α × β)) (φ : β → α → Prop) :
    (∃ i : Fin (l.map Prod.fst).length,
      φ (l.get (i.cast (List.length_map _))).2 ((l.map Prod.fst).get i)) ↔
        ∃ p ∈ l, φ p.2 p.1 := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨_, List.get_mem l (i.cast (List.length_map _)), by simpa using h⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨j.cast (List.length_map _).symm, by simpa using h⟩

/-- The ribbons of the picture, entry by entry. -/
theorem mem_figure_iff {lo bot top hi : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (R.picture.figure lo bot top hi).1 ↔
      ∃ k, (∃ p ∈ R.through k, z ∈ (planarFigure (Icc lo hi) p.2 p.1).1) ∨
        (∃ p ∈ R.below k, z ∈ (planarFigure (Icc lo bot) p.2 p.1).1) ∨
        ∃ p ∈ R.above k, z ∈ (planarFigure (Icc top hi) p.2 p.1).1 := by
  simp only [RowPicture.figure, picture, shape, mem_ofPred_eq]
  simp only [exists_fin_map_fst _ fun f a => z ∈ (planarFigure (Icc lo hi) f a).1,
    exists_fin_map_fst _ fun f a => z ∈ (planarFigure (Icc lo bot) f a).1,
    exists_fin_map_fst _ fun f a => z ∈ (planarFigure (Icc top hi) f a).1, exists_or]

/-- The values of a list of labelled positions. -/
def values (l : List ((C × Bool) × (ℝ → ℝ))) (h : ℝ) : List ℝ :=
  l.map fun p => p.2 h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The values read at the indices of the first members are the values of the list. -/
theorem ofFn_values (l : List ((C × Bool) × (ℝ → ℝ))) (h : ℝ) :
    (List.ofFn fun i : Fin (l.map Prod.fst).length =>
      (l.get (i.cast (List.length_map _))).2 h) = values l h := by
  refine List.ext_getElem (by simp [values]) fun i h₁ h₂ => ?_
  simp [values]

/-- The values of the slots of a block are those of its lists. -/
theorem map_blockSlots (mid : Fin m → List (RowPicture.Slot R.shape)) (k : Fin m) (h : ℝ) :
    (RowPicture.blockSlots mid k).map (fun s => R.picture.position s h) =
      values (R.through k) h ++ (mid k).map fun s => R.picture.position s h := by
  rw [RowPicture.blockSlots, List.map_append, List.map_ofFn]
  exact congrArg (· ++ _) (ofFn_values (R.through k) h)

/-- The values of the legs of a bottom base. -/
theorem map_below (k : Fin m) (h : ℝ) :
    (List.ofFn (RowPicture.Slot.below k)).map (fun s => R.picture.position s h) =
      values (R.below k) h := by
  rw [List.map_ofFn]
  exact ofFn_values (R.below k) h

/-- The values of the legs of a top base. -/
theorem map_above (k : Fin m) (h : ℝ) :
    (List.ofFn (RowPicture.Slot.above k)).map (fun s => R.picture.position s h) =
      values (R.above k) h := by
  rw [List.map_ofFn]
  exact ofFn_values (R.above k) h

/-- Blocks of values in intervals that follow each other increase. -/
theorem isIncreasing_blocks {mid : Fin m → List (RowPicture.Slot R.shape)} {h : ℝ}
    {lb ub : Fin m → ℝ} (hsep : ∀ k k', k < k' → ub k ≤ lb k') (h0 : ∀ k, 0 ≤ lb k)
    (h1 : ∀ k, ub k ≤ 1)
    (hth : ∀ k, (values (R.through k) h).Pairwise (· < ·) ∧
      ∀ x ∈ values (R.through k) h, x ∈ Ioo (lb k) (R.left k))
    (hmid : ∀ k, ((mid k).map fun s => R.picture.position s h).Pairwise (· < ·) ∧
      ∀ x ∈ (mid k).map (fun s => R.picture.position s h), x ∈ Icc (R.left k) (R.right k))
    (hedge : ∀ k, lb k < R.left k ∧ R.right k < ub k ∧ R.left k ≤ R.right k) :
    R.picture.IsIncreasing ((List.finRange m).flatMap (RowPicture.blockSlots mid)) h := by
  have hin : ∀ k, ∀ x ∈ values (R.through k) h ++ (mid k).map (fun s => R.picture.position s h),
      x ∈ Ioo (lb k) (ub k) := fun k x hx => by
    obtain ⟨e1, e2, e3⟩ := hedge k
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, b⟩ := (hth k).2 x hx
      exact ⟨a, by linarith⟩
    · obtain ⟨a, b⟩ := (hmid k).2 x hx
      exact ⟨by linarith, by linarith⟩
  have he : ((List.finRange m).flatMap (RowPicture.blockSlots mid)).map
      (fun s => R.picture.position s h) = (List.finRange m).flatMap fun k =>
        values (R.through k) h ++ (mid k).map fun s => R.picture.position s h := by
    simp only [List.map_flatMap, map_blockSlots]
  unfold RowPicture.IsIncreasing
  rw [he, List.pairwise_append, List.pairwise_cons]
  have hall : ∀ x ∈ (List.finRange m).flatMap (fun k =>
      values (R.through k) h ++ (mid k).map fun s => R.picture.position s h),
      x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, b⟩ := hin k x hk
    exact ⟨(h0 k).trans_lt a, b.trans_le (h1 k)⟩
  refine ⟨⟨fun x hx => (hall x hx).1, List.pairwise_flatMap.2 ⟨fun k _ => ?_, ?_⟩⟩,
    List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  · exact List.pairwise_append.2 ⟨(hth k).1, (hmid k).1, fun x hx y hy =>
      ((hth k).2 x hx).2.trans_le ((hmid k).2 y hy).1⟩
  · exact (List.pairwise_lt_finRange m).imp fun {k k'} hkk x hx y hy =>
      ((hin k x hx).2.trans_le (hsep k k' hkk)).trans (hin k' y hy).1
  · rw [List.mem_singleton] at hy
    subst hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact one_pos
    · exact (hall x hx).2

/-- **The picture is ordered** when the lists increase inside intervals that follow each
other, those that pass on the left of each coupon and the legs between its edges. -/
theorem isOrdered {lo bot top hi : ℝ} (hlo : lo < bot) (hbt : bot < top) (hhi : top < hi)
    {lb ub : Fin m → ℝ} (hsep : ∀ k k', k < k' → ub k ≤ lb k') (h0 : ∀ k, 0 ≤ lb k)
    (h1 : ∀ k, ub k ≤ 1)
    (hedge : ∀ k, lb k < R.left k ∧ R.right k < ub k ∧ R.left k < R.right k)
    (hsm : ∀ k, ∀ p ∈ R.through k ++ R.below k ++ R.above k, ContDiff ℝ ∞ p.2)
    (hth : ∀ k, ∀ h ∈ Icc lo hi, (values (R.through k) h).Pairwise (· < ·) ∧
      ∀ x ∈ values (R.through k) h, x ∈ Ioo (lb k) (R.left k))
    (hbe : ∀ k, ∀ h ∈ Icc lo bot, (values (R.below k) h).Pairwise (· < ·) ∧
      ∀ x ∈ values (R.below k) h, x ∈ Ioo (R.left k) (R.right k))
    (hab : ∀ k, ∀ h ∈ Icc top hi, (values (R.above k) h).Pairwise (· < ·) ∧
      ∀ x ∈ values (R.above k) h, x ∈ Ioo (R.left k) (R.right k)) :
    R.picture.IsOrdered lo bot top hi := by
  have hle : ∀ k, lb k < R.left k ∧ R.right k < ub k ∧ R.left k ≤ R.right k :=
    fun k => ⟨(hedge k).1, (hedge k).2.1, (hedge k).2.2.le⟩
  have hb : bot ∈ Icc lo hi := ⟨hlo.le, by linarith⟩
  have ht : top ∈ Icc lo hi := ⟨by linarith, hhi.le⟩
  have hside : ∀ {k : Fin m} {l : List ℝ},
      (l.Pairwise (· < ·) ∧ ∀ x ∈ l, x ∈ Ioo (R.left k) (R.right k)) →
        ([R.left k] ++ l ++ [R.right k]).Pairwise (· < ·) ∧
          ∀ x ∈ [R.left k] ++ l ++ [R.right k], x ∈ Icc (R.left k) (R.right k) := by
    rintro k l ⟨hl, hin⟩
    have := (hedge k).2.2
    simp only [List.pairwise_append, List.pairwise_singleton, List.mem_append,
      List.mem_singleton, forall_eq, true_and]
    refine ⟨⟨⟨hl, fun x hx => (hin x hx).1⟩, ?_⟩, ?_⟩
    · rintro x (rfl | hx)
      · exact this
      · exact (hin x hx).2
    · rintro x ((rfl | hx) | rfl)
      exacts [⟨le_rfl, this.le⟩, Ioo_subset_Icc_self (hin x hx), ⟨this.le, le_rfl⟩]
  refine ⟨hlo, hbt, hhi, fun s => ?_, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_, ?_, ?_⟩
  · cases s with
    | through k i => exact hsm k _ (by simp)
    | below k i => exact hsm k _ (by simp)
    | above k i => exact hsm k _ (by simp)
    | edge k r => exact contDiff_const
  · refine R.isIncreasing_blocks hsep h0 h1 (fun k => hth k h ⟨hh.1, hh.2.trans hb.2⟩)
      (fun k => ?_) hle
    rw [R.map_below]
    exact ⟨(hbe k h hh).1, fun x hx => Ioo_subset_Icc_self ((hbe k h hh).2 x hx)⟩
  · refine R.isIncreasing_blocks hsep h0 h1
      (fun k => hth k h ⟨hb.1.trans hh.1, hh.2.trans ht.2⟩) (fun k => ?_) hle
    simp only [List.map_cons, List.map_nil, RowPicture.position, picture, if_true,
      Bool.false_eq_true, if_false]
    have := (hedge k).2.2
    simp [this, this.le]
  · refine R.isIncreasing_blocks hsep h0 h1 (fun k => hth k h ⟨ht.1.trans hh.1, hh.2⟩)
      (fun k => ?_) hle
    rw [R.map_above]
    exact ⟨(hab k h hh).1, fun x hx => Ioo_subset_Icc_self ((hab k h hh).2 x hx)⟩
  · refine R.isIncreasing_blocks hsep h0 h1 (fun k => hth k bot hb) (fun k => ?_) hle
    rw [List.map_append, List.map_append, R.map_below]
    exact hside (hbe k bot ⟨hlo.le, le_rfl⟩)
  · refine R.isIncreasing_blocks hsep h0 h1 (fun k => hth k top ht) (fun k => ?_) hle
    rw [List.map_append, List.map_append, R.map_above]
    exact hside (hab k top ⟨le_rfl, hhi.le⟩)

end RowData

end RibbonGraphB

end
