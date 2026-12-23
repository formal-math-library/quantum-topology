import Canon.FactorizationHomology.BoxComparison
import Canon.Lemmas.PointedMorita.CellFamily
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Aligned families of boxes

A family of boxes in `ℝⁿ` is aligned if in every direction the sides of two boxes are equal or
disjoint.  If `ℝⁿ` is cut by hyperplanes perpendicular to the axes, such a family has a family of
cells: the start of a side gives the row and the hyperplanes give the labels.

## Main definitions

* `FactorizationHomology.BoxTuple.IsAligned`: aligned families of distinct boxes.
* `FactorizationHomology.startLabel`, `FactorizationHomology.stopLabel`: the numbers of hyperplanes
  at or before the start of an interval and before its end.
* `FactorizationHomology.BoxTuple.toCellFamily`: the functor from aligned families to families of
  cells.
-/

universe u

open CategoryTheory

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The number of points of `s` at or before `x`. -/
def startLabel {m : ℕ} (s : Fin m → ℝ) (x : ℝ) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun i => s i ≤ x).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩

/-- The number of points of `s` before `x`. -/
def stopLabel {m : ℕ} (s : Fin m → ℝ) (x : ℝ) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun i => s i < x).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩

theorem startLabel_mono {m : ℕ} (s : Fin m → ℝ) : Monotone (startLabel s) := fun x _ h =>
  Finset.card_le_card (Finset.monotone_filter_right Finset.univ
    fun i _ (h' : s i ≤ x) => h'.trans h)

theorem stopLabel_mono {m : ℕ} (s : Fin m → ℝ) : Monotone (stopLabel s) := fun x _ h =>
  Finset.card_le_card (Finset.monotone_filter_right Finset.univ
    fun i _ (h' : s i < x) => h'.trans_le h)

theorem startLabel_le_stopLabel {m : ℕ} (s : Fin m → ℝ) {x y : ℝ} (h : x < y) :
    startLabel s x ≤ stopLabel s y :=
  Finset.card_le_card (Finset.monotone_filter_right Finset.univ
    fun i _ (h' : s i ≤ x) => h'.trans_lt h)

theorem stopLabel_le_startLabel {m : ℕ} (s : Fin m → ℝ) {x y : ℝ} (h : x ≤ y) :
    stopLabel s x ≤ startLabel s y :=
  Finset.card_le_card (Finset.monotone_filter_right Finset.univ
    fun i _ (h' : s i < x) => h'.le.trans h)

namespace BoxTuple

/-- A family of distinct boxes is *aligned* if in every direction the sides of two boxes are equal
or disjoint. -/
def IsAligned : ObjectProperty (BoxTuple n) := fun U =>
  Function.Injective U.box ∧
    ∀ a b d, (U.box a).lo d < (U.box b).hi d → (U.box b).lo d < (U.box a).hi d →
      (U.box a).lo d = (U.box b).lo d ∧ (U.box a).hi d = (U.box b).hi d

variable {U V : BoxTuple n}

theorem IsAligned.hi_le_lo (hU : IsAligned U) {a b : Fin U.card} {d : Fin n}
    (h : (U.box a).lo d < (U.box b).lo d) : (U.box a).hi d ≤ (U.box b).lo d :=
  not_lt.1 fun h' => h.ne (hU.2 a b d (h.trans ((U.box b).lo_lt_hi d)) h').1

theorem IsAligned.hi_eq (hU : IsAligned U) {a b : Fin U.card} {d : Fin n}
    (h : (U.box a).lo d = (U.box b).lo d) : (U.box a).hi d = (U.box b).hi d :=
  (hU.2 a b d (h.trans_lt ((U.box b).lo_lt_hi d)) (h.symm.trans_lt ((U.box a).lo_lt_hi d))).2

/-- The functor from aligned families of boxes to families of cells: the row of a box in a direction
is the start of its side, and its labels are given by the hyperplanes. -/
def toCellFamily (s : ∀ d, Fin (K d).len → ℝ) :
    (IsAligned (n := n)).FullSubcategory ⥤ CellFamily.{u} K where
  obj U :=
    { card := U.obj.card
      row := fun a d => (U.obj.box a).lo d
      lo := fun a d => startLabel (s d) ((U.obj.box a).lo d)
      hi := fun a d => stopLabel (s d) ((U.obj.box a).hi d)
      lo_le_hi := fun a d => startLabel_le_stopLabel _ ((U.obj.box a).lo_lt_hi d)
      lo_eq := fun _ _ _ h => congrArg _ h
      hi_eq := fun _ _ _ h => congrArg _ (U.property.hi_eq h)
      hi_le_lo := fun _ _ _ h => stopLabel_le_startLabel _ (U.property.hi_le_lo h)
      row_injective := fun a b h => U.property.1
        (RnBox.ext_ends h (funext fun d => U.property.hi_eq (congrFun h d))) }
  map {U V} f := ⟨f.hom.1, fun a b h d => ⟨startLabel_mono _ (f.hom.2.1 a b h d).1,
      stopLabel_mono _ (f.hom.2.1 a b h d).2⟩, fun a a' b b' h h' d hd => by
      refine not_lt.1 fun hb => ?_
      have h₁ := V.property.hi_le_lo hb
      have h₂ := f.hom.2.1 a b h d
      have h₃ := f.hom.2.1 a' b' h' d
      exact ((U.obj.box a').lo_lt_hi d).not_ge
        (h₃.2.trans (h₁.trans (h₂.1.trans hd)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end BoxTuple

end FactorizationHomology
