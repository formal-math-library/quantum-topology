/-
The regions about a strip that joins two lines of the plane.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp

/-!
# A strip between two lines

In the rectangle `(-6/5, 6/5) × (-7/2, 7/2)` of the coordinates `(p, t)` take the lines `|p| = 1`
with the strip `|t| ≤ 3/2` between them.  Four regions are left: the two outer half rectangles and
the two collars at the ends of the strip.  Each is convex and has an arc as its frontier, and the
frontiers of two outer regions, as those of two collars, are apart.

## Main definitions

* `SkeinStructure.Guts.StripFigure.region`: the four regions.
* `SkeinStructure.Guts.StripFigure.arc`, `SkeinStructure.Guts.StripFigure.arcParam`: their
  frontiers as arcs and the parameters along them.

## Main results

* `SkeinStructure.Guts.StripFigure.exists_mem_region`: the regions fill the complement.
* `SkeinStructure.Guts.StripFigure.mem_closure_region_iff`: the frontiers are the arcs.
-/

open Set

noncomputable section

namespace SkeinStructure.Guts.StripFigure

/-- The sign of a side. -/
def sign (e : Bool) : ℝ := if e then 1 else -1

/-- The rectangle of the coordinates. -/
def window : Set (ℝ × ℝ) := Ioo (-(6 / 5)) (6 / 5) ×ˢ Ioo (-(7 / 2)) (7 / 2)

/-- The two lines with the strip between them. -/
def figure : Set (ℝ × ℝ) := {P | |P.1| = 1 ∨ |P.1| ≤ 1 ∧ |P.2| ≤ 3 / 2}

/-- The regions: the outer ones `(false, e)` beyond the line `p = ±1` and the collars `(true, e)`
at the ends `t = ±3/2` of the strip. -/
def region (k : Bool × Bool) : Set (ℝ × ℝ) :=
  if k.1 then window ∩ {P | |P.1| < 1 ∧ 3 / 2 < sign k.2 * P.2}
  else window ∩ {P | 1 < sign k.2 * P.1}

/-- The frontier of a region as an arc. -/
def arc (k : Bool × Bool) (τ : ℝ) : ℝ × ℝ :=
  if k.1 then (max (-1) (min 1 τ), sign k.2 * (3 / 2 + max (|τ| - 1) 0))
  else (sign k.2, τ)

/-- The parameter along the frontier of a region. -/
def arcParam (k : Bool × Bool) (P : ℝ × ℝ) : ℝ :=
  if k.1 then P.1 + P.1 * (sign k.2 * P.2 - 3 / 2) else P.2

/-- A sign squares to one. -/
theorem sign_mul_sign (e : Bool) : sign e * sign e = 1 := by cases e <;> simp [sign]

/-- The rectangle is open. -/
theorem isOpen_window : IsOpen window := isOpen_Ioo.prod isOpen_Ioo

/-- The parameters are continuous. -/
theorem continuous_arcParam (k : Bool × Bool) : Continuous (arcParam k) := by
  rcases k with ⟨_ | _, e⟩
  · exact continuous_snd
  · show Continuous fun P : ℝ × ℝ => P.1 + P.1 * (sign e * P.2 - 3 / 2)
    fun_prop

/-- The arcs are continuous. -/
theorem continuous_arc (k : Bool × Bool) : Continuous (arc k) := by
  rcases k with ⟨_ | _, e⟩
  · exact continuous_const.prodMk continuous_id
  · show Continuous fun τ : ℝ =>
      (max (-1) (min 1 τ), sign e * (3 / 2 + max (|τ| - 1) 0))
    fun_prop

/-- The parameter of a point of an arc. -/
theorem arcParam_arc (k : Bool × Bool) (τ : ℝ) : arcParam k (arc k τ) = τ := by
  rcases k with ⟨_ | _, e⟩ <;> simp only [arc, arcParam, Bool.false_eq_true, if_false, if_true]
  rw [← mul_assoc, sign_mul_sign, one_mul, add_sub_cancel_left]
  rcases le_total τ (-1) with h | h
  · rw [min_eq_right (h.trans (by norm_num)), max_eq_left h, abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    ring
  · rcases le_total τ 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h, max_eq_right (by linarith [abs_le.2 ⟨h, h'⟩]),
        mul_zero, add_zero]
    · rw [min_eq_left h', max_eq_right (show (-1 : ℝ) ≤ 1 by norm_num),
        abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      ring

/-- The regions lie in the rectangle. -/
theorem region_subset_window (k : Bool × Bool) : region k ⊆ window := by
  rcases k with ⟨_ | _, e⟩ <;> simp [region]

/-- The regions are open. -/
theorem isOpen_region (k : Bool × Bool) : IsOpen (region k) := by
  rcases k with ⟨_ | _, e⟩ <;> simp only [region, Bool.false_eq_true, if_false, if_true]
  · exact isOpen_window.inter (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  · exact isOpen_window.inter ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd)))

/-- The regions are connected. -/
theorem isPreconnected_region (k : Bool × Bool) : IsPreconnected (region k) := by
  refine Convex.isPreconnected ?_
  have hw : Convex ℝ window := (convex_Ioo _ _).prod (convex_Ioo _ _)
  rcases k with ⟨_ | _, e⟩ <;> simp only [region, Bool.false_eq_true, if_false, if_true]
  · refine hw.inter ?_
    exact convex_halfSpace_gt (f := fun P : ℝ × ℝ => sign e * P.1)
      ⟨fun P Q => by simp [mul_add], fun c P => by simp; ring⟩ 1
  · refine hw.inter ((?_ : Convex ℝ {P : ℝ × ℝ | |P.1| < 1}).inter ?_)
    · have : {P : ℝ × ℝ | |P.1| < 1} = Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
        ext P
        simp [abs_lt]
      rw [this]
      exact (convex_Ioo _ _).prod convex_univ
    · exact convex_halfSpace_gt (f := fun P : ℝ × ℝ => sign e * P.2)
        ⟨fun P Q => by simp [mul_add], fun c P => by simp; ring⟩ (3 / 2)

/-- Every region has a point. -/
theorem region_nonempty (k : Bool × Bool) : (region k).Nonempty := by
  rcases k with ⟨_ | _, e⟩
  · exact ⟨(sign e * (11 / 10), 0), by cases e <;> norm_num [region, window, sign]⟩
  · exact ⟨(0, sign e * 2), by cases e <;> norm_num [region, window, sign]⟩

/-- The regions are off the figure. -/
theorem notMem_figure_of_mem_region {k : Bool × Bool} {P : ℝ × ℝ} (h : P ∈ region k) :
    P ∉ figure := by
  rcases k with ⟨_ | _, e⟩ <;> simp only [region, Bool.false_eq_true, if_false, if_true] at h <;>
    obtain ⟨-, h⟩ := h
  · have h1 : 1 < |P.1| := by
      cases e <;> simp [sign] at h
      exacts [lt_abs.2 (.inr h), lt_abs.2 (.inl h)]
    rintro (h' | ⟨h', -⟩) <;> linarith
  · have h1 : 3 / 2 < |P.2| := by
      cases e <;> simp [sign] at h
      exacts [lt_abs.2 (.inr h.2), lt_abs.2 (.inl h.2)]
    rintro (h' | ⟨-, h'⟩) <;> linarith [h.1]

/-- **The regions fill the complement of the figure.** -/
theorem exists_mem_region {P : ℝ × ℝ} (hP : P ∈ window) (h : P ∉ figure) :
    ∃ k, P ∈ region k := by
  simp only [figure, mem_ofPred_eq, not_or, not_and, not_le] at h
  rcases lt_or_gt_of_ne h.1 with h1 | h1
  · rcases lt_abs.1 (h.2 h1.le) with h2 | h2
    · exact ⟨(true, true), by simp [region, sign, hP, h1, h2]⟩
    · exact ⟨(true, false), by simp [region, sign, hP, h1, h2]⟩
  · rcases lt_abs.1 h1 with h2 | h2
    · exact ⟨(false, true), by simp [region, sign, hP, h2]⟩
    · exact ⟨(false, false), by simp [region, sign, hP, h2]⟩

/-- In the rectangle the closure of a region adds nothing beyond the closed conditions. -/
theorem mem_closure_region {k : Bool × Bool} {P : ℝ × ℝ} (hP : P ∈ window) :
    P ∈ closure (region k) ↔
      if k.1 then |P.1| ≤ 1 ∧ 3 / 2 ≤ sign k.2 * P.2 else 1 ≤ sign k.2 * P.1 := by
  have key : ∀ A : Set (ℝ × ℝ), P ∈ closure (window ∩ A) ↔ P ∈ closure A := fun A =>
    ⟨fun h => closure_mono inter_subset_right h,
      fun h => isOpen_window.inter_closure ⟨hP, h⟩⟩
  rcases k with ⟨_ | _, _ | _⟩ <;>
    simp only [region, sign, Bool.false_eq_true, if_false, if_true, key, neg_one_mul, one_mul]
  · rw [show {P : ℝ × ℝ | 1 < -P.1} = Iio (-1 : ℝ) ×ˢ (univ : Set ℝ) by ext Q; simp [lt_neg],
      closure_prod_eq, closure_Iio, closure_univ]
    simp [le_neg]
  · rw [show {P : ℝ × ℝ | 1 < P.1} = Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) by ext Q; simp,
      closure_prod_eq, closure_Ioi, closure_univ]
    simp
  · rw [show {P : ℝ × ℝ | |P.1| < 1 ∧ 3 / 2 < -P.2} = Ioo (-1 : ℝ) 1 ×ˢ Iio (-(3 / 2) : ℝ) by
        ext Q; simp [abs_lt, lt_neg],
      closure_prod_eq, closure_Iio, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    simp [abs_le, le_neg]
  · rw [show {P : ℝ × ℝ | |P.1| < 1 ∧ 3 / 2 < P.2} = Ioo (-1 : ℝ) 1 ×ˢ Ioi (3 / 2 : ℝ) by
        ext Q; simp [abs_lt],
      closure_prod_eq, closure_Ioi, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    simp [abs_le]

/-- **The frontiers of the regions are the arcs.** -/
theorem mem_closure_region_iff {k : Bool × Bool} {P : ℝ × ℝ} (hP : P ∈ window) (hF : P ∈ figure) :
    P ∈ closure (region k) ↔ arc k (arcParam k P) = P := by
  rw [mem_closure_region hP]
  rcases k with ⟨_ | _, e⟩ <;> simp only [Bool.false_eq_true, if_false, if_true]
  · simp only [arc, arcParam, Bool.false_eq_true, if_false]
    constructor
    · intro h
      refine Prod.ext ?_ rfl
      rcases hF with h1 | ⟨h1, -⟩ <;> cases e <;> simp [sign] at h ⊢ <;>
        linarith [le_abs_self P.1, neg_abs_le P.1]
    · intro h
      rw [← (congrArg Prod.fst h : sign e = P.1), sign_mul_sign]
  · simp only [arc, arcParam, if_true]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with h3 | h3
      · obtain ⟨a, b⟩ := abs_le.1 h1
        simp only [← h3, sub_self, mul_zero, add_zero]
        rw [min_eq_right b, max_eq_right a, max_eq_right (by linarith), add_zero]
        exact Prod.ext rfl (by linear_combination (sign e) * h3 + P.2 * sign_mul_sign e)
      · have hp : |P.1| = 1 := hF.resolve_right fun h => by
          have : |sign e * P.2| = |P.2| := by cases e <;> simp [sign]
          linarith [le_abs_self (sign e * P.2), h.2]
        rcases eq_or_eq_neg_of_abs_eq hp with hp | hp <;> rw [hp]
        · rw [min_eq_left (by linarith), max_eq_right (by norm_num), abs_of_nonneg (by linarith),
            max_eq_left (by linarith)]
          exact Prod.ext hp.symm (by linear_combination P.2 * sign_mul_sign e)
        · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith),
            max_eq_left (by linarith)]
          exact Prod.ext hp.symm (by linear_combination P.2 * sign_mul_sign e)
    · intro h
      set τ := P.1 + P.1 * (sign e * P.2 - 3 / 2)
      refine ⟨?_, ?_⟩
      · rw [← (congrArg Prod.fst h : max (-1) (min 1 τ) = P.1), abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      · rw [← (congrArg Prod.snd h : sign e * (3 / 2 + max (|τ| - 1) 0) = P.2), ← mul_assoc,
          sign_mul_sign, one_mul]
        exact le_add_of_nonneg_right (le_max_right _ _)

/-- The arcs lie in the figure. -/
theorem arc_mem_figure (k : Bool × Bool) (τ : ℝ) : arc k τ ∈ figure := by
  rcases k with ⟨_ | _, e⟩ <;> simp only [arc, Bool.false_eq_true, if_false, if_true]
  · exact .inl (by cases e <;> simp [sign])
  · rcases le_or_gt |τ| 1 with h | h
    · obtain ⟨a, b⟩ := abs_le.1 h
      refine .inr ?_
      rw [min_eq_right b, max_eq_right a, max_eq_right (by linarith), add_zero]
      exact ⟨h, by cases e <;> norm_num [sign]⟩
    · refine .inl ?_
      rcases lt_abs.1 h with h' | h'
      · simp [min_eq_left h'.le]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        simp

/-- A point of an arc in the rectangle is in the closure of its region. -/
theorem arc_mem_closure {k : Bool × Bool} {τ : ℝ} (h : arc k τ ∈ window) :
    arc k τ ∈ closure (region k) :=
  (mem_closure_region_iff h (arc_mem_figure k τ)).2 (by rw [arcParam_arc])

/-- Two regions of one kind have their closures apart. -/
theorem eq_of_mem_closure {k k' : Bool × Bool} {P : ℝ × ℝ} (hP : P ∈ window)
    (h : P ∈ closure (region k)) (h' : P ∈ closure (region k')) (hk : k.1 = k'.1) : k = k' := by
  rw [mem_closure_region hP] at h h'
  obtain ⟨c, e⟩ := k
  obtain ⟨c', e'⟩ := k'
  obtain rfl : c = c' := hk
  cases c <;> cases e <;> cases e' <;> simp [sign] at h h' ⊢ <;> linarith [h, h']

end SkeinStructure.Guts.StripFigure

end
