/-
The banded graph of three loops whose sticks meet in a vertex.
-/
import Canon.Lemmas.Skein.LadderGraph
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Skein.StripGraph
import Canon.Topology.DeformationRetract

/-!
# Three loops and a trivalent vertex

In coordinates ten times those of `Manifold3.discWithHoles 3` the excluded discs have radius
`5 / 2` and centres `0`, `10`, `20`, and each lies in an open triangular hole.  A comb is left when
the holes and the notches between them are cut out of a rectangle: under each hole a loop, over it
a cell, on each cell a stick, and on the three sticks a bar, which is a trivalent vertex.  The open
disc with three holes retracts by deformation onto this comb, so it is a lollipop tree of genus
three, the least genus in which the halves of the stick colours can have an odd sum.

## Main results

* `Skein.LollipopThreeGraph.graph`: the banded graph.
* `Skein.LollipopThreeGraph.nonempty_homeomorph_region`: its surface is an open disc with three
  holes.
* `Skein.LollipopThreeGraph.isDeformationRetract_support`: the surface retracts onto it.
-/

open scoped Manifold ContDiff
open Set
open Skein.LadderGraph (box)

noncomputable section

namespace Skein.LollipopThreeGraph

/-- The first coordinate of the middle of a hole. -/
def mid (k : Fin 3) : ℝ := 10 * (k : ℕ)

/-- The disc of radius `40` without the three closed discs of radius `5 / 2`. -/
def region : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ^ 2 + x 1 ^ 2 < 1600 ∧ ∀ k, 25 / 4 < (x 0 - mid k) ^ 2 + x 1 ^ 2},
    IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop))⟩

/-- A point of the region. -/
theorem mem_region_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ region ↔ x 0 ^ 2 + x 1 ^ 2 < 1600 ∧ ∀ k, 25 / 4 < (x 0 - mid k) ^ 2 + x 1 ^ 2 := Iff.rfl

/-- The triangular hole round a middle. -/
def hole (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -3 < x 1 ∧ x 1 + 3 * |x 0 - mid k| < 8}

/-- The height of the lower side of the comb: `-4` under the holes, with notches up to `11`
between them. -/
def bottom (u : ℝ) : ℝ :=
  max (-4) (min 11 (30 * min (|u - 0|) (min (|u - 10|) (|u - 20|)) - 130))

/-- The rectangle with the notches cut out. -/
def outline : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-5) 25 ∧ bottom (x 0) ≤ x 1 ∧ x 1 ≤ 12}

/-- The comb: the outline without the holes. -/
def comb : Set (EuclideanSpace ℝ (Fin 2)) := {x | x ∈ outline ∧ ∀ k, x ∉ hole k}

/-- Two middles are at least `10` apart. -/
theorem ten_le_abs_mid_sub {j k : Fin 3} (h : j ≠ k) : 10 ≤ |mid j - mid k| := by
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl h | norm_num [mid]

/-- A number is within `5` of at most one middle. -/
theorem eq_of_abs_sub_lt {u : ℝ} {j k : Fin 3} (hj : |u - mid j| < 5) (hk : |u - mid k| < 5) :
    j = k := by
  by_contra h
  have := (ten_le_abs_mid_sub h).trans (abs_sub_le _ u _)
  rw [abs_sub_comm (mid j) u] at this
  linarith

/-- The bottom by the nearest middle. -/
theorem bottom_eq {u : ℝ} {k : Fin 3} (h : |u - mid k| ≤ 5) :
    bottom u = max (-4) (min 11 (30 * |u - mid k| - 130)) := by
  have key : ∀ j, |u - mid k| ≤ |u - mid j| := fun j => by
    rcases eq_or_ne j k with rfl | hj
    · exact le_rfl
    · have := (ten_le_abs_mid_sub hj).trans (abs_sub_le _ u _)
      rw [abs_sub_comm (mid j) u] at this
      linarith
  have h0 : |u - 0| = |u - mid 0| := by simp [mid]
  have h1 : |u - 10| = |u - mid 1| := by simp [mid]
  have h2 : |u - 20| = |u - mid 2| := by norm_num [mid]
  have hm : min (|u - 0|) (min (|u - 10|) (|u - 20|)) = |u - mid k| := by
    rw [h0, h1, h2]
    refine le_antisymm ?_ (le_min (key 0) (le_min (key 1) (key 2)))
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  rw [bottom, hm]

/-- The bottom is between `-4` and `11`. -/
theorem bottom_mem (u : ℝ) : bottom u ∈ Icc (-4 : ℝ) 11 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Every number between `-5` and `25` is within `5` of a middle. -/
theorem exists_abs_sub_le {u : ℝ} (hu : u ∈ Icc (-5 : ℝ) 25) : ∃ k, |u - mid k| ≤ 5 := by
  rcases le_total u 5 with h | h
  · exact ⟨0, abs_le.2 (by norm_num [mid]; constructor <;> linarith [hu.1])⟩
  rcases le_total u 15 with h' | h'
  · exact ⟨1, abs_le.2 (by norm_num [mid]; constructor <;> linarith)⟩
  · exact ⟨2, abs_le.2 (by norm_num [mid]; constructor <;> linarith [hu.2])⟩

/-- Below the bar a point over the bottom lies in the frame of one middle. -/
theorem exists_frame {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ outline) (h : x 1 < 11) :
    ∃ k, 30 * |x 0 - mid k| - 130 ≤ x 1 := by
  obtain ⟨k, hk⟩ := exists_abs_sub_le hx.1
  refine ⟨k, ?_⟩
  have h' := hx.2.1
  rw [bottom_eq hk] at h'
  have := (le_max_right _ _).trans h'
  rcases min_choice (11 : ℝ) (30 * |x 0 - mid k| - 130) with e | e <;> rw [e] at this <;>
    linarith

/-- A point of a frame is in the outline. -/
theorem mem_outline_of_frame {x : EuclideanSpace ℝ (Fin 2)} {k : Fin 3}
    (h₁ : -4 ≤ x 1) (h₂ : x 1 ≤ 11) (h : 30 * |x 0 - mid k| - 130 ≤ x 1) : x ∈ outline := by
  have h5 : |x 0 - mid k| ≤ 5 := by linarith
  refine ⟨?_, ?_, by linarith⟩
  · obtain ⟨a, b⟩ := abs_le.1 h5
    fin_cases k <;> norm_num [mid] at a b <;> constructor <;> linarith
  · rw [bottom_eq h5]
    exact max_le h₁ ((min_le_right _ _).trans h)

/-- The excluded disc lies in its hole. -/
theorem mem_hole_of_near {x : EuclideanSpace ℝ (Fin 2)} {k : Fin 3}
    (hk : ¬ 25 / 4 < (x 0 - mid k) ^ 2 + x 1 ^ 2) : x ∈ hole k := by
  refine ⟨by nlinarith [sq_nonneg (x 0 - mid k)], ?_⟩
  rcases abs_cases (x 0 - mid k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
    nlinarith [sq_nonneg (3 * x 1 - (x 0 - mid k)), sq_nonneg (3 * x 1 + (x 0 - mid k))]

/-- The comb lies in the region. -/
theorem comb_subset_region : comb ⊆ region := by
  rintro x ⟨⟨⟨a, b⟩, h₁, h₂⟩, hh⟩
  have := (bottom_mem (x 0)).1
  exact mem_region_iff.2 ⟨by nlinarith, fun k => by_contra fun hk => hh k (mem_hole_of_near hk)⟩

/-- Between a number and its nearest one in an interval, inner numbers occur only from inner
ones. -/
theorem lerp_clamp {a b r t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (1 - t) * r + t * max a (min b r) ∈ Ioo a b) : r ∈ Ioo a b := by
  constructor
  · by_contra hra
    have hra := not_lt.1 hra
    rw [min_eq_right (hra.trans hab), max_eq_left hra] at h
    nlinarith [h.1, ht.1, ht.2]
  · by_contra hrb
    have hrb := not_lt.1 hrb
    rw [min_eq_left hrb, max_eq_right hab] at h
    nlinarith [h.2, ht.1, ht.2]

/-- Half the width of a frame at a height. -/
def width (y : ℝ) : ℝ := (y + 130) / 30

/-- The lower side of a cell: the upper sides of the hole, continued down to `-4`. -/
def tent (u : ℝ) : ℝ := max (-4) (8 - 3 * |u|)

/-- The cell over a hole. -/
def cell (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 30 * |x 0 - mid k| - 130 ≤ x 1 ∧ tent (x 0 - mid k) ≤ x 1 ∧ x 1 ≤ 9}

/-- The loop under a hole: a trapezoid. -/
def loopPlane (k : Fin 3) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (mid k + (2 * q.1 - 1) * ((8 - (q.2 - 7) / 2) / 3)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    ((q.2 - 7) / 2) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The stick from a cell up to the bar. -/
def stickPlane (k : Fin 3) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (mid k + q.2 * width (9 + 2 * q.1)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (9 + 2 * q.1) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The six strips in the plane: the loops, then the sticks. -/
def stripPlane : Fin (3 + 3) → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
  Fin.addCases loopPlane stickPlane

/-- The coordinates on a loop. -/
theorem loopPlane_apply (k : Fin 3) (q : ℝ × ℝ) :
    loopPlane k q 0 - mid k = (2 * q.1 - 1) * ((8 - (q.2 - 7) / 2) / 3) ∧
      loopPlane k q 1 = (q.2 - 7) / 2 := by
  simp [loopPlane]

/-- The coordinates on a stick. -/
theorem stickPlane_apply (k : Fin 3) (q : ℝ × ℝ) :
    stickPlane k q 0 - mid k = q.2 * width (9 + 2 * q.1) ∧ stickPlane k q 1 = 9 + 2 * q.1 := by
  simp [stickPlane]

/-- The rectangle of the parameters of a strip. -/
abbrev rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

/-- On the square a loop lies in its frame, under the holes. -/
theorem loopPlane_mem (k : Fin 3) {q : ℝ × ℝ} (hq : q ∈ rect) :
    -4 ≤ loopPlane k q 1 ∧ loopPlane k q 1 ≤ -3 ∧
      30 * |loopPlane k q 0 - mid k| - 130 ≤ loopPlane k q 1 ∧
      loopPlane k q 1 + 3 * |loopPlane k q 0 - mid k| ≤ 8 := by
  obtain ⟨h₀, h₁⟩ := loopPlane_apply k q
  obtain ⟨⟨a, b⟩, c, d⟩ := hq
  rw [h₀, h₁, abs_mul, abs_of_pos (show 0 < (8 - (q.2 - 7) / 2) / 3 by linarith)]
  have : |2 * q.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

/-- On the square a stick lies in its frame, over the cells. -/
theorem stickPlane_mem (k : Fin 3) {q : ℝ × ℝ} (hq : q ∈ rect) :
    9 ≤ stickPlane k q 1 ∧ stickPlane k q 1 ≤ 11 ∧
      30 * |stickPlane k q 0 - mid k| - 130 ≤ stickPlane k q 1 := by
  obtain ⟨h₀, h₁⟩ := stickPlane_apply k q
  obtain ⟨⟨a, b⟩, hs⟩ := hq
  rw [h₀, h₁, abs_mul, width, abs_of_pos (show 0 < (9 + 2 * q.1 + 130) / 30 by linarith)]
  have : |q.2| ≤ 1 := abs_le.2 hs
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

/-- A point of a frame within the heights of the comb is close to its middle. -/
theorem abs_sub_lt_of_frame {x : EuclideanSpace ℝ (Fin 2)} {k : Fin 3} (h₂ : x 1 ≤ 11)
    (h : 30 * |x 0 - mid k| - 130 ≤ x 1) : |x 0 - mid k| < 5 := by
  linarith

/-- A point of a frame which is not in its hole is in no hole. -/
theorem notMem_hole_of_frame {x : EuclideanSpace ℝ (Fin 2)} {k : Fin 3} (h₂ : x 1 ≤ 11)
    (h : 30 * |x 0 - mid k| - 130 ≤ x 1) (hk : x ∉ hole k) (j : Fin 3) : x ∉ hole j := by
  intro hj
  refine hk ((eq_of_abs_sub_lt ?_ (abs_sub_lt_of_frame h₂ h)) ▸ hj)
  linarith [hj.1, hj.2]

/-- The strips lie in the comb. -/
theorem stripPlane_mem_comb (e : Fin (3 + 3)) {q : ℝ × ℝ} (hq : q ∈ rect) :
    stripPlane e q ∈ comb := by
  induction e using Fin.addCases with
  | left k =>
    rw [stripPlane, Fin.addCases_left]
    obtain ⟨a, b, c, -⟩ := loopPlane_mem k hq
    exact ⟨mem_outline_of_frame a (by linarith) c,
      notMem_hole_of_frame (by linarith) c fun h => by linarith [h.1]⟩
  | right k =>
    rw [stripPlane, Fin.addCases_right]
    obtain ⟨a, b, c⟩ := stickPlane_mem k hq
    exact ⟨mem_outline_of_frame (by linarith) b c, notMem_hole_of_frame b c fun h => by
      linarith [h.2, abs_nonneg (stickPlane k q 0 - mid k)]⟩

/-- The four discs in the plane: the cells and the bar. -/
def discPlane : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
  Fin.lastCases (box (-5) 25 11 12) cell

/-- The ends of the edges. -/
def ends : Fin (3 + 3) → Bool → Fin 4 :=
  Fin.addCases (fun k _ => k.castSucc) fun k b => if b then Fin.last 3 else k.castSucc

/-- The discs lie in the comb. -/
theorem discPlane_subset_comb (v : Fin 4) : discPlane v ⊆ comb := by
  induction v using Fin.lastCases with
  | last =>
    rw [discPlane, Fin.lastCases_last]
    rintro x ⟨hx, hy₁, hy₂⟩
    refine ⟨⟨hx, (bottom_mem _).2.trans hy₁, hy₂⟩, fun k h => ?_⟩
    linarith [h.2, abs_nonneg (x 0 - mid k)]
  | cast k =>
    rw [discPlane, Fin.lastCases_castSucc]
    rintro x ⟨h, ht, hy⟩
    have := (le_max_right _ _).trans ht
    exact ⟨mem_outline_of_frame ((le_max_left _ _).trans ht) (by linarith) h,
      notMem_hole_of_frame (by linarith) h fun h' => by linarith [h'.2]⟩

/-- The shear which makes a cell a trapezoid. -/
def straighten (k : Fin 3) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0 - mid k, (x 1 - tent (x 0 - mid k)) / (9 - tent (x 0 - mid k))]
  invFun x := !₂[x 0 + mid k, tent (x 0) + x 1 * (9 - tent (x 0))]
  left_inv x := by
    have h : 9 - tent (x 0 - mid k) ≠ 0 := by
      have : tent (x 0 - mid k) ≤ 8 :=
        max_le (by norm_num) (by linarith [abs_nonneg (x 0 - mid k)])
      linarith
    ext i
    fin_cases i <;> simp [div_mul_cancel₀ _ h]
  right_inv x := by
    have h : 9 - tent (x 0) ≠ 0 := by
      have : tent (x 0) ≤ 8 := max_le (by norm_num) (by linarith [abs_nonneg (x 0)])
      linarith
    ext i
    fin_cases i <;> simp [mul_div_assoc, div_self h]
  continuous_toFun := by
    have ht : Continuous tent := by unfold tent; fun_prop
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simp; fun_prop
    · simp
      exact Continuous.div (by fun_prop) (by fun_prop) fun x => by
        have : tent (x 0 - mid k) ≤ 8 :=
          max_le (by norm_num) (by linarith [abs_nonneg (x 0 - mid k)])
        linarith
  continuous_invFun := by
    have ht : Continuous tent := by unfold tent; fun_prop
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The straightened cell. -/
def trapezoid : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 ∈ Icc (0 : ℝ) 1 ∧ 30 * |x 0| ≤ 126 + 13 * x 1}

/-- A cell straightens to the trapezoid. -/
theorem image_straighten (k : Fin 3) : straighten k '' cell k = trapezoid := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext x
  simp [straighten, cell, trapezoid]
  have ht : tent (x 0) ≤ 8 := max_le (by norm_num) (by linarith [abs_nonneg (x 0)])
  rcases le_or_gt |x 0| 4 with h | h
  · constructor <;> rintro ⟨a, b⟩
    · constructor
      · constructor <;> nlinarith [b.1, b.2]
      · nlinarith [b.1]
    · have := le_max_left (-4 : ℝ) (8 - 3 * |x 0|)
      refine ⟨by unfold tent at *; nlinarith [a.1], by nlinarith [a.1], by nlinarith [a.2]⟩
  · have ht' : tent (x 0) = -4 := max_eq_left (by linarith)
    rw [ht']
    constructor <;> rintro ⟨a, b⟩
    · exact ⟨⟨by linarith [b.1], by linarith [b.2]⟩, by linarith⟩
    · exact ⟨by linarith, by linarith [a.1], by linarith [a.2]⟩

/-- The cells and the bar are closed discs. -/
theorem discPlane_homeomorph (v : Fin 4) :
    Nonempty (discPlane v ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  induction v using Fin.lastCases with
  | last =>
    rw [discPlane, Fin.lastCases_last]
    exact LadderGraph.box_homeomorph (by norm_num) (by norm_num)
  | cast k =>
    rw [discPlane, Fin.lastCases_castSucc]
    have hc : Convex ℝ trapezoid := by
      intro x hx y hy s t hs ht hst
      refine ⟨by simpa using (convex_Icc (0 : ℝ) 1) hx.1 hy.1 hs ht hst, ?_⟩
      have h : |s * x 0 + t * y 0| ≤ s * |x 0| + t * |y 0| := (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2, hy.2]
    have hcl : IsClosed trapezoid :=
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)).and
        (isClosed_le (by fun_prop) (by fun_prop))
    have hcp : IsCompact trapezoid :=
      (LadderGraph.isCompact_box (-5) 5 0 1).of_isClosed_subset hcl fun x hx =>
        ⟨abs_le.1 (show |x 0| ≤ 5 by linarith [hx.2, hx.1.2]), hx.1⟩
    have hi : (interior trapezoid).Nonempty := by
      refine ⟨!₂[0, 1 / 2], mem_interior.2
        ⟨{x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}, fun x hx => ?_, ?_, by norm_num⟩⟩
      · exact ⟨Ioo_subset_Icc_self hx.2, by
          nlinarith [abs_lt.2 hx.1, hx.2.1, abs_nonneg (x 0)]⟩
      · exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
    obtain ⟨h, -, h', -⟩ :=
      exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hcp.isBounded
    rw [hcl.closure_eq] at h'
    exact ⟨(((straighten k).image _).trans (Homeomorph.setCongr (image_straighten k))).trans
      ((h.image _).trans (Homeomorph.setCongr h'))⟩

/-- The middle of the bar. -/
def base : region :=
  ⟨!₂[10, 23 / 2], mem_region_iff.2 ⟨by norm_num, fun k => by
    fin_cases k <;> norm_num [mid]⟩⟩

open Classical in
/-- The strips in the region. -/
def strip (e : Fin (3 + 3)) (q : ℝ × ℝ) : region :=
  if h : stripPlane e q ∈ region then ⟨_, h⟩ else base

/-- On the square the strips are those in the plane. -/
theorem coe_strip (e : Fin (3 + 3)) {q : ℝ × ℝ} (hq : q ∈ rect) :
    (strip e q : EuclideanSpace ℝ (Fin 2)) = stripPlane e q := by
  have h : stripPlane e q ∈ region := comb_subset_region (stripPlane_mem_comb e hq)
  simp only [strip, dif_pos h]

/-- The strips in the plane are smooth. -/
theorem contDiff_stripPlane (e : Fin (3 + 3)) : ContDiff ℝ ∞ (stripPlane e) := by
  induction e using Fin.addCases with
  | left k => rw [stripPlane, Fin.addCases_left]; unfold loopPlane; fun_prop
  | right k => rw [stripPlane, Fin.addCases_right]; unfold stickPlane width; fun_prop

/-- The strips in the plane are immersed. -/
theorem fderiv_stripPlane_injective (e : Fin (3 + 3)) {q : ℝ × ℝ} (hq : q ∈ rect) :
    Function.Injective (fderiv ℝ (stripPlane e) q) := by
  have hs := hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have ht := hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  obtain ⟨⟨a, b⟩, c, d⟩ := hq
  induction e using Fin.addCases with
  | left k =>
    rw [stripPlane, Fin.addCases_left]
    have hy := (hs.sub_const 7).mul_const (2 : ℝ)⁻¹
    have hder : fderiv ℝ (loopPlane k) q = _ :=
      (((((ht.const_mul 2).sub_const 1).mul ((hy.const_sub 8).mul_const (3 : ℝ)⁻¹)).const_add
          (mid k)).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) |>.add
        (hy.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))).fderiv
    rw [hder]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp at e₀ e₁
    have : 8 - (q.2 - 7) * (2 : ℝ)⁻¹ ≠ 0 := by linarith
    simp [e₁, this] at e₀
    exact Prod.ext e₀ e₁
  | right k =>
    rw [stripPlane, Fin.addCases_right]
    have hy := (ht.const_mul 2).const_add (9 : ℝ)
    have hder : fderiv ℝ (stickPlane k) q = _ :=
      (((hs.mul ((hy.add_const 130).mul_const (30 : ℝ)⁻¹)).const_add
          (mid k)).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) |>.add
        (hy.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))).fderiv
    rw [hder]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp at e₀ e₁
    have : (9 + 2 * q.1 + 130) * (30 : ℝ)⁻¹ ≠ 0 := by
      have : 0 < 9 + 2 * q.1 + 130 := by linarith
      positivity
    simp [e₁, this] at e₀
    exact Prod.ext e₁ e₀

/-- The strips are smooth on the square. -/
theorem contMDiffOn_strip (e : Fin (3 + 3)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (strip e) rect := fun q hq =>
  (ContMDiffWithinAt.subtypeVal_comp_iff region (strip e) rect q).1
    (((contDiff_stripPlane e).contMDiff q).contMDiffWithinAt.congr
      (fun _ hp => coe_strip e hp) (coe_strip e hq))

/-- The strips are immersed. -/
theorem mfderivWithin_strip_injective (e : Fin (3 + 3)) :
    ∀ q ∈ rect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (strip e) rect q) := by
  intro q hq
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) rect q :=
    ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
  refine Function.Injective.of_comp
    (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : region → _) (strip e q)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp_mfderivWithin q
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiffOn_strip e q hq).mdifferentiableWithinAt (by simp)) hu,
    mfderivWithin_congr (f₁ := Subtype.val ∘ strip e) (f := stripPlane e)
      (fun _ hp => coe_strip e hp) (coe_strip e hq),
    mfderivWithin_eq_mfderiv hu
      ((contDiff_stripPlane e).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact fderiv_stripPlane_injective e hq

/-- Two points of strips are equal only with equal edges and parameters. -/
theorem strip_eq {e e' : Fin (3 + 3)} {q q' : ℝ × ℝ} (hq : q ∈ rect) (hq' : q' ∈ rect)
    (h : strip e q = strip e' q') : e = e' ∧ q = q' := by
  have h' : stripPlane e q = stripPlane e' q' := by
    rw [← coe_strip e hq, ← coe_strip e' hq', h]
  have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h'
  have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h'
  induction e using Fin.addCases with
  | left k =>
    induction e' using Fin.addCases with
    | left j =>
      simp only [stripPlane, Fin.addCases_left] at h₀ h₁
      obtain ⟨a, b, c, -⟩ := loopPlane_mem k hq
      obtain ⟨a', b', c', -⟩ := loopPlane_mem j hq'
      rw [← h₀, ← h₁] at c'
      obtain rfl : k = j := eq_of_abs_sub_lt (by linarith) (by linarith)
      obtain ⟨e₀, e₁⟩ := loopPlane_apply k q
      obtain ⟨f₀, f₁⟩ := loopPlane_apply k q'
      have hs : q.2 = q'.2 := by linarith
      rw [h₀, f₀, hs] at e₀
      have : (8 - (q'.2 - 7) / 2) / 3 ≠ 0 := by linarith [hq'.2.2]
      exact ⟨rfl, Prod.ext (by linarith [mul_right_cancel₀ this e₀]) hs⟩
    | right j =>
      simp only [stripPlane, Fin.addCases_left, Fin.addCases_right] at h₁
      linarith [(loopPlane_mem k hq).2.1, (stickPlane_mem j hq').1]
  | right k =>
    induction e' using Fin.addCases with
    | left j =>
      simp only [stripPlane, Fin.addCases_left, Fin.addCases_right] at h₁
      linarith [(loopPlane_mem j hq').2.1, (stickPlane_mem k hq).1]
    | right j =>
      simp only [stripPlane, Fin.addCases_right] at h₀ h₁
      obtain ⟨a, b, c⟩ := stickPlane_mem k hq
      obtain ⟨a', b', c'⟩ := stickPlane_mem j hq'
      rw [← h₀, ← h₁] at c'
      obtain rfl : k = j :=
        eq_of_abs_sub_lt (abs_sub_lt_of_frame b c) (abs_sub_lt_of_frame b c')
      obtain ⟨e₀, e₁⟩ := stickPlane_apply k q
      obtain ⟨f₀, f₁⟩ := stickPlane_apply k q'
      have ht : q.1 = q'.1 := by linarith
      rw [h₀, f₀, ht] at e₀
      have : width (9 + 2 * q'.1) ≠ 0 := by unfold width; linarith [hq'.1.1]
      exact ⟨rfl, Prod.ext ht (mul_right_cancel₀ this e₀).symm⟩

/-- A point of a strip lies in a disc only at an end of the strip there. -/
theorem end_of_mem_disc {e : Fin (3 + 3)} {v : Fin 4} {q : ℝ × ℝ} (hq : q ∈ rect)
    (h : stripPlane e q ∈ discPlane v) :
    ∃ b : Bool, ends e b = v ∧ q.1 = if b then 1 else 0 := by
  induction e using Fin.addCases with
  | left k =>
    simp only [stripPlane, Fin.addCases_left] at h
    obtain ⟨a, b, c, -⟩ := loopPlane_mem k hq
    induction v using Fin.lastCases with
    | last =>
      rw [discPlane, Fin.lastCases_last] at h
      linarith [h.2.1]
    | cast j =>
      rw [discPlane, Fin.lastCases_castSucc] at h
      obtain rfl : k = j :=
        eq_of_abs_sub_lt (abs_sub_lt_of_frame (by linarith) c) (abs_sub_lt_of_frame (by linarith) h.1)
      have ht := (le_max_right _ _).trans h.2.1
      obtain ⟨e₀, e₁⟩ := loopPlane_apply k q
      have hpos : 0 < (8 - (q.2 - 7) / 2) / 3 := by linarith [hq.2.2]
      rw [e₀, e₁, abs_mul, abs_of_pos hpos] at ht
      have habs : 1 ≤ |2 * q.1 - 1| := by nlinarith
      rcases le_abs.1 habs with h' | h'
      · exact ⟨true, by simp [ends], by simp; linarith [hq.1.2]⟩
      · exact ⟨false, by simp [ends], by simp; linarith [hq.1.1]⟩
  | right k =>
    simp only [stripPlane, Fin.addCases_right] at h
    obtain ⟨a, b, c⟩ := stickPlane_mem k hq
    obtain ⟨-, e₁⟩ := stickPlane_apply k q
    induction v using Fin.lastCases with
    | last =>
      rw [discPlane, Fin.lastCases_last] at h
      exact ⟨true, by simp only [ends, Fin.addCases_right]; rfl, by simp; linarith [h.2.1, hq.1.2]⟩
    | cast j =>
      rw [discPlane, Fin.lastCases_castSucc] at h
      obtain rfl : k = j :=
        eq_of_abs_sub_lt (abs_sub_lt_of_frame b c) (abs_sub_lt_of_frame b h.1)
      exact ⟨false, by simp only [ends, Fin.addCases_right]; rfl, by simp; linarith [h.2.2, hq.1.1]⟩

/-- The ends of a strip lie in their discs. -/
theorem end_mem_disc (e : Fin (3 + 3)) (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    stripPlane e (if b then 1 else 0, s) ∈ discPlane (ends e b) := by
  have hq : ((if b then 1 else 0 : ℝ), s) ∈ rect := ⟨by cases b <;> simp, hs⟩
  induction e using Fin.addCases with
  | left k =>
    simp only [stripPlane, ends, Fin.addCases_left, discPlane, Fin.lastCases_castSucc]
    obtain ⟨a, a', c, -⟩ := loopPlane_mem k hq
    refine ⟨c, max_le a ?_, by linarith⟩
    obtain ⟨e₀, e₁⟩ := loopPlane_apply k ((if b then 1 else 0 : ℝ), s)
    rw [e₀, e₁, abs_mul,
      abs_of_pos (show 0 < (8 - (s - 7) / 2) / 3 by linarith [hs.2])]
    cases b <;> norm_num <;> linarith
  | right k =>
    simp only [stripPlane, ends, Fin.addCases_right, discPlane]
    obtain ⟨a, a', c⟩ := stickPlane_mem k hq
    obtain ⟨-, e₁⟩ := stickPlane_apply k ((if b then 1 else 0 : ℝ), s)
    have hout := (mem_outline_of_frame (by linarith) a' c).1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_castSucc] at *
      exact ⟨c, max_le (by linarith) (by linarith [abs_nonneg (stickPlane k (0, s) 0 - mid k)]),
        by linarith⟩
    · simp only [↓reduceIte, Fin.lastCases_last] at *
      exact ⟨hout, by linarith, by linarith⟩

/-- The banded graph: the edges `0, 1, 2` are the loops and `3, 4, 5` their sticks, which meet in
the vertex `3`. -/
def graph : StripGraph region 4 6 where
  ends := ends
  disc v := (↑) ⁻¹' discPlane v
  strip := strip
  valence_le := by decide
  disc_homeomorph v := by
    obtain ⟨e⟩ := discPlane_homeomorph v
    have hr : discPlane v ⊆ range ((↑) : region → EuclideanSpace ℝ (Fin 2)) :=
      fun x hx => ⟨⟨x, comb_subset_region (discPlane_subset_comb v hx)⟩, rfl⟩
    exact ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset hr))).trans e⟩
  disjoint_disc v w hvw := by
    rw [Set.disjoint_left]
    intro x hx hx'
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => exact hvw rfl
      | cast k =>
        simp only [discPlane, mem_preimage, Fin.lastCases_last, Fin.lastCases_castSucc] at hx hx'
        linarith [hx.2.1, hx'.2.2]
    | cast j =>
      induction w using Fin.lastCases with
      | last =>
        simp only [discPlane, mem_preimage, Fin.lastCases_last, Fin.lastCases_castSucc] at hx hx'
        linarith [hx'.2.1, hx.2.2]
      | cast k =>
        simp only [discPlane, mem_preimage, Fin.lastCases_castSucc] at hx hx'
        exact hvw (congrArg _ (eq_of_abs_sub_lt
          (abs_sub_lt_of_frame (by linarith [hx.2.2]) hx.1)
          (abs_sub_lt_of_frame (by linarith [hx'.2.2]) hx'.1)))
  contMDiffOn_strip := contMDiffOn_strip
  mfderivWithin_strip_injective := mfderivWithin_strip_injective
  strip_injective _ _ _ hq _ hq' h := strip_eq hq hq' h
  strip_inter_disc e v := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      rw [mem_preimage, coe_strip e hq] at hx
      obtain ⟨b, hb, hq1⟩ := end_of_mem_disc hq hx
      exact ⟨b, hb, q.2, hq.2, by rw [← hq1]⟩
    · rintro ⟨b, rfl, s, hs, rfl⟩
      have hq : ((if b then 1 else 0 : ℝ), s) ∈ rect := ⟨by cases b <;> simp, hs⟩
      refine ⟨mem_image_of_mem _ hq, ?_⟩
      rw [mem_preimage, coe_strip e hq]
      exact end_mem_disc e b hs

/-- The discs and strips make the comb. -/
theorem support_graph : graph.support = (↑) ⁻¹' comb := by
  ext x
  constructor
  · rintro (h | h)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact discPlane_subset_comb v hv
    · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
      show (strip e q : EuclideanSpace ℝ (Fin 2)) ∈ comb
      rw [coe_strip e hq]
      exact stripPlane_mem_comb e hq
  · rintro ⟨hx, hh⟩
    have hstrip : ∀ e : Fin (3 + 3), ∀ q ∈ rect, stripPlane e q = x.1 → x ∈ graph.support :=
      fun e q hq h =>
        Or.inr (mem_iUnion.2 ⟨e, q, hq, Subtype.ext ((coe_strip e hq).trans h)⟩)
    rcases le_or_gt 11 (x.1 1) with h11 | h11
    · refine Or.inl (mem_iUnion.2 ⟨Fin.last 3, ?_⟩)
      show x.1 ∈ discPlane (Fin.last 3)
      rw [discPlane, Fin.lastCases_last]
      exact ⟨hx.1, h11, hx.2.2⟩
    · obtain ⟨k, hk⟩ := exists_frame hx h11
      have h4 : -4 ≤ x.1 1 := (bottom_mem _).1.trans hx.2.1
      rcases le_or_gt 9 (x.1 1) with h9 | h9
      · refine hstrip (Fin.natAdd 3 k) ((x.1 1 - 9) / 2, (x.1 0 - mid k) / width (x.1 1))
          ⟨⟨by linarith, by linarith⟩, ?_⟩ ?_
        · have hw : 0 < width (x.1 1) := by unfold width; linarith
          obtain ⟨a, b⟩ := abs_le.1 (show |x.1 0 - mid k| ≤ width (x.1 1) by unfold width; linarith)
          exact ⟨(le_div_iff₀ hw).2 (by linarith), (div_le_one hw).2 b⟩
        · rw [stripPlane, Fin.addCases_right]
          have hy : 9 + 2 * ((x.1 1 - 9) / 2) = x.1 1 := by ring
          have hw : width (x.1 1) ≠ 0 := by unfold width; linarith
          ext i
          fin_cases i <;> simp [stickPlane, hy, div_mul_cancel₀ _ hw]
      · rcases le_or_gt (tent (x.1 0 - mid k)) (x.1 1) with ht | ht
        · refine Or.inl (mem_iUnion.2 ⟨k.castSucc, ?_⟩)
          show x.1 ∈ discPlane k.castSucc
          rw [discPlane, Fin.lastCases_castSucc]
          exact ⟨hk, ht, h9.le⟩
        · have hd : x.1 1 < 8 - 3 * |x.1 0 - mid k| :=
            (lt_max_iff.1 ht).resolve_left (by linarith)
          have h3 : x.1 1 ≤ -3 := by
            by_contra h3
            exact hh k ⟨not_le.1 h3, by linarith⟩
          have hpos : 0 < (8 - x.1 1) / 3 := by linarith
          obtain ⟨a, b⟩ := abs_le.1 (show |x.1 0 - mid k| ≤ (8 - x.1 1) / 3 by linarith)
          refine hstrip (Fin.castAdd 3 k)
            (((x.1 0 - mid k) / ((8 - x.1 1) / 3) + 1) / 2, 2 * x.1 1 + 7)
            ⟨⟨?_, ?_⟩, by linarith, by linarith⟩ ?_
          · have := (le_div_iff₀ hpos).2
              (show -1 * ((8 - x.1 1) / 3) ≤ x.1 0 - mid k by linarith)
            linarith
          · have := (div_le_one hpos).2 b
            linarith
          · rw [stripPlane, Fin.addCases_left]
            have hu : 2 * (((x.1 0 - mid k) / ((8 - x.1 1) / 3) + 1) / 2) - 1 =
                (x.1 0 - mid k) / ((8 - x.1 1) / 3) := by ring
            ext i
            fin_cases i <;> simp [loopPlane, hu, div_mul_cancel₀ _ hpos.ne']

/-- The gauge of a hole: less than one in it, one on its boundary, homogeneous. -/
def gauge (d : EuclideanSpace ℝ (Fin 2)) : ℝ := max (-d 1 / 3) ((d 1 + 3 * |d 0|) / 8)

/-- The centre of a hole. -/
def centre (k : Fin 3) : EuclideanSpace ℝ (Fin 2) := !₂[mid k, 0]

/-- The holes in terms of the gauge. -/
theorem mem_hole_iff {k : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hole k ↔ gauge (x - centre k) < 1 := by
  simp only [hole, gauge, mem_ofPred_eq, max_lt_iff]
  simp [centre]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- A point of gauge at most one lies in the outline and outside the other holes. -/
theorem of_gauge_le {k : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} (h : gauge (x - centre k) ≤ 1) :
    x ∈ outline ∧ ∀ j, j ≠ k → x ∉ hole j := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 h
  simp [centre] at h₁ h₂
  have h₀ := abs_nonneg (x 0 - mid k)
  exact ⟨mem_outline_of_frame (k := k) (by linarith) (by linarith) (by linarith),
    fun j hj hx => hj (eq_of_abs_sub_lt (by linarith [hx.1, hx.2]) (by linarith))⟩

/-- The gauge is positive on the vectors longer than `5 / 2`. -/
theorem gauge_pos {d : EuclideanSpace ℝ (Fin 2)} (hd : 25 / 4 < d 0 ^ 2 + d 1 ^ 2) :
    0 < gauge d := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 (not_lt.1 h)
  have := abs_nonneg (d 0)
  have h₃ : d 1 = 0 := by linarith
  have h₄ : |d 0| = 0 := by linarith
  rw [abs_eq_zero.1 h₄, h₃] at hd
  norm_num at hd

/-- The gauge is homogeneous for positive factors. -/
theorem gauge_smul {r : ℝ} (hr : 0 ≤ r) (d : EuclideanSpace ℝ (Fin 2)) :
    gauge (r • d) = r * gauge d := by
  rw [gauge, gauge, mul_max_of_nonneg _ _ hr]
  simp [abs_mul, abs_of_nonneg hr]
  congr 1 <;> ring

/-- The displacement that pushes a point out of a hole. -/
def displace (k : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((min 1 (gauge (x - centre k)))⁻¹ - 1) • (x - centre k)

/-- The nearest point of the outline in the horizontal and then in the vertical direction. -/
def clampPoint (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[max (-5) (min 25 (x 0)), max (bottom (max (-5) (min 25 (x 0)))) (min 12 (x 1))]

/-- A clamped point is in the outline, and a point of the outline stays. -/
theorem clampPoint_spec (x : EuclideanSpace ℝ (Fin 2)) :
    clampPoint x ∈ outline ∧ (x ∈ outline → clampPoint x = x) := by
  refine ⟨⟨by simp [clampPoint]; norm_num, by simp [clampPoint], ?_⟩, fun h => ?_⟩
  · simp only [clampPoint]
    simpa using (bottom_mem (max (-5) (min 25 (x 0)))).2.trans (by norm_num)
  · have h0 : max (-5) (min 25 (x 0)) = x 0 := by
      rw [min_eq_right h.1.2, max_eq_right h.1.1]
    ext i
    fin_cases i <;> simp [clampPoint, h0, min_eq_right h.2.2, max_eq_right h.2.1]

/-- The retraction onto the comb. -/
def retraction (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  clampPoint (x + ∑ k, displace k x)

/-- The retraction of a point of the region, and the segment to it. -/
theorem retraction_spec {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ region) :
    retraction x ∈ comb ∧ (x ∈ comb → retraction x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • retraction x ∈ region := by
  have hzero : ∀ k, x ∉ hole k → displace k x = 0 := fun k h => by
    rw [displace, min_eq_left (not_lt.1 (mem_hole_iff.not.1 h)), inv_one, sub_self, zero_smul]
  have hdisc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ outline,
      ((1 - t) • x + t • r) 0 ^ 2 + ((1 - t) • x + t • r) 1 ^ 2 < 1600 := by
    intro t ht r hr
    obtain ⟨⟨a, b⟩, c, d⟩ := hr
    have h1 := (mem_region_iff.1 hx).1
    have h2 : r 0 ^ 2 + r 1 ^ 2 < 1600 := by nlinarith [(bottom_mem (r 0)).1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have e : (1 - t) * (x 0 ^ 2 + x 1 ^ 2) + t * (r 0 ^ 2 + r 1 ^ 2) -
        (((1 - t) * x 0 + t * r 0) ^ 2 + ((1 - t) * x 1 + t * r 1) ^ 2) =
        t * (1 - t) * ((x 0 - r 0) ^ 2 + (x 1 - r 1) ^ 2) := by ring
    have e' : 0 ≤ t * (1 - t) * ((x 0 - r 0) ^ 2 + (x 1 - r 1) ^ 2) :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (by positivity)
    rcases ht.2.lt_or_eq with ht' | ht'
    · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 ht'), mul_le_mul_of_nonneg_left h2.le ht.1]
    · subst ht'
      linarith
  by_cases hh : ∃ k, x ∈ hole k
  · obtain ⟨k, hk⟩ := hh
    have hg := mem_hole_iff.1 hk
    have hother := (of_gauge_le hg.le).2
    have hsum : ∑ j, displace j x = displace k x :=
      Finset.sum_eq_single k (fun j _ hj => hzero j (hother j hj)) (by simp)
    have hxk := (mem_region_iff.1 hx).2 k
    have hpos := gauge_pos (d := x - centre k) (by simpa [centre] using hxk)
    set γ := gauge (x - centre k) with hγ
    have hp : x + ∑ j, displace j x = centre k + γ⁻¹ • (x - centre k) := by
      rw [hsum, displace, ← hγ, min_eq_right hg.le]; module
    have hgp : gauge (x + ∑ j, displace j x - centre k) = 1 := by
      rw [hp, add_sub_cancel_left, gauge_smul (inv_nonneg.2 hpos.le), ← hγ,
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨hR, hN⟩ := of_gauge_le hgp.le
    have hr : retraction x = centre k + γ⁻¹ • (x - centre k) := by
      rw [retraction, (clampPoint_spec _).2 hR, hp]
    refine ⟨?_, fun h => absurd hk (h.2 k), fun t ht => ?_⟩
    · rw [hr, ← hp]
      refine ⟨hR, fun j => ?_⟩
      rcases eq_or_ne j k with rfl | hj
      · rw [mem_hole_iff, hgp]; exact lt_irrefl _
      · exact hN j hj
    · have hi : 1 ≤ γ⁻¹ := one_le_inv_iff₀.2 ⟨hpos, hg.le⟩
      have he : (1 - t) • x + t • retraction x - centre k =
          (1 + t * (γ⁻¹ - 1)) • (x - centre k) := by rw [hr]; module
      have hl : 1 ≤ 1 + t * (γ⁻¹ - 1) := by nlinarith [ht.1]
      have hle : gauge ((1 - t) • x + t • retraction x - centre k) ≤ 1 := by
        rw [he, gauge_smul (by linarith), ← hγ]
        have h1 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hg.le)
        have h2 : γ⁻¹ * γ = 1 := inv_mul_cancel₀ hpos.ne'
        nlinarith
      obtain ⟨hO, hO'⟩ := of_gauge_le hle
      refine mem_region_iff.2 ⟨hdisc t ht _ (by rw [hr, ← hp]; exact hR), fun j => ?_⟩
      rcases eq_or_ne j k with rfl | hj
      · have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
        have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
        simp only [centre] at e₀ e₁
        simp at e₀ e₁
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [e₀, e₁, mul_pow, mul_pow, ← mul_add]
        nlinarith [one_le_pow₀ hl (n := 2)]
      · have := hO' j hj
        by_contra hc
        exact this (mem_hole_of_near hc)
  · push Not at hh
    have hsum : ∑ j, displace j x = 0 := Finset.sum_eq_zero fun j _ => hzero j (hh j)
    have hr : retraction x = clampPoint x := by rw [retraction, hsum, add_zero]
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, (1 - t) • x + t • clampPoint x ∉ hole k := by
      intro t ht k hk
      obtain ⟨hO, -⟩ := of_gauge_le (mem_hole_iff.1 hk).le
      set z := (1 - t) • x + t • clampPoint x with hz
      have hk0 : |z 0 - mid k| < 4 := by linarith [hk.1, hk.2]
      have hz0 : z 0 ∈ Ioo (-5 : ℝ) 25 := by
        obtain ⟨a, b⟩ := abs_lt.1 hk0
        fin_cases k <;> norm_num [mid] at a b <;> constructor <;> linarith
      have hz1 : z 1 ∈ Ioo (bottom (z 0)) 12 := by
        rw [bottom_eq (k := k) (by linarith)]
        refine ⟨max_lt (by linarith [hk.1]) ?_, by linarith [hk.2, abs_nonneg (z 0 - mid k)]⟩
        exact (min_le_right _ _).trans_lt (by linarith [hk.1, hk.2])
      have hc0 : clampPoint x 0 = max (-5) (min 25 (x 0)) := by simp [clampPoint]
      have hx0 : x 0 ∈ Ioo (-5 : ℝ) 25 := lerp_clamp (by norm_num) ht
        (by simpa [hz, hc0] using hz0)
      have hm : max (-5) (min 25 (x 0)) = x 0 := by
        rw [min_eq_right hx0.2.le, max_eq_right hx0.1.le]
      have hz0' : z 0 = x 0 := by simp [hz, clampPoint, hm]; ring
      have hx1 : x 1 ∈ Ioo (bottom (x 0)) 12 := lerp_clamp
        (by linarith [(bottom_mem (x 0)).2]) ht (by
          rw [hz0'] at hz1; simpa [hz, clampPoint, hm] using hz1)
      have hxO : x ∈ outline := ⟨Ioo_subset_Icc_self hx0, hx1.1.le, hx1.2.le⟩
      have : z = x := by rw [hz, (clampPoint_spec x).2 hxO]; module
      exact hh k (this ▸ hk)
    have hout := (clampPoint_spec x).1
    refine ⟨hr ▸ ⟨hout, fun k => ?_⟩, fun h => hr.trans ((clampPoint_spec x).2 h.1), fun t ht => ?_⟩
    · simpa using key 1 ⟨zero_le_one, le_rfl⟩ k
    · rw [hr]
      refine mem_region_iff.2 ⟨hdisc t ht _ hout, fun k => ?_⟩
      by_contra hc
      exact key t ht k (mem_hole_of_near hc)

/-- The region retracts by deformation onto the graph. -/
theorem isDeformationRetract_support : Topology.IsDeformationRetract graph.support := by
  rw [support_graph]
  have hd : ∀ k, Continuous fun x : region => displace k x.1 := fun k => by
    have hv : Continuous fun x : region => x.1 - centre k :=
      continuous_subtype_val.sub continuous_const
    have hg : Continuous fun x : region => gauge (x.1 - centre k) := by
      unfold gauge; fun_prop
    refine (((continuous_const.min hg).inv₀ fun x => ?_).sub continuous_const).smul hv
    exact (lt_min one_pos (gauge_pos (by simpa [centre] using (mem_region_iff.1 x.2).2 k))).ne'
  have hr : Continuous fun x : region => retraction x.1 := by
    have hb : Continuous bottom := by unfold bottom; fun_prop
    have hc : Continuous clampPoint := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact hc.comp (continuous_subtype_val.add (continuous_finsetSum _ fun k _ => hd k))
  let H : C(unitInterval × region, region) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • retraction p.2.1,
      (retraction_spec p.2.2).2.2 _ p.1.2⟩,
      ((by fun_prop : Continuous fun p : unitInterval × region => (1 - (p.1 : ℝ)) • p.2.1).add
        ((by fun_prop : Continuous fun p : unitInterval × region => (p.1 : ℝ)).smul
          (hr.comp continuous_snd))).subtype_mk _⟩
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), fun x => ?_,
    ⟨{ toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl,
       prop' := fun t x hx => ?_ }⟩⟩
  · show (1 - (1 : ℝ)) • x.1 + (1 : ℝ) • retraction x.1 ∈ comb
    simpa using (retraction_spec x.2).1
  · exact Subtype.ext (by simp [H])
  · apply Subtype.ext
    show (1 - (t : ℝ)) • x.1 + (t : ℝ) • retraction x.1 = x.1
    rw [(retraction_spec x.2).2.1 hx]
    module

/-- The region is homeomorphic to the open disc with three holes, by a contraction by `10`. -/
theorem nonempty_homeomorph_region :
    Nonempty (region ≃ₜ interior (Manifold3.discWithHoles 3)) := by
  let J : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
      (Homeomorph.mulRight₀ ((10 : ℂ)⁻¹) (by norm_num))
  have hJ : ∀ x, (J x).re = x 0 / 10 ∧ (J x).im = x 1 / 10 := fun x => by
    simp [J, Complex.orthonormalBasisOneI_repr_symm_apply]
    constructor <;> ring
  have hlt : ∀ (a : ℝ) (w : ℂ), 0 ≤ a → (‖w‖ < a ↔ Complex.normSq w < a ^ 2) := fun a w ha => by
    rw [Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg w) ha]
  have hgt : ∀ (a : ℝ) (w : ℂ), 0 ≤ a → (a < ‖w‖ ↔ a ^ 2 < Complex.normSq w) := fun a w ha => by
    rw [Complex.normSq_eq_norm_sq, sq_lt_sq₀ ha (norm_nonneg w)]
  have hmem : ∀ x, x ∈ region ↔ J x ∈ interior (Manifold3.discWithHoles 3) := fun x => by
    obtain ⟨hre, him⟩ := hJ x
    rw [Manifold3.interior_discWithHoles, mem_ofPred_eq, hlt _ _ (by positivity), mem_region_iff]
    simp only [hgt _ _ (show (0 : ℝ) ≤ 1 / 4 by norm_num), Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.natCast_re, Complex.natCast_im, hre, him]
    constructor
    · rintro ⟨h, hk⟩
      refine ⟨by push_cast; nlinarith, fun j hj => ?_⟩
      have := hk ⟨j, hj⟩
      simp only [mid] at this
      nlinarith
    · rintro ⟨h, hk⟩
      refine ⟨by push_cast at h; nlinarith, fun j => ?_⟩
      have := hk j j.isLt
      simp only [mid]
      nlinarith
  have himg : J '' region = interior (Manifold3.discWithHoles 3) := by
    ext w
    obtain ⟨x, rfl⟩ := J.surjective w
    exact J.injective.mem_set_image.trans (hmem x)
  exact ⟨(J.image _).trans (Homeomorph.setCongr himg)⟩

end Skein.LollipopThreeGraph
