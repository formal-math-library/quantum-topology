/-
The pieces of sliced diagrams are the pictures of the elementary tangles in space.
-/
import Canon.Diagram.Sliced
import Canon.Tangle.Diagram
import Canon.Tangle.Elementary

/-!
# The pieces of sliced diagrams and the elementary tangles in space

A piece of a sliced diagram records which of its ends are joined and which strand passes over.  The
tangles of which the pieces are the pictures are the vertical strand, the two crossings, the cap and
the cup in a box of height `1`.  The data of every piece are those of its tangle.

## Main results

* `Diagram.Elementary.through_eq_iff`: a piece joins the ends that the arcs of its tangle join.
* `Diagram.Elementary.over_eq_true_iff`: the strand that passes over is the arc in front.
-/

open Set TangleB

namespace Diagram.Elementary

/-- The tangle in space with a given piece as its picture: a vertical strand, a crossing, a cap or a
cup.  Its arcs are directed upwards, or to the right, where `d` and `d'` are `true`. -/
noncomputable def tangle (d d' : Bool) : Elementary → Σ n, TangleB n 0
  | .id => ⟨1, strands [!d]⟩
  | .crossPos => ⟨2, crossing true d d'⟩
  | .crossNeg => ⟨2, crossing false d d'⟩
  | .max => ⟨1, cap d⟩
  | .min => ⟨1, cup d⟩

/-- The end number `x.2` of a piece, on its top side if `x.1` is `true` and on its bottom side
otherwise, as a point of the box of height `1`. -/
noncomputable def endPoint (x : Bool × ℕ) : ℝ × ℝ × ℝ := (1 / 2 + x.2, 0, if x.1 then 1 else 0)

/-- Different ends are different points. -/
theorem endPoint_injective : Function.Injective endPoint := by
  rintro ⟨b, m⟩ ⟨b', m'⟩ h
  simp only [endPoint, Prod.mk.injEq, add_right_inj, Nat.cast_inj, true_and] at h
  cases b <;> cases b' <;> simp_all

/-- The four ends of a crossing as points. -/
theorem endPoint_crossing :
    endPoint (false, 0) = (1 / 2, 0, 0) ∧ endPoint (false, 1) = (3 / 2, 0, 0) ∧
      endPoint (true, 0) = (1 / 2, 0, 1) ∧ endPoint (true, 1) = (3 / 2, 0, 1) := by
  norm_num [endPoint]

/-- Two strands that change places pass each other once, and the first of them is in front if it
bends towards the viewer. -/
theorem exists_inFront_crossArc {x y : ℝ} (hy : y ≠ 0) (e : ℝ) (d d' : Bool) :
    (∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, InFront (Curve.directed d (Curve.crossArc x y e) t)
      (Curve.directed d' (Curve.crossArc (x + y) (-y) (-e)) t')) ↔ e < 0 := by
  constructor
  · rintro ⟨t, -, t', -, h, h'⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [proj, Curve.directed, Curve.crossArc_height] at h2
    simp only [proj, Curve.directed, h2, Curve.crossArc] at h1 h'
    have h3 : Curve.smoothStep (if d' = true then t' else 1 - t') = 1 / 2 :=
      mul_left_cancel₀ hy (by linarith)
    rw [h3] at h'
    linarith
  · intro h
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Curve.directed_half, Curve.directed_half, Curve.crossArc_half, Curve.crossArc_half]
    exact ⟨Prod.ext (by simp only [proj]; ring) rfl, by simp only; linarith⟩

/-- At a crossing the first arc has a point in front of the second one in `X₊`, and the second arc
one in front of the first in `X₋`. -/
theorem exists_inFront_crossing (pos d d' : Bool) (i j : Fin 2) :
    (∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      InFront ((crossing pos d d').arc i t) ((crossing pos d d').arc j t')) ↔
      i ≠ j ∧ (i = 0 ↔ pos = true) := by
  have key : ∀ (d : Bool) (x y e t t' : ℝ), ¬ InFront (Curve.directed d (Curve.crossArc x y e) t)
      (Curve.directed d (Curve.crossArc x y e) t') := by
    intro d x y e t t' ⟨h, h'⟩
    have h2 := congrArg Prod.snd h
    simp only [proj, Curve.directed, Curve.crossArc_height] at h2
    simp only [Curve.directed, h2, lt_irrefl] at h'
  have h₁ := exists_inFront_crossArc (x := 1 / 2) one_ne_zero (crossSign pos) d d'
  have h₂ := exists_inFront_crossArc (x := 3 / 2) (neg_ne_zero.2 one_ne_zero) (-crossSign pos) d' d
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h₁
  rw [show (3 / 2 : ℝ) + -1 = 1 / 2 by norm_num, neg_neg, neg_neg] at h₂
  fin_cases i <;> fin_cases j
  · simp [crossing, key]
  · exact Iff.trans h₁ (by cases pos <;> simp [crossSign])
  · exact Iff.trans h₂ (by cases pos <;> simp [crossSign])
  · simp [crossing, key]

/-- **A piece joins the ends that the arcs of its tangle join.** -/
theorem through_eq_iff (d d' : Bool) (e : Elementary) (x y : Bool × ℕ) :
    x.2 < e.ends x.1 ∧ e.through x = y ↔ ∃ i, ∃ s ∈ ({0, 1} : Set ℝ),
      (e.tangle d d').2.arc i s = endPoint x ∧ (e.tangle d d').2.arc i (1 - s) = endPoint y := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := endPoint_crossing
  have h₄ : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  have h₅ : (3 / 2 : ℝ) + -1 = 1 / 2 := by norm_num
  obtain ⟨_ | _, _ | _ | m⟩ := x <;> cases e <;> cases d <;> cases d' <;>
    simp [tangle, strands, crossing, cap, cup, Fin.exists_fin_two, Curve.directed, ends, through,
      Curve.crossArc_zero, Curve.crossArc_one, Curve.bendArc_zero, Curve.bendArc_one,
      Curve.strand_zero, Curve.strand_one, ← h₀, ← h₁, ← h₂, ← h₃, h₄, h₅,
      endPoint_injective.eq_iff, -one_div]

/-- **The strand of a piece that passes over is the arc of its tangle in front of another one.** -/
theorem over_eq_true_iff (d d' : Bool) (e : Elementary) {x : Bool × ℕ} (hx : x.2 < e.ends x.1) :
    e.over x = true ↔ ∃ i, (∃ s ∈ ({0, 1} : Set ℝ), (e.tangle d d').2.arc i s = endPoint x) ∧
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
        InFront ((e.tangle d d').2.arc i t) ((e.tangle d d').2.arc j t') := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := endPoint_crossing
  have h₄ : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  have h₅ : (3 / 2 : ℝ) + -1 = 1 / 2 := by norm_num
  cases e
  case id => simp [over, tangle, strands, InFront]
  case max => simp [over, tangle, cap, InFront, Curve.directed, Curve.bendArc]
  case min => simp [over, tangle, cup, InFront, Curve.directed, Curve.bendArc]
  all_goals
    simp only [tangle, exists_inFront_crossing]
    obtain ⟨_ | _, _ | _ | m⟩ := x <;> cases d <;> cases d' <;>
      simp [over, ends, crossing, Fin.exists_fin_two, Curve.directed, Curve.crossArc_zero,
        Curve.crossArc_one, ← h₀, ← h₁, ← h₂, ← h₃, h₄, h₅, endPoint_injective.eq_iff, -one_div]
        at hx ⊢

end Diagram.Elementary
