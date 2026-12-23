/-
Explicit tangles with a prescribed projection to the `(x, z)`-plane: the elementary crossing as a
tangle of graphs, tangles whose projection has a triple point, a tangency or a cusp, and two
one-parameter families of single strands.  They serve as examples and counterexamples for the
notions of `Canon.Tangle.Diagram`.
-/
import Canon.Lemmas.Tangle.GraphTangle
import Canon.Lemmas.Tangle.Family
import Canon.Tangle.Elementary

open Set
open scoped ContDiff

namespace TangleB

/-! ### The elementary crossing -/

open Curve in
/-- The first coordinate of the two arcs of a crossing. -/
noncomputable def crossingX (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then 1 / 2 + smoothStep t else 3 / 2 - smoothStep t

open Curve in
/-- The second coordinate of the two arcs of a crossing. -/
noncomputable def crossingY (e : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then e * (smoothStep t * (1 - smoothStep t))
  else -(e * (smoothStep t * (1 - smoothStep t)))

/-- The elementary crossing with both strands directed upwards is a tangle of graphs. -/
theorem crossing_isGraphOf (pos : Bool) :
    (crossing pos true true).IsGraphOf crossingX (crossingY (crossSign pos)) := by
  intro i t
  fin_cases i
  · simp [crossing, Curve.directed, Curve.crossArc, crossingX, crossingY]
  · simp [crossing, Curve.directed, Curve.crossArc, crossingX, crossingY]
    ring

/-- The two arcs of a crossing lie over the same point of the plane only at height `1/2`. -/
theorem crossingX_eq_iff {i j : Fin 2} (hij : i ≠ j) {t : ℝ} :
    crossingX i t = crossingX j t ↔ t = 1 / 2 := by
  rw [← Curve.smoothStep_eq_half_iff]
  fin_cases i <;> fin_cases j <;> simp [crossingX] at hij ⊢ <;> constructor <;> intro h <;>
    linarith

/-- At height `1/2` both arcs of a crossing lie over `x = 1`. -/
theorem crossingX_half (i : Fin 2) : crossingX i (1 / 2) = 1 := by
  have h : Curve.smoothStep (1 / 2) = 1 / 2 := Curve.smoothStep_eq_half_iff.2 rfl
  fin_cases i
  · show (if (0 : Fin 2) = 0 then 1 / 2 + Curve.smoothStep (1 / 2)
      else 3 / 2 - Curve.smoothStep (1 / 2)) = 1
    rw [if_pos rfl, h]
    norm_num
  · show (if (1 : Fin 2) = 0 then 1 / 2 + Curve.smoothStep (1 / 2)
      else 3 / 2 - Curve.smoothStep (1 / 2)) = 1
    rw [if_neg (by decide), h]
    norm_num

/-- Arc `0` of a crossing moves to the right at height `1/2`. -/
theorem deriv_crossingX_zero_half : deriv (crossingX 0) (1 / 2) = 6 := by
  have e : crossingX 0 = fun t => 1 / 2 + Curve.smoothStep t := by
    funext t
    simp [crossingX]
  rw [e]
  exact (Curve.smoothStep_hasDerivAt_half.const_add (1 / 2)).deriv

/-- Arc `1` of a crossing moves to the left at height `1/2`. -/
theorem deriv_crossingX_one_half : deriv (crossingX 1) (1 / 2) = -6 := by
  have e : crossingX 1 = fun t => 3 / 2 - Curve.smoothStep t := by
    funext t
    simp [crossingX]
  rw [e]
  exact (Curve.smoothStep_hasDerivAt_half.const_sub (3 / 2)).deriv

/-- The image of a curve over `[0, 1]` does not depend on the direction in which it is run. -/
theorem Curve.directed_image (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) :
    Curve.directed fwd γ '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 := by
  cases fwd
  · ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [Curve.directed]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [Curve.directed]⟩
  · rfl

/-- Reversing strands of a crossing does not change its image. -/
theorem crossing_carrier (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).carrier = (crossing pos true true).carrier := by
  have key : ∀ i : Fin 2, (crossing pos up₀ up₁).arc i '' Icc (0 : ℝ) 1 =
      (crossing pos true true).arc i '' Icc (0 : ℝ) 1 := by
    have h0 : (crossing pos up₀ up₁).arc 0 '' Icc (0 : ℝ) 1 =
        (crossing pos true true).arc 0 '' Icc (0 : ℝ) 1 :=
      (Curve.directed_image up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos))).trans
        (Curve.directed_image true _).symm
    have h1 : (crossing pos up₀ up₁).arc 1 '' Icc (0 : ℝ) 1 =
        (crossing pos true true).arc 1 '' Icc (0 : ℝ) 1 :=
      (Curve.directed_image up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos))).trans
        (Curve.directed_image true _).symm
    exact Fin.forall_fin_two.2 ⟨h0, h1⟩
  ext p
  simp only [carrier, mem_union, mem_iUnion, key]
  constructor <;> rintro (h | ⟨j, -⟩)
  · exact Or.inl h
  · exact j.elim0
  · exact Or.inl h
  · exact j.elim0

/-- A point of an arc of a crossing lies at height `1/2` only at the parameter `1/2`. -/
theorem crossing_arc_height_eq_half (pos up₀ up₁ : Bool) (i : Fin 2) {t : ℝ}
    (h : ((crossing pos up₀ up₁).arc i t).2.2 = 1 / 2) : t = 1 / 2 := by
  fin_cases i
  · cases up₀
    · have h' : 1 - t = 1 / 2 := h
      linarith
    · exact h
  · cases up₁
    · have h' : 1 - t = 1 / 2 := h
      linarith
    · exact h

/-- The middle point of arc `0` of a crossing. -/
theorem crossing_arc_zero_half (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).arc 0 (1 / 2) = (1, crossSign pos / 4, 1 / 2) := by
  show Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) (1 / 2) = _
  rw [Curve.directed_half, Curve.crossArc_half]
  norm_num

/-- The middle point of arc `1` of a crossing. -/
theorem crossing_arc_one_half (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).arc 1 (1 / 2) = (1, -crossSign pos / 4, 1 / 2) := by
  show Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) (1 / 2) = _
  rw [Curve.directed_half, Curve.crossArc_half]
  norm_num

/-- The velocity at the middle point of a sideways strand run forwards or backwards. -/
theorem Curve.deriv_directed_crossArc_half (fwd : Bool) (a d e : ℝ) :
    deriv (Curve.directed fwd (Curve.crossArc a d e)) (1 / 2) =
      if fwd then (6 * d, 0, 1) else (-(6 * d), 0, -1) := by
  cases fwd
  · have e1 : Curve.directed false (Curve.crossArc a d e) =
        fun x => Curve.crossArc a d e (1 - x) := rfl
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e1, deriv_comp_const_sub, h12, (Curve.crossArc_hasDerivAt_half a d e).deriv]
    simp
  · exact (Curve.crossArc_hasDerivAt_half a d e).deriv

/-- The velocity of arc `0` of a crossing at its middle point: to the upper right when the arc is
directed upwards, to the lower left otherwise. -/
theorem deriv_crossing_arc_zero_half (pos up₀ up₁ : Bool) :
    deriv ((crossing pos up₀ up₁).arc 0) (1 / 2) = if up₀ then (6, 0, 1) else (-6, 0, -1) := by
  show deriv (Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos))) (1 / 2) = _
  rw [Curve.deriv_directed_crossArc_half]
  norm_num

/-- The velocity of arc `1` of a crossing at its middle point: to the upper left when the arc is
directed upwards, to the lower right otherwise. -/
theorem deriv_crossing_arc_one_half (pos up₀ up₁ : Bool) :
    deriv ((crossing pos up₀ up₁).arc 1) (1 / 2) = if up₁ then (-6, 0, 1) else (6, 0, -1) := by
  show deriv (Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos))) (1 / 2) = _
  rw [Curve.deriv_directed_crossArc_half]
  norm_num

/-! ### A tangle whose projection has a triple point -/

/-- The first coordinates of three strands through one point of the plane: two diagonals and a
vertical line. -/
def tripleX : Fin 3 → ℝ → ℝ :=
  ![fun t => 1 + 2 * t, fun t => 3 - 2 * t, fun _ => 2]

/-- The second coordinates of the three strands: they pass the common point at three different
depths. -/
def tripleY : Fin 3 → ℝ → ℝ :=
  ![fun t => -(t * (1 - t)), fun t => t * (1 - t), fun _ => 0]

/-- The three strands pass over the point `(2, 1/2)` of the plane. -/
theorem tripleX_half (i : Fin 3) : tripleX i (1 / 2) = 2 := by
  fin_cases i <;> simp [tripleX] <;> norm_num

/-- The three strands move sideways at three different rates. -/
theorem deriv_tripleX (i : Fin 3) (t : ℝ) : deriv (tripleX i) t = ![2, -2, 0] i := by
  fin_cases i <;> simp [tripleX]

/-- Three strands in the box of width `4` and height `1` whose projections pass through one
point. -/
noncomputable def tripleTangle : TangleB 3 0 :=
  ofGraphs 4 (by norm_num) tripleX tripleY
    (fun i => by fin_cases i <;> simp [tripleX] <;> fun_prop)
    (fun i => by fin_cases i <;> simp [tripleY] <;> fun_prop)
    (fun i j t _ h1 h2 => by
      fin_cases i <;> fin_cases j <;> simp [tripleX, tripleY] at h1 h2 ⊢ <;>
        (exfalso; have ht : t = 1 / 2 := by linarith
         subst ht; norm_num at h2))
    (fun i t ht => by
      have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
      have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [tripleX, tripleY] <;>
        linarith [ht.1, ht.2])
    (fun i => by fin_cases i <;> simp [tripleY])

/-- The tangle with a triple point is a tangle of graphs. -/
theorem tripleTangle_isGraphOf : tripleTangle.IsGraphOf tripleX tripleY :=
  isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _

/-! ### A tangle whose projection has a tangency -/

/-- The first coordinates of two strands whose projections touch: a vertical line and a parabola
tangent to it at height `1/2`. -/
def tangentX : Fin 2 → ℝ → ℝ :=
  ![fun _ => 1, fun t => 1 + (2 * t - 1) ^ 2]

/-- The second coordinates of the two strands. -/
def tangentY : Fin 2 → ℝ → ℝ :=
  ![fun _ => 0, fun t => t * (1 - t)]

/-- Two strands in the box of width `3` and height `1` whose projections are tangent at the point
`(1, 1/2)`. -/
noncomputable def tangentTangle : TangleB 2 0 :=
  ofGraphs 3 (by norm_num) tangentX tangentY
    (fun i => by fin_cases i <;> simp [tangentX] <;> fun_prop)
    (fun i => by fin_cases i <;> simp [tangentY] <;> fun_prop)
    (fun i j t _ h1 h2 => by
      fin_cases i <;> fin_cases j <;> simp [tangentX, tangentY] at h1 h2 ⊢ <;>
        (exfalso; have ht : t = 1 / 2 := by linarith
         subst ht; norm_num at h2))
    (fun i t ht => by
      have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
      have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have h2 : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have h3 : 0 ≤ (2 * t - 1) ^ 2 := sq_nonneg _
      fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [tangentX, tangentY] <;>
        linarith [ht.1, ht.2])
    (fun i => by fin_cases i <;> simp [tangentY])

/-- The tangle with a tangency is a tangle of graphs. -/
theorem tangentTangle_isGraphOf : tangentTangle.IsGraphOf tangentX tangentY :=
  isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _

/-- Both strands pass over `x = 1` at height `1/2`. -/
theorem tangentX_half (i : Fin 2) : tangentX i (1 / 2) = 1 := by
  fin_cases i <;> simp [tangentX]

/-- Both strands are vertical in the projection at height `1/2`. -/
theorem deriv_tangentX_half (i : Fin 2) : deriv (tangentX i) (1 / 2) = 0 := by
  fin_cases i
  · simp [tangentX]
  · have h : HasDerivAt (fun t : ℝ => 1 + (2 * t - 1) ^ 2) (0 : ℝ) (1 / 2) := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 (1 / 2) := by
        simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
      exact ((h1.fun_pow 2).const_add 1).congr_deriv (by norm_num)
    simpa [tangentX] using h.deriv

/-! ### A tangle whose projection has a cusp -/

/-- A strand over the point `x = 1/2` of the bottom line whose height is stationary at the
parameter `1/2`, where the strand runs in the direction of the `y`-axis. -/
noncomputable def cuspArc (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, t * (1 - t) * (1 - 2 * t), 4 * (t - 1 / 2) ^ 3 + 1 / 2)

/-- The velocity of the strand with a cusp. -/
theorem cuspArc_hasDerivAt (t : ℝ) :
    HasDerivAt cuspArc (0, 1 - 6 * t + 6 * t ^ 2, 12 * (t - 1 / 2) ^ 2) t := by
  have h1 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 t := hasDerivAt_const t _
  have h2 : HasDerivAt (fun t : ℝ => t * (1 - t) * (1 - 2 * t)) (1 - 6 * t + 6 * t ^ 2) t := by
    have a : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have b : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
    exact (((hasDerivAt_id' t).fun_mul a).fun_mul b).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => 4 * (t - 1 / 2) ^ 3 + 1 / 2) (12 * (t - 1 / 2) ^ 2) t := by
    have a : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 / 2)
    exact (((a.fun_pow 3).const_mul 4).add_const (1 / 2)).congr_deriv (by norm_num; ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of the strand with a cusp at the parameter `1/2` is parallel to the `y`-axis. -/
theorem deriv_cuspArc_half : deriv cuspArc (1 / 2) = (0, -(1 / 2), 0) := by
  rw [(cuspArc_hasDerivAt (1 / 2)).deriv]
  norm_num

/-- The height of the strand with a cusp is strictly increasing. -/
theorem cuspArc_height_lt {s t : ℝ} (h : s < t) : (cuspArc s).2.2 < (cuspArc t).2.2 := by
  have h3 : (s - 1 / 2) ^ 3 < (t - 1 / 2) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) (by linarith)
  simp only [cuspArc]
  linarith

/-- The strand with a cusp is injective, already in the projection. -/
theorem cuspArc_height_injective {s t : ℝ} (h : (cuspArc s).2.2 = (cuspArc t).2.2) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (cuspArc_height_lt h1).ne
  · exact h1
  · exact absurd h (cuspArc_height_lt h1).ne'

/-- One strand in the box of width `1` and height `1` whose projection has a cusp: at the
parameter `1/2` the strand is tangent to the direction of the projection. -/
noncomputable def cuspTangle : TangleB 1 0 :=
  ofStrands 1 1 one_pos one_pos (fun _ => cuspArc)
    (fun _ => by unfold cuspArc; fun_prop)
    (fun _ t _ => by
      rw [(cuspArc_hasDerivAt t).deriv]
      intro h0
      have h2 : 1 - 6 * t + 6 * t ^ 2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
      have h3 : 12 * (t - 1 / 2) ^ 2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      have ht : t = 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
      subst ht
      norm_num at h2)
    (fun i j s _ t _ h =>
      ⟨Subsingleton.elim _ _, cuspArc_height_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)⟩)
    (fun _ t ht => by
      have hu : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
      have hu' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have h0 := cuspArc_height_lt ht.1
      have h1 := cuspArc_height_lt ht.2
      have e0 : (cuspArc 0).2.2 = 0 := by norm_num [cuspArc]
      have e1 : (cuspArc 1).2.2 = 1 := by norm_num [cuspArc]
      rw [e0] at h0
      rw [e1] at h1
      refine ⟨?_, ?_, ?_, ?_, h0, h1⟩ <;> simp only [cuspArc]
      · norm_num
      · norm_num
      · nlinarith [mul_pos hu (by linarith [ht.2] : (0 : ℝ) < 1 + (1 - 2 * t))]
      · nlinarith [mul_pos hu (by linarith [ht.1] : (0 : ℝ) < 1 - (1 - 2 * t))])
    (fun _ => by
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [cuspArc])
    (fun _ => by
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [cuspArc])

/-- The arc of the tangle with a cusp. -/
@[simp] theorem cuspTangle_arc (i : Fin 1) : cuspTangle.arc i = cuspArc := rfl

/-! ### Two families of single strands -/

/-- A strand from `(1, 0, 0)` to `(1, 0, 1)` in the box of width `2` and height `1`, bent to the
right by an amount that grows smoothly from `0` at `s ≤ 0` to its full size at `s ≥ 1`. -/
noncomputable def bentStrand (s : ℝ) : TangleB 1 0 :=
  ofGraphs 2 two_pos (fun _ t => 1 + Real.smoothTransition s * (t * (1 - t))) (fun _ _ => 0)
    (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ t ht => by
      have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
      have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have h2 := Real.smoothTransition.nonneg s
      have h3 := Real.smoothTransition.le_one s
      have h4 : 0 ≤ Real.smoothTransition s * (t * (1 - t)) := mul_nonneg h2 h0
      have h5 : Real.smoothTransition s * (t * (1 - t)) ≤ 1 * (1 / 4) :=
        mul_le_mul h3 h1 h0 zero_le_one
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    (fun _ => ⟨rfl, rfl⟩)

/-- The bent strands form a smooth family. -/
theorem isSmoothFamily_bentStrand : IsSmoothFamily bentStrand := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ?_, fun j => j.elim0⟩
  show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    ((1 + Real.smoothTransition p.1 * (p.2 * (1 - p.2)), (0 : ℝ), p.2) : ℝ × ℝ × ℝ)
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst
  fun_prop

/-- The end points of the bent strands do not move. -/
theorem hasFixedEnds_bentStrand : HasFixedEnds bentStrand := by
  intro s i
  constructor <;> simp [bentStrand]

/-- A vertical strand in the box of width `1` and height `1` over a point of the bottom line that
moves smoothly from `x = 1/3` at `s ≤ 0` to `x = 2/3` at `s ≥ 1`. -/
noncomputable def slidingStrand (s : ℝ) : TangleB 1 0 :=
  ofGraphs 1 one_pos (fun _ _ => 1 / 3 + Real.smoothTransition s / 3) (fun _ _ => 0)
    (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ t _ => by
      have h2 := Real.smoothTransition.nonneg s
      have h3 := Real.smoothTransition.le_one s
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    (fun _ => ⟨rfl, rfl⟩)

/-- The sliding strands form a smooth family. -/
theorem isSmoothFamily_slidingStrand : IsSmoothFamily slidingStrand := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ?_, fun j => j.elim0⟩
  show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    ((1 / 3 + Real.smoothTransition p.1 / 3, (0 : ℝ), p.2) : ℝ × ℝ × ℝ)
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst
  fun_prop

end TangleB
