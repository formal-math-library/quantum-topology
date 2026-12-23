import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Meridian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The round model of the boundary of a 4-simplex

Radial projection from the barycentre identifies the boundary of a 4-simplex with the directions
of the hyperplane of zero sums. Round the centre of a facet the orthonormal coordinates in which
its four legs are the diagonals of a cube form the node chart. Between the directions
`c a = (1, …, -4, …, 1)` of the centres of two facets a chord, widened in the plane of their common
triangle, projects to the tube chart. On the half towards `a` that chart lies in the facet `a` and
is affine across the tube.

## Main definitions

* `Canon.CraneYetter.nodeCoord`, `nodePoint`: the node chart of a facet;
* `Canon.CraneYetter.triangleShift`, `tubePoint`: the tube chart of a pair of facets.

## Main results

* `Canon.CraneYetter.nodePoint_injective`, `exists_nodePoint_eq`;
* `Canon.CraneYetter.tubePoint_eq`: the tube chart on the half towards its first facet;
* `Canon.CraneYetter.tubePoint_swap`.
-/

open Finset

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Orthonormal coordinates among four numbers of sum zero, the legs being the diagonals. -/
def nodeCoord (x : E) : Fin 4 → ℝ :=
  ![(x 0 + x 1 + x 2) / 2, (x 0 - x 1 - x 2) / 2, (-x 0 + x 1 - x 2) / 2, (-x 0 - x 1 + x 2) / 2]

/-- The node chart of the facet opposite to `k`. -/
def nodePoint (k : Fin 5) (x : E) : Fin 5 → ℝ := k.insertNth 0 fun m => 1 / 4 + nodeCoord x m

/-- The direction of the centre of the facet opposite to `k`. -/
def centreDir (k u : Fin 5) : ℝ := if u = k then -4 else 1

/-- The coordinates of sum zero on a triangle whose vector is `w`. -/
def triangleShift (q : Fin 3 → Fin 5) (w : ℂ) (u : Fin 5) : ℝ :=
  if u = q 0 then 2 / 3 * w.re else if u = q 1 then -(w.re / 3) + w.im / √3
    else if u = q 2 then -(w.re / 3) - w.im / √3 else 0

/-- The tube chart: the chord between two centres, widened in their common triangle, projected. -/
def tubePoint (a b : Fin 5) (q : Fin 3 → Fin 5) (p : ℝ × ℂ) : Fin 5 → ℝ :=
  simplexProj fun u =>
    1 / 5 + ((1 - p.1) * centreDir a u + p.1 * centreDir b u + triangleShift q p.2 u)

theorem sum_nodeCoord (x : E) : ∑ m, nodeCoord x m = 0 := by
  simp [nodeCoord, Fin.sum_univ_four]
  ring

theorem sum_sq_nodeCoord (x : E) : ∑ m, nodeCoord x m ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [nodeCoord, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

theorem nodeCoord_injective : Function.Injective nodeCoord := by
  intro x x' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [nodeCoord] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

theorem exists_nodeCoord_eq {f : Fin 4 → ℝ} (hf : ∑ m, f m = 0) : ∃ x, nodeCoord x = f := by
  rw [Fin.sum_univ_four] at hf
  refine ⟨!₂[f 0 + f 1, f 0 + f 2, f 0 + f 3], ?_⟩
  funext m
  fin_cases m <;> simp [nodeCoord] <;> linarith

theorem nodePoint_self (k : Fin 5) (x : E) : nodePoint k x k = 0 := Fin.insertNth_apply_same ..

theorem nodePoint_succAbove (k : Fin 5) (x : E) (m : Fin 4) :
    nodePoint k x (k.succAbove m) = 1 / 4 + nodeCoord x m :=
  Fin.insertNth_apply_succAbove ..

theorem nodePoint_injective (k : Fin 5) : Function.Injective (nodePoint k) := fun x x' h =>
  nodeCoord_injective <| funext fun m => by
    have := congrFun h (k.succAbove m)
    rwa [nodePoint_succAbove, nodePoint_succAbove, add_right_inj] at this

theorem sum_nodePoint (k : Fin 5) (x : E) : ∑ u, nodePoint k x u = 1 := by
  rw [Fin.sum_univ_succAbove _ k, nodePoint_self, zero_add]
  simp only [nodePoint_succAbove, sum_add_distrib, sum_nodeCoord, sum_const, card_univ,
    Fintype.card_fin]
  norm_num

/-- The node chart reaches the plane of its facet. -/
theorem exists_nodePoint_eq {k : Fin 5} {y : Fin 5 → ℝ} (h0 : y k = 0) (hsum : ∑ u, y u = 1) :
    ∃ x, nodePoint k x = y := by
  rw [Fin.sum_univ_succAbove _ k, h0, zero_add] at hsum
  obtain ⟨x, hx⟩ := exists_nodeCoord_eq (f := fun m => y (k.succAbove m) - 1 / 4)
    (by rw [sum_sub_distrib, hsum]; norm_num)
  refine ⟨x, funext fun u => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove k u with rfl | ⟨m, rfl⟩
  · rw [nodePoint_self, h0]
  · rw [nodePoint_succAbove, hx, add_sub_cancel]

variable {a b : Fin 5} {q : Fin 3 → Fin 5}

/-- The shift is supported on the triangle. -/
theorem triangleShift_eq_zero {u : Fin 5} (hu : u ∉ Set.range q) (w : ℂ) :
    triangleShift q w u = 0 := by
  simp only [Set.mem_range, not_exists] at hu
  simp [triangleShift, Ne.symm (hu 0), Ne.symm (hu 1), Ne.symm (hu 2)]

/-- The coordinates on the triangle sum to zero and have the given vector. -/
theorem triangleVector_triangleShift (hq : Function.Injective q) (w : ℂ) :
    triangleVector q (triangleShift q w) = w ∧
      triangleShift q w (q 0) + triangleShift q w (q 1) + triangleShift q w (q 2) = 0 := by
  have h10 : q 1 ≠ q 0 := hq.ne (by decide)
  have h20 : q 2 ≠ q 0 := hq.ne (by decide)
  have h21 : q 2 ≠ q 1 := hq.ne (by decide)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  refine ⟨Complex.ext ?_ ?_, ?_⟩ <;>
    simp [triangleVector, triangleShift, h10, h20, h21] <;> field_simp <;> ring

theorem abs_triangleShift_le (q : Fin 3 → Fin 5) (w : ℂ) (u : Fin 5) :
    |triangleShift q w u| ≤ 2 * ‖w‖ := by
  have hr := abs_le.1 (Complex.abs_re_le_norm w)
  have hi := abs_le.1 (Complex.abs_im_le_norm w)
  have h3 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have hi' : |w.im / √3| ≤ ‖w‖ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √3)]
    exact (div_le_self (abs_nonneg _) h3).trans (Complex.abs_im_le_norm w)
  have hi'' := abs_le.1 hi'
  have := norm_nonneg w
  rw [abs_le, triangleShift]
  constructor <;> split_ifs <;> linarith

/-- The chart is affine across the tube on the half towards `a`: it lies in that facet. -/
theorem tubePoint_eq (hab : a ≠ b) (ha : a ∉ Set.range q) (hb : b ∉ Set.range q) {s : ℝ}
    (hs : s ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 2) (u : Fin 5) :
    tubePoint a b q (s, w) u =
      (4 - 5 * s + ((1 - s) * centreDir a u + s * centreDir b u + triangleShift q w u)) /
        (5 * (4 - 5 * s)) := by
  set x : Fin 5 → ℝ := fun u =>
    1 / 5 + ((1 - s) * centreDir a u + s * centreDir b u + triangleShift q w u) with hx
  have hxa : x a = 1 / 5 + (5 * s - 4) := by
    simp only [hx, centreDir, ↓reduceIte, if_neg hab, triangleShift_eq_zero ha]
    ring
  have hle : ∀ v, x a ≤ x v := fun v => by
    have := abs_le.1 (abs_triangleShift_le q w v)
    rcases eq_or_ne v a with rfl | hv
    · exact le_rfl
    rw [hxa, hx]
    dsimp only
    by_cases hvb : v = b
    · subst hvb
      rw [triangleShift_eq_zero hb, centreDir, centreDir, if_neg hv, if_pos rfl]
      linarith
    · simp only [centreDir, if_neg hv, if_neg hvb]
      linarith
  obtain ⟨hl, i, hi⟩ := least_le (by simp) x
  have he : least x = x a := le_antisymm (hl a) (hi ▸ hle i)
  rw [tubePoint, simplexProj]
  dsimp only
  rw [show least (fun u => 1 / 5 + ((1 - s) * centreDir a u + s * centreDir b u +
    triangleShift q w u)) = x a from he, hxa, Fintype.card_fin]
  congr 1 <;> push_cast <;> ring

/-- Reversing the chord. -/
theorem tubePoint_swap (a b : Fin 5) (q : Fin 3 → Fin 5) (s : ℝ) (w : ℂ) :
    tubePoint b a q (1 - s, w) = tubePoint a b q (s, w) := by
  unfold tubePoint
  congr 1
  funext u
  ring

end Canon.CraneYetter
