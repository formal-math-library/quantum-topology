/-
The Euler characteristic of a normal surface from angles.
-/
import Canon.Lemmas.SpineCalculus.StrictAngle.VertexLink
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
# The Euler characteristic of a normal surface from angles

Angles at the pairs of opposite edges of the tetrahedra with sum `c` in every tetrahedron and
`2 * c` around every edge give the Euler characteristic of every normal surface: `c` times it is
minus the sum of the angles at the quadrilaterals.  When all angles are positive, a connected
surface of nonnegative Euler characteristic has no quadrilateral and so is a vertex link, of Euler
characteristic zero.

## Main results

* `SpineCalculus.mul_eulerChar_eq_neg_angles`: the Euler characteristic from angles.
* `SpineCalculus.isOneEfficient_of_pos_angles`: positive angles give 1-efficiency.
* `SpineCalculus.sum_edgeCount_mul`: the angle sum around an edge, over edge incidences.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The sum of numbers at the pairs of opposite edges, weighted by the edge row of `e`, is their
sum over the edges of tetrahedra that lie in `e`. -/
theorem sum_edgeCount_mul {R : Type*} [CommSemiring R] (α : T.Tet → Fin 3 → R) (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : R) * α t j =
      ∑ p : T.Tet × TetEdge with T.edge p.1 p.2 = e, α p.1 p.2.parameterIndex := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter, ← sum_fiberwise (g := TetEdge.parameterIndex)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (g := fun _ => α t j) fun s hs => by rw [(mem_filter.1 hs).2], sum_const,
    nsmul_eq_mul, GluedTetrahedra.edgeCount, filter_filter]

/-- With angles of sum `c` in every tetrahedron and `2 * c` around every edge, `c` times the Euler
characteristic of a normal surface is minus the sum of the angles at its quadrilaterals. -/
theorem mul_eulerChar_eq_neg_angles (c : ℝ) (α : T.Tet → Fin 3 → ℝ)
    (htet : ∀ t, ∑ j, α t j = c)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2 * c) (S : T.NormalSurface) :
    c * S.eulerChar = -∑ t, ∑ j, α t j * S.quad t j := by
  -- The angles pair with the edge rows, combined by minus the weights, to `2c` times their total.
  have hpair : ∑ t, ∑ j, α t j * (ThreeDIndex.edgeSum T.incidence (-fun e => (S.edgeWeight e : ℤ))
      t j : ℝ) = -(2 * c * ∑ e, (S.edgeWeight e : ℝ)) := by
    simp only [ThreeDIndex.edgeSum, GluedTetrahedra.incidence, Pi.neg_apply, Int.cast_sum,
      Int.cast_mul, Int.cast_neg, Int.cast_natCast, mul_sum, ← sum_neg_distrib]
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← hedge e, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  -- In one tetrahedron they pair to `c` times the discs plus twice the quadrilateral angles.
  have htetra (t : T.Tet) : ∑ j, α t j * (ThreeDIndex.edgeSum T.incidence
      (-fun e => (S.edgeWeight e : ℤ)) t j : ℝ) =
      2 * (∑ j, α t j * S.quad t j) - c * ((∑ a, (S.tri t a : ℝ)) + 2 * ∑ j, (S.quad t j : ℝ)) := by
    rw [← htet t, sum_mul, mul_sum _ (fun j => α t j * S.quad t j), ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [edgeSum_neg_weight S.edgeWeight_edge]
    push_cast
    ring
  have h2 : (2 : ℝ) * S.eulerChar =
      2 * ∑ e, (S.edgeWeight e : ℝ) -
        ∑ t, ((∑ a, (S.tri t a : ℝ)) + 2 * ∑ j, (S.quad t j : ℝ)) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) S.two_mul_eulerChar
    simp only [eulerTwice] at h
    push_cast at h
    exact h
  rw [sum_congr rfl fun t _ => htetra t, sum_sub_distrib, ← mul_sum, ← mul_sum] at hpair
  linear_combination (c / 2) * h2 + (1 / 2 : ℝ) * hpair

/-- A triangulation with positive angles, of sum `c` in every tetrahedron and `2 * c` around every
edge, is 1-efficient. -/
theorem isOneEfficient_of_pos_angles (c : ℝ) (α : T.Tet → Fin 3 → ℝ) (hpos : ∀ t j, 0 < α t j)
    (htet : ∀ t, ∑ j, α t j = c)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2 * c) : T.IsOneEfficient := by
  intro S hconn hχ
  obtain ⟨d, -⟩ := hconn.1
  have hc : 0 < c := htet d.1 ▸ sum_pos (fun j _ => hpos d.1 j) univ_nonempty
  have h := mul_eulerChar_eq_neg_angles c α htet hedge S
  have hterm (t : T.Tet) (j : Fin 3) : 0 ≤ α t j * S.quad t j :=
    mul_nonneg (hpos t j).le (Nat.cast_nonneg _)
  have hsum : ∑ t, ∑ j, α t j * S.quad t j = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun t _ => sum_nonneg fun j _ => hterm t j)
    have : 0 ≤ c * (S.eulerChar : ℝ) := mul_nonneg hc.le (by exact_mod_cast hχ)
    linarith
  have hq (t : T.Tet) (j : Fin 3) : S.quad t j = 0 := by
    have hj := (sum_eq_zero_iff_of_nonneg fun j _ => hterm t j).1
      ((sum_eq_zero_iff_of_nonneg fun t _ => sum_nonneg fun j _ => hterm t j).1 hsum t
        (mem_univ t)) j (mem_univ j)
    exact_mod_cast (mul_eq_zero.1 hj).resolve_left (hpos t j).ne'
  refine ⟨?_, exists_isVertexLink_of_isConnected hconn hq⟩
  rw [hsum, neg_zero] at h
  exact_mod_cast (mul_eq_zero.1 h).resolve_left hc.ne'

end SpineCalculus

end
