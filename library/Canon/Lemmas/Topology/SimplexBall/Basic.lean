import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# The solid simplex

* `SimplexBall.solid`: the solid simplex of `ℝⁿ`: the points with nonnegative coordinates of sum at
  most one.
* `SimplexBall.tail`: forgetting the first barycentric coordinate of a point of the standard
  simplex.
* `SimplexBall.sum_tail`: the sum of the remaining coordinates is one minus the first coordinate.
* `SimplexBall.exists_tail_eq`: every point of the solid simplex comes from a point of the standard
  simplex.
* `SimplexBall.tail_mem_interior_iff`: the image of a point of the standard simplex is interior to
  the solid simplex exactly when none of its barycentric coordinates vanishes.
* `SimplexBall.exists_map_closedBall`: the standard `n`-simplex is a closed `n`-ball: there is a
  continuous injective map from the simplex onto the closed unit ball of `ℝⁿ` which sends exactly
  the points with a vanishing barycentric coordinate to the unit sphere.
-/

open Set Metric

namespace SimplexBall

variable {n : ℕ}

/-- The solid simplex of `ℝⁿ`: the points with nonnegative coordinates of sum at most one. -/
def solid (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

/-- The solid simplex is convex. -/
theorem convex_solid : Convex ℝ (solid n) := by
  intro y hy z hz a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have := hy.1 i
    have := hz.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hy.2, hz.2]

/-- The points with positive coordinates of sum less than one form an open set. -/
theorem isOpen_setOf_pos_sum_lt :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} := by
  have h : {y : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} =
      (⋂ i, {y | 0 < y i}) ∩ {y | ∑ i, y i < 1} := by
    ext y
    simp
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (PiLp.continuous_apply 2 _ i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const)

/-- The solid simplex is closed. -/
theorem isClosed_solid : IsClosed (solid n) := by
  have h : solid n = (⋂ i, {y | 0 ≤ y i}) ∩ {y | ∑ i, y i ≤ 1} := by
    ext y
    simp [solid]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const
    (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const)

/-- The solid simplex is bounded. -/
theorem isBounded_solid : Bornology.IsBounded (solid n) := by
  refine (isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).2 ⟨1, fun y hy => ?_⟩
  rw [mem_closedBall_zero_iff]
  have h1 : ‖y‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hy.2
    have h0 := hy.1 i
    have hle : y i ≤ 1 :=
      le_trans (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)) hy.2
    nlinarith
  nlinarith [norm_nonneg y]

/-- The interior of the solid simplex consists of the points with positive coordinates of sum
less than one. -/
theorem interior_solid :
    interior (solid n) = {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} := by
  refine Subset.antisymm (fun y hy => ?_)
    (interior_maximal (fun y hy => ⟨fun i => (hy.1 i).le, hy.2.le⟩) isOpen_setOf_pos_sum_lt)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hmem : ∀ (i : Fin n) (c : ℝ), |c| < ε → y + EuclideanSpace.single i c ∈ solid n := by
    intro i c hc
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single]
    simpa using hc
  refine ⟨fun i => ?_, ?_⟩
  · have h := (hmem i (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)).1 i
    simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, if_true] at h
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h := (hmem ⟨0, hn⟩ (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)).2
      simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      linarith

/-- The solid simplex has interior points. -/
theorem interior_solid_nonempty : (interior (solid n)).Nonempty := by
  rw [interior_solid]
  refine ⟨WithLp.toLp 2 fun _ => 1 / (n + 1 : ℝ), fun i => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

/-- Forgetting the first barycentric coordinate of a point of the standard simplex. -/
def tail (x : stdSimplex ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => x.1 i.succ

theorem tail_apply (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin n) :
    tail x i = x.1 i.succ := rfl

/-- The sum of the remaining coordinates is one minus the first coordinate. -/
theorem sum_tail (x : stdSimplex ℝ (Fin (n + 1))) :
    ∑ i, tail x i = 1 - x.1 0 := by
  have h := x.2.2
  rw [Fin.sum_univ_succ] at h
  simp only [tail_apply]
  linarith

theorem continuous_tail : Continuous (tail (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)

theorem tail_injective : Function.Injective (tail (n := n)) := by
  intro x y h
  have hi : ∀ i : Fin n, x.1 i.succ = y.1 i.succ := fun i => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
    simpa [tail_apply] using this
  have h0 : x.1 0 = y.1 0 := by
    have hx := sum_tail x
    have hy := sum_tail y
    rw [h] at hx
    linarith
  refine Subtype.ext (funext fun a => ?_)
  refine Fin.cases h0 hi a

theorem tail_mem_solid (x : stdSimplex ℝ (Fin (n + 1))) : tail x ∈ solid n :=
  ⟨fun i => x.2.1 i.succ, by rw [sum_tail]; linarith [x.2.1 0]⟩

/-- Every point of the solid simplex comes from a point of the standard simplex. -/
theorem exists_tail_eq {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ solid n) :
    ∃ x : stdSimplex ℝ (Fin (n + 1)), tail x = y := by
  refine ⟨⟨Fin.cons (1 - ∑ i, y i) fun i => y i, fun a => ?_, ?_⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using hy.2
    · simpa using hy.1 i
  · rw [Fin.sum_univ_succ]
    simp
  · ext i
    rw [tail_apply]
    exact Fin.cons_succ (α := fun _ => ℝ) (1 - ∑ i, y i) (fun i => y i) i

/-- The image of a point of the standard simplex is interior to the solid simplex exactly when
none of its barycentric coordinates vanishes. -/
theorem tail_mem_interior_iff (x : stdSimplex ℝ (Fin (n + 1))) :
    tail x ∈ interior (solid n) ↔ ∀ a, x.1 a ≠ 0 := by
  rw [interior_solid, mem_ofPred_eq, sum_tail]
  constructor
  · rintro ⟨h1, h2⟩ a
    refine Fin.cases ?_ (fun i => ?_) a
    · linarith
    · exact (h1 i).ne'
  · intro h
    exact ⟨fun i => lt_of_le_of_ne (x.2.1 i.succ) (h i.succ).symm,
      by linarith [lt_of_le_of_ne (x.2.1 0) (h 0).symm]⟩

/-- The standard `n`-simplex is a closed `n`-ball: there is a continuous injective map from
the simplex onto the closed unit ball of `ℝⁿ` which sends exactly the points with a vanishing
barycentric coordinate to the unit sphere. -/
theorem exists_map_closedBall (n : ℕ) :
    ∃ φ : stdSimplex ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n), Continuous φ ∧
      Function.Injective φ ∧ range φ = closedBall 0 1 ∧
        ∀ x, ‖φ x‖ = 1 ↔ ∃ a, x.1 a = 0 := by
  obtain ⟨h, hint, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_solid (n := n)) interior_solid_nonempty isBounded_solid
  rw [isClosed_solid.closure_eq] at hcl
  refine ⟨fun x => h (tail x), h.continuous.comp continuous_tail,
    h.injective.comp tail_injective, ?_, fun x => ?_⟩
  · rw [← hcl]
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨tail x, tail_mem_solid x, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := exists_tail_eq hy
      exact ⟨x, rfl⟩
  · have hle : ‖h (tail x)‖ ≤ 1 := by
      have : h (tail x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        hcl ▸ mem_image_of_mem h (tail_mem_solid x)
      simpa using this
    have hlt : ‖h (tail x)‖ < 1 ↔ ∀ a, x.1 a ≠ 0 := by
      rw [← tail_mem_interior_iff, ← mem_ball_zero_iff, ← hint, h.injective.mem_set_image]
    constructor
    · intro h1
      by_contra hne
      push Not at hne
      exact absurd (hlt.2 hne) (by rw [h1]; exact lt_irrefl 1)
    · rintro ⟨a, ha⟩
      refine le_antisymm hle (not_lt.1 fun hl => hlt.1 hl a ha)

end SimplexBall
