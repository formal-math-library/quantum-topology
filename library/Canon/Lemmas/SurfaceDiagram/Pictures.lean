/-
The standard smoothings of a crossing in the plane are smooth curves.
-/
import Canon.Skein.DiagramSkein
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The standard pictures of the two smoothings

The two smoothings of the cross `{p | p 0 = 0 ∨ p 1 = 0}` in the plane are the sets
`Skein.SurfaceDiagram.smoothingA` and `Skein.SurfaceDiagram.smoothingB`, defined through the
function `Skein.SurfaceDiagram.roundedAbs`.  This file collects their elementary properties.

## Main results

* `Skein.SurfaceDiagram.contDiff_roundedAbs` and the inequalities for `roundedAbs`.
* `Skein.SurfaceDiagram.mem_smoothingA_iff_of_notMem_ball`: outside the open disc of radius `2`
  the smoothing is the cross; likewise for `smoothingB`.
* `Skein.SurfaceDiagram.exists_chart_smoothingA`: near each of its points the smoothing is, in
  smooth coordinates of the plane, a coordinate axis; likewise for `smoothingB`
  (`exists_chart_smoothingB`).
-/

open scoped Manifold ContDiff Topology

namespace Skein

namespace SurfaceDiagram

/-! ### The rounded absolute value -/

/-- The quantity under the square root in `roundedAbs` is at least `1`. -/
theorem one_le_roundedAbs_radicand (u : ℝ) :
    1 ≤ u * u + Real.smoothTransition (2 - u * u) := by
  by_cases h : 1 ≤ u * u
  · linarith [Real.smoothTransition.nonneg (2 - u * u)]
  · have h1 : Real.smoothTransition (2 - u * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [h1]
    nlinarith [mul_self_nonneg u]

/-- The square of the rounded absolute value. -/
theorem roundedAbs_sq (u : ℝ) :
    roundedAbs u ^ 2 = u * u + Real.smoothTransition (2 - u * u) := by
  unfold roundedAbs
  rw [Real.sq_sqrt]
  linarith [one_le_roundedAbs_radicand u]

/-- The rounded absolute value is a smooth function. -/
theorem contDiff_roundedAbs : ContDiff ℝ ∞ roundedAbs := by
  unfold roundedAbs
  have h1 : ContDiff ℝ ∞ fun u : ℝ => u * u + Real.smoothTransition (2 - u * u) :=
    (contDiff_id.mul contDiff_id).add
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id)))
  exact h1.sqrt fun u => by linarith [one_le_roundedAbs_radicand u]

/-- The rounded absolute value is an even function. -/
theorem roundedAbs_neg (u : ℝ) : roundedAbs (-u) = roundedAbs u := by
  unfold roundedAbs
  rw [neg_mul_neg]

/-- The rounded absolute value is the absolute value where `u² ≥ 2`. -/
theorem roundedAbs_eq_abs {u : ℝ} (h : 2 ≤ u * u) : roundedAbs u = |u| := by
  unfold roundedAbs
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, Real.sqrt_mul_self_eq_abs]

/-- The rounded absolute value is at least the absolute value. -/
theorem abs_le_roundedAbs (u : ℝ) : |u| ≤ roundedAbs u := by
  unfold roundedAbs
  rw [← Real.sqrt_mul_self_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [Real.smoothTransition.nonneg (2 - u * u)])

/-- The rounded absolute value is at least `1`. -/
theorem one_le_roundedAbs (u : ℝ) : 1 ≤ roundedAbs u := by
  unfold roundedAbs
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_roundedAbs_radicand u)

/-- The rounded absolute value is positive. -/
theorem roundedAbs_pos (u : ℝ) : 0 < roundedAbs u :=
  lt_of_lt_of_le one_pos (one_le_roundedAbs u)

/-- The square of the rounded absolute value exceeds `u²` by at most `1`. -/
theorem roundedAbs_sq_le (u : ℝ) : roundedAbs u ^ 2 ≤ u * u + 1 := by
  rw [roundedAbs_sq]
  linarith [Real.smoothTransition.le_one (2 - u * u)]

/-! ### The two smoothings and the cross -/

/-- Membership in the first smoothing, in terms of squares. -/
theorem mem_smoothingA_iff_sq (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ smoothingA ↔ (p 1 - p 0) ^ 2 = roundedAbs (p 0 + p 1) ^ 2 := by
  show |p 1 - p 0| = roundedAbs (p 0 + p 1) ↔ _
  rw [sq_eq_sq_iff_abs_eq_abs, abs_of_pos (roundedAbs_pos (p 0 + p 1))]

/-- Membership in the second smoothing, in terms of squares. -/
theorem mem_smoothingB_iff_sq (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ smoothingB ↔ (p 0 + p 1) ^ 2 = roundedAbs (p 1 - p 0) ^ 2 := by
  show |p 0 + p 1| = roundedAbs (p 1 - p 0) ↔ _
  rw [sq_eq_sq_iff_abs_eq_abs, abs_of_pos (roundedAbs_pos (p 1 - p 0))]

/-- Where `(p 0 + p 1)² ≥ 2` the first smoothing is the cross. -/
theorem mem_smoothingA_iff_of_two_le {p : EuclideanSpace ℝ (Fin 2)}
    (h : 2 ≤ (p 0 + p 1) ^ 2) : p ∈ smoothingA ↔ p 0 = 0 ∨ p 1 = 0 := by
  rw [mem_smoothingA_iff_sq, roundedAbs_eq_abs (by nlinarith), sq_abs, ← mul_eq_zero]
  constructor <;> intro h' <;> nlinarith

/-- Where `(p 1 - p 0)² ≥ 2` the second smoothing is the cross. -/
theorem mem_smoothingB_iff_of_two_le {p : EuclideanSpace ℝ (Fin 2)}
    (h : 2 ≤ (p 1 - p 0) ^ 2) : p ∈ smoothingB ↔ p 0 = 0 ∨ p 1 = 0 := by
  rw [mem_smoothingB_iff_sq, roundedAbs_eq_abs (by nlinarith), sq_abs, ← mul_eq_zero]
  constructor <;> intro h' <;> nlinarith

/-- A point of the plane outside the open disc of radius `r ≥ 0` about the origin has
`p 0 ² + p 1 ² ≥ r²`. -/
theorem sq_le_of_notMem_ball {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) : r ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
  have h1 : r ≤ ‖p‖ := by simpa [Metric.mem_ball, dist_zero_right] using h
  have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp
  rw [← h2]
  exact pow_le_pow_left₀ hr h1 2

/-- Outside the open disc of radius `2` the first smoothing is the cross. -/
theorem mem_smoothingA_iff_of_notMem_ball {p : EuclideanSpace ℝ (Fin 2)}
    (h : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    p ∈ smoothingA ↔ p 0 = 0 ∨ p 1 = 0 := by
  have h4 : (2 : ℝ) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := sq_le_of_notMem_ball (by norm_num) h
  by_cases hu : 2 ≤ (p 0 + p 1) ^ 2
  · exact mem_smoothingA_iff_of_two_le hu
  · constructor
    · intro hp
      rw [mem_smoothingA_iff_sq] at hp
      have := roundedAbs_sq_le (p 0 + p 1)
      nlinarith
    · rintro (h0 | h0) <;> rw [h0] at hu h4 <;> exfalso <;> apply hu <;> nlinarith

/-- Outside the open disc of radius `2` the second smoothing is the cross. -/
theorem mem_smoothingB_iff_of_notMem_ball {p : EuclideanSpace ℝ (Fin 2)}
    (h : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    p ∈ smoothingB ↔ p 0 = 0 ∨ p 1 = 0 := by
  have h4 : (2 : ℝ) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := sq_le_of_notMem_ball (by norm_num) h
  by_cases hu : 2 ≤ (p 1 - p 0) ^ 2
  · exact mem_smoothingB_iff_of_two_le hu
  · constructor
    · intro hp
      rw [mem_smoothingB_iff_sq] at hp
      have := roundedAbs_sq_le (p 1 - p 0)
      nlinarith
    · rintro (h0 | h0) <;> rw [h0] at hu h4 <;> exfalso <;> apply hu <;> nlinarith

/-- The origin does not lie on the first smoothing. -/
theorem zero_notMem_smoothingA : (0 : EuclideanSpace ℝ (Fin 2)) ∉ smoothingA := by
  intro h
  have h1 : |(0 : ℝ) - 0| = roundedAbs (0 + 0) := by simpa [smoothingA] using h
  have h2 := one_le_roundedAbs (0 + 0)
  rw [← h1] at h2
  norm_num at h2

/-- The origin does not lie on the second smoothing. -/
theorem zero_notMem_smoothingB : (0 : EuclideanSpace ℝ (Fin 2)) ∉ smoothingB := by
  intro h
  have h1 : |(0 : ℝ) + 0| = roundedAbs (0 - 0) := by simpa [smoothingB] using h
  have h2 := one_le_roundedAbs (0 - 0)
  rw [← h1] at h2
  norm_num at h2

/-- The coordinates of the plane are continuous functions. -/
theorem continuous_plane_apply (i : Fin 2) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) => p i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous

/-- The first smoothing is a closed subset of the plane. -/
theorem isClosed_smoothingA : IsClosed smoothingA :=
  isClosed_eq ((continuous_plane_apply 1).sub (continuous_plane_apply 0)).abs
    (contDiff_roundedAbs.continuous.comp
      ((continuous_plane_apply 0).add (continuous_plane_apply 1)))

/-- The second smoothing is a closed subset of the plane. -/
theorem isClosed_smoothingB : IsClosed smoothingB :=
  isClosed_eq ((continuous_plane_apply 0).add (continuous_plane_apply 1)).abs
    (contDiff_roundedAbs.continuous.comp
      ((continuous_plane_apply 1).sub (continuous_plane_apply 0)))

/-- The first smoothing is invariant under the exchange of the two coordinates. -/
theorem swap_mem_smoothingA_iff (p : EuclideanSpace ℝ (Fin 2)) :
    (!₂[p 1, p 0] : EuclideanSpace ℝ (Fin 2)) ∈ smoothingA ↔ p ∈ smoothingA := by
  simp only [mem_smoothingA_iff_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm (p 1) (p 0), ← neg_sub (p 1) (p 0), neg_sq]

/-- The second smoothing is invariant under the exchange of the two coordinates. -/
theorem swap_mem_smoothingB_iff (p : EuclideanSpace ℝ (Fin 2)) :
    (!₂[p 1, p 0] : EuclideanSpace ℝ (Fin 2)) ∈ smoothingB ↔ p ∈ smoothingB := by
  simp only [mem_smoothingB_iff_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm (p 1) (p 0), ← neg_sub (p 1) (p 0), roundedAbs_neg]

/-- The first smoothing is invariant under the half-turn about the origin. -/
theorem neg_mem_smoothingA_iff (p : EuclideanSpace ℝ (Fin 2)) :
    -p ∈ smoothingA ↔ p ∈ smoothingA := by
  simp only [mem_smoothingA_iff_sq, PiLp.neg_apply]
  rw [← neg_add, roundedAbs_neg, ← neg_sub', neg_sq]

/-- The second smoothing is invariant under the half-turn about the origin. -/
theorem neg_mem_smoothingB_iff (p : EuclideanSpace ℝ (Fin 2)) :
    -p ∈ smoothingB ↔ p ∈ smoothingB := by
  simp only [mem_smoothingB_iff_sq, PiLp.neg_apply]
  rw [← neg_add, neg_sq, ← neg_sub', roundedAbs_neg]

/-- The first smoothing lies in the closed second and fourth quadrants. -/
theorem smoothingA_subset : smoothingA ⊆ {p | p 0 * p 1 ≤ 0} := by
  intro p hp
  rw [mem_smoothingA_iff_sq] at hp
  have h1 := abs_le_roundedAbs (p 0 + p 1)
  have h2 : (p 0 + p 1) ^ 2 ≤ roundedAbs (p 0 + p 1) ^ 2 := by
    rw [← sq_abs (p 0 + p 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  show p 0 * p 1 ≤ 0
  nlinarith

/-- The second smoothing lies in the closed first and third quadrants. -/
theorem smoothingB_subset : smoothingB ⊆ {p | 0 ≤ p 0 * p 1} := by
  intro p hp
  rw [mem_smoothingB_iff_sq] at hp
  have h1 := abs_le_roundedAbs (p 1 - p 0)
  have h2 : (p 1 - p 0) ^ 2 ≤ roundedAbs (p 1 - p 0) ^ 2 := by
    rw [← sq_abs (p 1 - p 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  show 0 ≤ p 0 * p 1
  nlinarith

/-! ### Straightening charts -/

/-- The coordinates of the plane are smooth functions. -/
theorem contDiff_plane_apply (i : Fin 2) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- The straightening map of the plane is smooth. -/
theorem contDiff_straightenPlane_toFun (s u₀ : ℝ) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) =>
      (!₂[p 0 + p 1 - u₀, p 1 - p 0 - s * roundedAbs (p 0 + p 1)] :
        EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using ((contDiff_plane_apply 0).add (contDiff_plane_apply 1)).sub contDiff_const
  · simpa using ((contDiff_plane_apply 1).sub (contDiff_plane_apply 0)).sub
      (contDiff_const.mul
        (contDiff_roundedAbs.comp ((contDiff_plane_apply 0).add (contDiff_plane_apply 1))))

/-- The inverse of the straightening map of the plane is smooth. -/
theorem contDiff_straightenPlane_invFun (s u₀ : ℝ) :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
      (!₂[((y 0 + u₀) - (y 1 + s * roundedAbs (y 0 + u₀))) / 2,
        ((y 0 + u₀) + (y 1 + s * roundedAbs (y 0 + u₀))) / 2] : EuclideanSpace ℝ (Fin 2)) := by
  have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 0 + u₀ :=
    (contDiff_plane_apply 0).add contDiff_const
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
      y 1 + s * roundedAbs (y 0 + u₀) :=
    (contDiff_plane_apply 1).add (contDiff_const.mul (contDiff_roundedAbs.comp h0))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using (h0.sub h1).div_const 2
  · simpa using (h0.add h1).div_const 2

/-- A smooth change of coordinates of the plane that straightens the graph
`p 1 - p 0 = s * roundedAbs (p 0 + p 1)` to the first coordinate axis and sends its point with
`p 0 + p 1 = u₀` to the origin. -/
noncomputable def straightenPlane (s u₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0 + p 1 - u₀, p 1 - p 0 - s * roundedAbs (p 0 + p 1)]
  invFun y := !₂[((y 0 + u₀) - (y 1 + s * roundedAbs (y 0 + u₀))) / 2,
    ((y 0 + u₀) + (y 1 + s * roundedAbs (y 0 + u₀))) / 2]
  left_inv p := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
  right_inv y := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring_nf
  continuous_toFun := (contDiff_straightenPlane_toFun s u₀).continuous
  continuous_invFun := (contDiff_straightenPlane_invFun s u₀).continuous

/-- The straightening map in coordinates. -/
theorem straightenPlane_apply (s u₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    straightenPlane s u₀ p = !₂[p 0 + p 1 - u₀, p 1 - p 0 - s * roundedAbs (p 0 + p 1)] :=
  rfl

/-- The straightening map is smooth. -/
theorem contDiff_straightenPlane (s u₀ : ℝ) : ContDiff ℝ ∞ (straightenPlane s u₀) :=
  contDiff_straightenPlane_toFun s u₀

/-- The inverse of the straightening map is smooth. -/
theorem contDiff_straightenPlane_symm (s u₀ : ℝ) : ContDiff ℝ ∞ (straightenPlane s u₀).symm :=
  contDiff_straightenPlane_invFun s u₀

/-- A point of the first smoothing satisfies `p 1 - p 0 = s * roundedAbs (p 0 + p 1)` for a sign
`s`, and this sign is the sign of `p 1 - p 0`. -/
theorem exists_sign_of_mem_smoothingA {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ smoothingA) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x 1 - x 0 = s * roundedAbs (x 0 + x 1) := by
  have h : |x 1 - x 0| = roundedAbs (x 0 + x 1) := hx
  rcases abs_cases (x 1 - x 0) with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨1, Or.inl rfl, by rw [one_mul, ← h, h1]⟩
  · exact ⟨-1, Or.inr rfl, by rw [← h, h1]; ring⟩

/-- Near each of its points the first smoothing is, in smooth coordinates of the plane centred at
the point, the first coordinate axis. -/
theorem exists_chart_smoothingA (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ smoothingA) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ x ∈ e.source ∧ e x = 0 ∧
        e '' (smoothingA ∩ e.source) = {y | y 1 = 0} ∩ e.target := by
  obtain ⟨s, hs, hxs⟩ := exists_sign_of_mem_smoothingA hx
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < s * (p 1 - p 0)} :=
    isOpen_lt continuous_const
      (continuous_const.mul ((continuous_plane_apply 1).sub (continuous_plane_apply 0)))
  refine ⟨(straightenPlane s (x 0 + x 1)).toOpenPartialHomeomorph.restrOpen _ hopen,
    (contDiff_straightenPlane s _).contDiffOn, (contDiff_straightenPlane_symm s _).contDiffOn,
    ?_, ?_, ?_⟩
  · refine ⟨Set.mem_univ _, ?_⟩
    show 0 < s * (x 1 - x 0)
    rw [hxs, ← mul_assoc, hss, one_mul]
    exact roundedAbs_pos _
  · show straightenPlane s (x 0 + x 1) x = 0
    rw [straightenPlane_apply, hxs]
    ext i
    fin_cases i <;> simp
  · set e := (straightenPlane s (x 0 + x 1)).toOpenPartialHomeomorph.restrOpen _ hopen with he
    ext y
    constructor
    · rintro ⟨p, ⟨hpA, hpS⟩, rfl⟩
      refine ⟨?_, e.map_source hpS⟩
      have hpos : 0 < s * (p 1 - p 0) := hpS.2
      have hpA' : |p 1 - p 0| = roundedAbs (p 0 + p 1) := hpA
      show (straightenPlane s (x 0 + x 1) p) 1 = 0
      rw [straightenPlane_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases hs with rfl | rfl
      · rw [abs_of_pos (by linarith)] at hpA'
        linarith
      · rw [abs_of_neg (by linarith)] at hpA'
        linarith
    · rintro ⟨hy0, hyT⟩
      refine ⟨e.symm y, ⟨?_, e.map_target hyT⟩, e.right_inv hyT⟩
      have h1 : (straightenPlane s (x 0 + x 1) (e.symm y)) 1 = 0 := by
        have h2 : straightenPlane s (x 0 + x 1) (e.symm y) = y := e.right_inv hyT
        rw [h2]
        exact hy0
      rw [straightenPlane_apply] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      show |(e.symm y) 1 - (e.symm y) 0| = roundedAbs ((e.symm y) 0 + (e.symm y) 1)
      rw [sub_eq_zero] at h1
      rw [h1, abs_mul, habs, one_mul, abs_of_pos (roundedAbs_pos _)]

/-- Straightening charts pull back along a homeomorphism of the plane that is smooth in both
directions: if a set `S` is a coordinate axis in smooth coordinates centred at `T x`, then the
preimage of `S` under `T` is a coordinate axis in smooth coordinates centred at `x`. -/
theorem exists_chart_preimage (T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (hT : ContDiff ℝ ∞ T) (hT' : ContDiff ℝ ∞ T.symm) {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h : ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ T x ∈ e.source ∧
        e (T x) = 0 ∧ e '' (S ∩ e.source) = {y | y 1 = 0} ∩ e.target) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ x ∈ e.source ∧ e x = 0 ∧
        e '' (T ⁻¹' S ∩ e.source) = {y | y 1 = 0} ∩ e.target := by
  obtain ⟨e, he, he', hx, hx0, himg⟩ := h
  refine ⟨T.transOpenPartialHomeomorph e, ?_, ?_, hx, hx0, ?_⟩
  · exact he.comp hT.contDiffOn fun p hp => hp
  · exact hT'.comp_contDiffOn he'
  · have h1 : (T.transOpenPartialHomeomorph e : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) '' (T ⁻¹' S ∩ (T.transOpenPartialHomeomorph e).source) =
        e '' (S ∩ e.source) := by
      ext y
      constructor
      · rintro ⟨p, ⟨hpS, hpe⟩, rfl⟩
        exact ⟨T p, ⟨hpS, hpe⟩, rfl⟩
      · rintro ⟨q, ⟨hqS, hqe⟩, rfl⟩
        refine ⟨T.symm q, ⟨?_, ?_⟩, ?_⟩
        · show T (T.symm q) ∈ S
          rwa [T.apply_symm_apply]
        · show T (T.symm q) ∈ e.source
          rwa [T.apply_symm_apply]
        · show e (T (T.symm q)) = e q
          rw [T.apply_symm_apply]
    rw [h1, himg]
    rfl

/-- The reflection of the plane in the second coordinate axis, as a map, is smooth. -/
theorem contDiff_mirrorPlane_toFun :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-p 0, p 1] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using (contDiff_plane_apply 0).neg
  · simpa using contDiff_plane_apply 1

/-- The reflection of the plane in the second coordinate axis. -/
noncomputable def mirrorPlane : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[-p 0, p 1]
  invFun p := !₂[-p 0, p 1]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := contDiff_mirrorPlane_toFun.continuous
  continuous_invFun := contDiff_mirrorPlane_toFun.continuous

/-- The reflection in coordinates. -/
theorem mirrorPlane_apply (p : EuclideanSpace ℝ (Fin 2)) : mirrorPlane p = !₂[-p 0, p 1] :=
  rfl

/-- The reflection is its own inverse. -/
theorem mirrorPlane_symm : mirrorPlane.symm = mirrorPlane :=
  rfl

/-- The reflection is smooth. -/
theorem contDiff_mirrorPlane : ContDiff ℝ ∞ mirrorPlane :=
  contDiff_mirrorPlane_toFun

/-- The second smoothing is the mirror image of the first under the reflection in the second
coordinate axis. -/
theorem mirrorPlane_preimage_smoothingA : mirrorPlane ⁻¹' smoothingA = smoothingB := by
  ext p
  show |(mirrorPlane p) 1 - (mirrorPlane p) 0| =
      roundedAbs ((mirrorPlane p) 0 + (mirrorPlane p) 1) ↔ |p 0 + p 1| = roundedAbs (p 1 - p 0)
  rw [mirrorPlane_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [sub_neg_eq_add, add_comm (p 1) (p 0), neg_add_eq_sub]

/-- Near each of its points the second smoothing is, in smooth coordinates of the plane centred
at the point, the first coordinate axis. -/
theorem exists_chart_smoothingB (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ smoothingB) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ x ∈ e.source ∧ e x = 0 ∧
        e '' (smoothingB ∩ e.source) = {y | y 1 = 0} ∩ e.target := by
  rw [← mirrorPlane_preimage_smoothingA] at hx ⊢
  exact exists_chart_preimage mirrorPlane contDiff_mirrorPlane
    (mirrorPlane_symm ▸ contDiff_mirrorPlane) (exists_chart_smoothingA (mirrorPlane x) hx)

end SurfaceDiagram

end Skein
