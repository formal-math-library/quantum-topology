/-
The standard framing of the unit circle of the plane.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Compactness.Compact

/-!
# The standard framing of the unit circle of the plane

The map `(u, t) ↦ (1 + t / 2) u` from the product of the unit circle of the plane with the
interval `[-1, 1]`, the closed unit ball of the line, is an embedding onto the closed annulus of
radii `1 / 2` and `3 / 2`.  It carries the circle of height `t = 0` onto the unit circle, the
open part `|t| < 1` onto the open annulus, and the two circles `t = ± 1` onto the circles of
radii `3 / 2` and `1 / 2`.  It serves as the example of a framed sphere in the tests of the
attaching sphere and the belt sphere of a surgery.
-/

open Set Metric

namespace Surgery

/-- The standard framing `(u, t) ↦ (1 + t / 2) u` of the unit circle of the plane, on the
product of the unit circle with the closed unit ball of the line. -/
noncomputable def circleFraming (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : EuclideanSpace ℝ (Fin 2) :=
  (1 + (p.2 : EuclideanSpace ℝ (Fin 1)) 0 / 2) • (p.1 : EuclideanSpace ℝ (Fin 2))

/-- The norm of a vector of the line is the absolute value of its coordinate. -/
theorem norm_eq_abs_coord (t : EuclideanSpace ℝ (Fin 1)) : ‖t‖ = |t 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- A vector of the line is determined by its coordinate. -/
theorem eq_of_coord_eq {s t : EuclideanSpace ℝ (Fin 1)} (h : s 0 = t 0) : s = t := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  exact h

/-- The coordinate of a point of the closed unit ball of the line lies in `[-1, 1]`. -/
theorem abs_coord_le_one (t : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    |(t : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 := by
  rw [← norm_eq_abs_coord]
  exact mem_closedBall_zero_iff.1 t.2

/-- The standard framing of the unit circle sends `(u, t)` to a point of norm `1 + t / 2`. -/
theorem norm_circleFraming (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ‖circleFraming p‖ = 1 + (p.2 : EuclideanSpace ℝ (Fin 1)) 0 / 2 := by
  have h1 := abs_le.1 (abs_coord_le_one p.2)
  have h2 : ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  rw [circleFraming, norm_smul, h2, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- The standard framing of the unit circle is the identity on the circle of height `0`. -/
theorem circleFraming_zero (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFraming (u, ⟨0, mem_closedBall_self zero_le_one⟩) = u := by
  simp only [circleFraming, PiLp.zero_apply, zero_div, add_zero, one_smul]

/-- The standard framing of the unit circle is injective. -/
theorem circleFraming_injective : Function.Injective circleFraming := by
  intro p q hpq
  have hn : (p.2 : EuclideanSpace ℝ (Fin 1)) 0 = (q.2 : EuclideanSpace ℝ (Fin 1)) 0 := by
    have h := congrArg norm hpq
    rw [norm_circleFraming, norm_circleFraming] at h
    linarith
  have h1 := abs_le.1 (abs_coord_le_one p.2)
  have hu : (p.1 : EuclideanSpace ℝ (Fin 2)) = q.1 := by
    have h : (1 + (p.2 : EuclideanSpace ℝ (Fin 1)) 0 / 2) • (p.1 : EuclideanSpace ℝ (Fin 2)) =
        (1 + (p.2 : EuclideanSpace ℝ (Fin 1)) 0 / 2) • (q.1 : EuclideanSpace ℝ (Fin 2)) := by
      have h' := hpq
      rw [circleFraming, circleFraming, ← hn] at h'
      exact h'
    exact smul_right_injective _ (by linarith : (1 + (p.2 : EuclideanSpace ℝ (Fin 1)) 0 / 2) ≠ 0) h
  exact Prod.ext (Subtype.ext hu) (Subtype.ext (eq_of_coord_eq hn))

/-- The standard framing of the unit circle is continuous. -/
theorem continuous_circleFraming : Continuous circleFraming := by
  have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 => (p.2 : EuclideanSpace ℝ (Fin 1)) 0 :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.add (h1.div_const 2))).smul (continuous_subtype_val.comp continuous_fst)

/-- The standard framing of the unit circle is an embedding. -/
theorem isEmbedding_circleFraming : Topology.IsEmbedding circleFraming :=
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  (continuous_circleFraming.isClosedEmbedding circleFraming_injective).isEmbedding

/-- A point of the plane whose norm `r` lies in `[1 / 2, 3 / 2]` is the image of a point of
height `2 (r - 1)` under the standard framing of the unit circle. -/
theorem exists_circleFraming_eq {x : EuclideanSpace ℝ (Fin 2)} (h1 : 1 / 2 ≤ ‖x‖)
    (h2 : ‖x‖ ≤ 3 / 2) :
    ∃ p, circleFraming p = x ∧ (p.2 : EuclideanSpace ℝ (Fin 1)) 0 = 2 * (‖x‖ - 1) := by
  have hx : ‖x‖ ≠ 0 := by linarith
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx]
  have ht : EuclideanSpace.single (0 : Fin 1) (2 * (‖x‖ - 1)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨(⟨_, hu⟩, ⟨_, ht⟩), ?_, ?_⟩
  · have h3 : (EuclideanSpace.single (0 : Fin 1) (2 * (‖x‖ - 1)) : EuclideanSpace ℝ (Fin 1)) 0 =
        2 * (‖x‖ - 1) := by
      simp only [PiLp.single_apply, if_true]
    simp only [circleFraming, h3]
    rw [smul_smul, show (1 + 2 * (‖x‖ - 1) / 2) * ‖x‖⁻¹ = 1 by field_simp; ring, one_smul]
  · simp only [PiLp.single_apply, if_true]

/-- The image of the standard framing of the unit circle is the closed annulus of radii `1 / 2`
and `3 / 2`. -/
theorem range_circleFraming :
    range circleFraming = {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have h1 := abs_le.1 (abs_coord_le_one p.2)
    rw [mem_ofPred_eq, norm_circleFraming]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, -⟩ := exists_circleFraming_eq h1 h2
    exact ⟨p, hp⟩

/-- The standard framing of the unit circle carries the part of height `|t| < 1` onto the open
annulus of radii `1 / 2` and `3 / 2`. -/
theorem image_circleFraming_norm_lt :
    circleFraming '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 1))‖ < 1} =
      {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 : |(p.2 : EuclideanSpace ℝ (Fin 1)) 0| < 1 := by
      rw [← norm_eq_abs_coord]
      exact hp
    have h2 := abs_lt.1 h1
    rw [mem_ofPred_eq, norm_circleFraming]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, hp0⟩ := exists_circleFraming_eq h1.le h2.le
    refine ⟨p, ?_, hp⟩
    rw [mem_ofPred_eq, norm_eq_abs_coord, hp0, abs_lt]
    constructor <;> linarith

/-- The standard framing of the unit circle carries the circle of height `0` onto the unit
circle. -/
theorem image_circleFraming_eq_zero :
    circleFraming '' {p | (p.2 : EuclideanSpace ℝ (Fin 1)) = 0} =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h0 : (p.2 : EuclideanSpace ℝ (Fin 1)) = 0 := hp
    rw [mem_sphere_zero_iff_norm, norm_circleFraming, h0]
    simp only [PiLp.zero_apply, zero_div, add_zero]
  · intro hx
    exact ⟨(⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, circleFraming_zero ⟨x, hx⟩⟩

/-- The interior of the image of the standard framing of the unit circle is the image of the
part of height `|t| < 1`. -/
theorem interior_range_circleFraming :
    interior (range circleFraming) =
      circleFraming '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 1))‖ < 1} := by
  have h1 : {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2} =
      closedBall 0 (3 / 2) ∩ (ball 0 (1 / 2))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff,
      mem_ball_zero_iff, not_lt]
    exact and_comm
  have h2 : {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2} =
      ball 0 (3 / 2) ∩ (closedBall 0 (1 / 2))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff,
      mem_ball_zero_iff, not_le]
    exact and_comm
  rw [range_circleFraming, image_circleFraming_norm_lt, h1, h2, interior_inter,
    interior_closedBall _ (by norm_num), interior_compl, closure_ball _ (by norm_num)]

/-- The unit sphere of the line has exactly two points. -/
theorem ncard_sphere_line : (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).ncard = 2 := by
  have h : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      {EuclideanSpace.single (0 : Fin 1) (1 : ℝ), EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)} := by
    ext t
    rw [mem_sphere_zero_iff_norm, norm_eq_abs_coord, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro ht
      rcases abs_eq (zero_le_one' ℝ) |>.1 ht with h1 | h1
      · exact Or.inl (eq_of_coord_eq (by simp only [h1, PiLp.single_apply, if_true]))
      · exact Or.inr (eq_of_coord_eq (by simp only [h1, PiLp.single_apply, if_true]))
    · rintro (rfl | rfl) <;> simp only [PiLp.single_apply, if_true, abs_one, abs_neg]
  rw [h]
  refine ncard_pair fun h1 => ?_
  have h2 := congrFun (congrArg (WithLp.ofLp) h1) 0
  simp only [PiLp.ofLp_single, Pi.single_eq_same] at h2
  norm_num at h2

/-- The unit sphere of the space of dimension zero is empty. -/
theorem isEmpty_sphere_zero : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  isEmpty_coe_sort.2 (sphere_eq_empty_of_subsingleton one_ne_zero)

end Surgery
