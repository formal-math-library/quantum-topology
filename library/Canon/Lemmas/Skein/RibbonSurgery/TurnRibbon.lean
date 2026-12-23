import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.Skein.RibbonPictures

/-!
# The standing ribbons of the pictures of a crossing

The standing ribbon along a half-axis (`Skein.RibbonSurgery.portRibbon`) and the standing
ribbon over the rounded corner between two half-axes (`Skein.RibbonSurgery.turnRibbon`): they
are smooth, a turning ribbon is a port ribbon on each of its ends, a turning ribbon between two
neighbouring directions is an injective immersion, and the two smoothings of the standard
crossing of ribbons are swept out, inside the standard ball, by two turning ribbons each.

## Main statements

* `Skein.RibbonSurgery.turnRibbon_of_le`, `Skein.RibbonSurgery.turnRibbon_of_ge`: the two ends
  of a turning ribbon.
* `Skein.RibbonSurgery.turnRibbon_injective`, `Skein.RibbonSurgery.injective_fderiv_turnRibbon`:
  a turning ribbon between neighbouring directions is an injective immersion.
* `Skein.RibbonSurgery.turnRibbon_eq_portRibbon`: a turning ribbon meets the port ribbons only
  along its two ends.
* `Skein.RibbonSurgery.ribbonASmoothing_inter_standardBall`,
  `Skein.RibbonSurgery.ribbonBSmoothing_inter_standardBall`: the smoothings of the standard
  crossing inside the standard ball.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KauffmanSphere (axis)

/-! ### Coordinates -/

private theorem ext3 {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private theorem portRibbon_apply_zero (d : Fin 4) (p : ℝ × ℝ) :
    portRibbon d p 0 = p.1 * (axis d).1 := rfl

private theorem portRibbon_apply_one (d : Fin 4) (p : ℝ × ℝ) :
    portRibbon d p 1 = p.1 * (axis d).2 := rfl

private theorem portRibbon_apply_two (d : Fin 4) (p : ℝ × ℝ) : portRibbon d p 2 = p.2 / 4 := rfl

private theorem turnRibbon_apply_zero (d d' : Fin 4) (p : ℝ × ℝ) :
    turnRibbon d d' p 0 =
      (smoothAbs p.1 - p.1) / 2 * (axis d).1 + (smoothAbs p.1 + p.1) / 2 * (axis d').1 := rfl

private theorem turnRibbon_apply_one (d d' : Fin 4) (p : ℝ × ℝ) :
    turnRibbon d d' p 1 =
      (smoothAbs p.1 - p.1) / 2 * (axis d).2 + (smoothAbs p.1 + p.1) / 2 * (axis d').2 := rfl

private theorem turnRibbon_apply_two (d d' : Fin 4) (p : ℝ × ℝ) :
    turnRibbon d d' p 2 = p.2 / 4 := rfl

/-- The directions of the axes are unit vectors. -/
private theorem axis_norm (d : Fin 4) : (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 := by
  fin_cases d <;> simp [axis]

/-- Neighbouring directions are perpendicular. -/
private theorem axis_perp {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    (axis d).1 * (axis d').1 + (axis d).2 * (axis d').2 = 0 := by
  rcases h with rfl | rfl <;> fin_cases d <;> simp [axis]

/-- The two coefficients of a turning ribbon are not negative. -/
private theorem coeff_nonneg (θ : ℝ) : 0 ≤ (smoothAbs θ - θ) / 2 ∧ 0 ≤ (smoothAbs θ + θ) / 2 := by
  have h := abs_le.1 (abs_le_smoothAbs θ)
  constructor <;> linarith [h.1, h.2]

/-- The coordinate of a turning ribbon along its first direction. -/
private theorem turnRibbon_dot_left {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (p : ℝ × ℝ) :
    turnRibbon d d' p 0 * (axis d).1 + turnRibbon d d' p 1 * (axis d).2 =
      (smoothAbs p.1 - p.1) / 2 := by
  rw [turnRibbon_apply_zero, turnRibbon_apply_one]
  linear_combination (smoothAbs p.1 - p.1) / 2 * axis_norm d
    + (smoothAbs p.1 + p.1) / 2 * axis_perp h

/-- The coordinate of a turning ribbon along its second direction. -/
private theorem turnRibbon_dot_right {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (p : ℝ × ℝ) :
    turnRibbon d d' p 0 * (axis d').1 + turnRibbon d d' p 1 * (axis d').2 =
      (smoothAbs p.1 + p.1) / 2 := by
  rw [turnRibbon_apply_zero, turnRibbon_apply_one]
  linear_combination (smoothAbs p.1 + p.1) / 2 * axis_norm d'
    + (smoothAbs p.1 - p.1) / 2 * axis_perp h

/-! ### Smoothness and the two ends -/

/-- The turning ribbon is smooth. -/
theorem contDiff_turnRibbon (d d' : Fin 4) : ContDiff ℝ ∞ (turnRibbon d d') := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothAbs p.1 := contDiff_smoothAbs.comp contDiff_fst
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (((hs.sub contDiff_fst).div_const 2).mul contDiff_const).add
      (((hs.add contDiff_fst).div_const 2).mul contDiff_const)
  · exact (((hs.sub contDiff_fst).div_const 2).mul contDiff_const).add
      (((hs.add contDiff_fst).div_const 2).mul contDiff_const)
  · exact contDiff_snd.div_const 4

/-- The turning ribbon comes in along the port ribbon of its first direction. -/
theorem turnRibbon_of_le (d d' : Fin 4) {θ : ℝ} (h : θ ≤ -(3 / 2)) (σ : ℝ) :
    turnRibbon d d' (θ, σ) = portRibbon d (-θ, σ) := by
  have hs : smoothAbs θ = -θ := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith)]
  refine ext3 ?_ ?_ rfl
  · rw [turnRibbon_apply_zero, portRibbon_apply_zero]
    simp only [hs]
    ring
  · rw [turnRibbon_apply_one, portRibbon_apply_one]
    simp only [hs]
    ring

/-- The turning ribbon goes out along the port ribbon of its second direction. -/
theorem turnRibbon_of_ge (d d' : Fin 4) {θ : ℝ} (h : 3 / 2 ≤ θ) (σ : ℝ) :
    turnRibbon d d' (θ, σ) = portRibbon d' (θ, σ) := by
  have hs : smoothAbs θ = θ := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
  refine ext3 ?_ ?_ rfl
  · rw [turnRibbon_apply_zero, portRibbon_apply_zero]
    simp only [hs]
    ring
  · rw [turnRibbon_apply_one, portRibbon_apply_one]
    simp only [hs]
    ring

/-- The turning ribbon run through backwards. -/
theorem turnRibbon_comm (d d' : Fin 4) (θ σ : ℝ) :
    turnRibbon d' d (θ, σ) = turnRibbon d d' (-θ, σ) := by
  refine ext3 ?_ ?_ rfl
  · rw [turnRibbon_apply_zero, turnRibbon_apply_zero]
    simp only [smoothAbs_neg]
    ring
  · rw [turnRibbon_apply_one, turnRibbon_apply_one]
    simp only [smoothAbs_neg]
    ring

/-! ### Injectivity -/

/-- The turning ribbon between two neighbouring directions is injective. -/
theorem turnRibbon_injective {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    Injective (turnRibbon d d') := by
  rintro ⟨θ, σ⟩ ⟨θ', σ'⟩ heq
  have hl := turnRibbon_dot_left h (θ, σ)
  have hr := turnRibbon_dot_right h (θ, σ)
  rw [heq, turnRibbon_dot_left h] at hl
  rw [heq, turnRibbon_dot_right h] at hr
  have h2 : σ / 4 = σ' / 4 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) heq
  have hθ : θ = θ' := by
    simp only at hl hr
    linarith
  exact Prod.ext hθ (by simp only; linarith)

/-- The turning ribbon between two neighbouring directions is immersed. -/
theorem injective_fderiv_turnRibbon {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (turnRibbon d d') p) := by
  let G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun q =>
    (q 0 * ((axis d').1 - (axis d).1) + q 1 * ((axis d').2 - (axis d).2), 4 * q 2)
  have hx : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    contDiff_piLp_apply 2
  have hG : ContDiff ℝ ∞ G :=
    (((hx 0).mul contDiff_const).add ((hx 1).mul contDiff_const)).prodMk
      (contDiff_const.mul (hx 2))
  have hcomp : G ∘ turnRibbon d d' = id := by
    funext q
    refine Prod.ext ?_ ?_
    · have hl := turnRibbon_dot_left h q
      have hr := turnRibbon_dot_right h q
      show turnRibbon d d' q 0 * ((axis d').1 - (axis d).1) +
        turnRibbon d d' q 1 * ((axis d').2 - (axis d).2) = q.1
      linarith
    · show 4 * (q.2 / 4) = q.2
      ring
  have hS : DifferentiableAt ℝ (turnRibbon d d') p :=
    ((contDiff_turnRibbon d d').differentiable (by simp)).differentiableAt
  have hGd : DifferentiableAt ℝ G (turnRibbon d d' p) :=
    (hG.differentiable (by simp)).differentiableAt
  have hchain := fderiv_comp p hGd hS
  rw [hcomp, fderiv_id] at hchain
  intro z z' hz
  have h1 := congrArg (fderiv ℝ G (turnRibbon d d' p)) hz
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hchain] at h1
  exact h1

/-- The two turning ribbons of a smoothing are disjoint. -/
theorem turnRibbon_ne (d : Fin 4) (p q : ℝ × ℝ) :
    turnRibbon d (d + 3) p ≠ turnRibbon (d + 1) (d + 2) q := by
  intro heq
  have h0 : turnRibbon d (d + 3) p 0 = turnRibbon (d + 1) (d + 2) q 0 := by rw [heq]
  have h1 : turnRibbon d (d + 3) p 1 = turnRibbon (d + 1) (d + 2) q 1 := by rw [heq]
  rw [turnRibbon_apply_zero, turnRibbon_apply_zero] at h0
  rw [turnRibbon_apply_one, turnRibbon_apply_one] at h1
  have hp := smoothAbs_pos p.1
  have hq := smoothAbs_pos q.1
  fin_cases d <;> simp [axis] at h0 h1 <;> linarith

/-! ### The standard ball -/

/-- The absolute values of the two horizontal coordinates of a turning ribbon are its two
coefficients. -/
private theorem abs_turnRibbon {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (p : ℝ × ℝ) :
    (|turnRibbon d d' p 0| = (smoothAbs p.1 - p.1) / 2 ∧
        |turnRibbon d d' p 1| = (smoothAbs p.1 + p.1) / 2) ∨
      (|turnRibbon d d' p 0| = (smoothAbs p.1 + p.1) / 2 ∧
        |turnRibbon d d' p 1| = (smoothAbs p.1 - p.1) / 2) := by
  obtain ⟨hA, hB⟩ := coeff_nonneg p.1
  rw [turnRibbon_apply_zero, turnRibbon_apply_one]
  rcases h with rfl | rfl <;> fin_cases d <;>
    simp [axis, abs_of_nonneg hA, abs_of_nonneg hB]

/-- The part of a turning ribbon inside the standard ball. -/
theorem turnRibbon_mem_standardBall_iff {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {θ σ : ℝ}
    (hσ : σ ∈ Icc (-1 : ℝ) 1) : turnRibbon d d' (θ, σ) ∈ standardBall ↔ |θ| ≤ 3 := by
  obtain ⟨hA, hB⟩ := coeff_nonneg θ
  have h2 : |turnRibbon d d' (θ, σ) 2| ≤ 3 := by
    rw [turnRibbon_apply_two, abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have key : (|turnRibbon d d' (θ, σ) 0| ≤ 3 ∧ |turnRibbon d d' (θ, σ) 1| ≤ 3) ↔
      (smoothAbs θ - θ) / 2 ≤ 3 ∧ (smoothAbs θ + θ) / 2 ≤ 3 := by
    rcases abs_turnRibbon h (θ, σ) with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1]
    · rw [e0, e1, and_comm]
  rw [mem_standardBall_iff]
  constructor
  · rintro ⟨g0, g1, -⟩
    obtain ⟨k0, k1⟩ := key.1 ⟨g0, g1⟩
    rw [abs_le]
    constructor <;> linarith
  · intro hθ
    have hs := smoothAbs_le_three hθ
    have hθ' := abs_le.1 hθ
    obtain ⟨g0, g1⟩ := key.2 ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
    exact ⟨g0, g1, h2⟩

/-- The part of a port ribbon inside the standard ball. -/
theorem portRibbon_mem_standardBall_iff (d : Fin 4) {r σ : ℝ} (hr : 0 ≤ r)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) : portRibbon d (r, σ) ∈ standardBall ↔ r ≤ 3 := by
  have h2 : |portRibbon d (r, σ) 2| ≤ 3 := by
    rw [portRibbon_apply_two, abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have key : (|portRibbon d (r, σ) 0| ≤ 3 ∧ |portRibbon d (r, σ) 1| ≤ 3) ↔ r ≤ 3 := by
    rw [portRibbon_apply_zero, portRibbon_apply_one]
    fin_cases d <;> simp [axis, abs_of_nonneg hr]
  rw [mem_standardBall_iff, ← key]
  exact ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, h2⟩⟩

/-! ### Port ribbons -/

/-- A turning ribbon meets the port ribbons, away from the centre, only along its two ends. -/
theorem turnRibbon_eq_portRibbon {d d' d'' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3)
    {θ σ r σ' : ℝ} (hr : 3 / 2 ≤ r) (heq : turnRibbon d d' (θ, σ) = portRibbon d'' (r, σ')) :
    σ = σ' ∧ ((d'' = d ∧ θ = -r) ∨ (d'' = d' ∧ θ = r)) := by
  obtain ⟨hA, hB⟩ := coeff_nonneg θ
  have h0 : turnRibbon d d' (θ, σ) 0 = portRibbon d'' (r, σ') 0 := by rw [heq]
  have h1 : turnRibbon d d' (θ, σ) 1 = portRibbon d'' (r, σ') 1 := by rw [heq]
  have h2 : turnRibbon d d' (θ, σ) 2 = portRibbon d'' (r, σ') 2 := by rw [heq]
  rw [turnRibbon_apply_zero, portRibbon_apply_zero] at h0
  rw [turnRibbon_apply_one, portRibbon_apply_one] at h1
  rw [turnRibbon_apply_two, portRibbon_apply_two] at h2
  have hσ : σ = σ' := by simp only at h2; linarith
  refine ⟨hσ, ?_⟩
  rcases h with rfl | rfl <;> fin_cases d <;> fin_cases d'' <;>
    simp [axis] at h0 h1 ⊢ <;> linarith

/-! ### The standard crossing and its smoothings -/

/-- The upper ribbon of the standard crossing is, on the positive side, the port ribbon of the
direction `0`. -/
theorem overRibbon_of_one_le {x : ℝ} (hx : 1 ≤ x) (σ : ℝ) :
    overRibbon (x, σ) = portRibbon 0 (x, σ) := by
  have hh : hill x = 0 := hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; exact hx)
  refine ext3 ?_ ?_ ?_
  · rw [overRibbon_apply_zero, portRibbon_apply_zero]
    simp [axis]
  · rw [overRibbon_apply_one, portRibbon_apply_one]
    simp [axis]
  · rw [overRibbon_apply_two, portRibbon_apply_two]
    simp [hh]

/-- The upper ribbon of the standard crossing is, on the negative side, the port ribbon of the
direction `2`. -/
theorem overRibbon_of_le_neg_one {x : ℝ} (hx : x ≤ -1) (σ : ℝ) :
    overRibbon (x, σ) = portRibbon 2 (-x, σ) := by
  have hh : hill x = 0 := hill_of_one_le (by rw [abs_of_nonpos (by linarith)]; linarith)
  refine ext3 ?_ ?_ ?_
  · rw [overRibbon_apply_zero, portRibbon_apply_zero]
    simp [axis]
  · rw [overRibbon_apply_one, portRibbon_apply_one]
    simp [axis]
  · rw [overRibbon_apply_two, portRibbon_apply_two]
    simp [hh]

/-- The lower ribbon of the standard crossing is, on the positive side, the port ribbon of the
direction `1`. -/
theorem underRibbon_of_one_le {y : ℝ} (hy : 1 ≤ y) (σ : ℝ) :
    underRibbon (y, σ) = portRibbon 1 (y, σ) := by
  have hh : hill y = 0 := hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; exact hy)
  refine ext3 ?_ ?_ ?_
  · rw [underRibbon_apply_zero, portRibbon_apply_zero]
    simp [axis]
  · rw [underRibbon_apply_one, portRibbon_apply_one]
    simp [axis]
  · rw [underRibbon_apply_two, portRibbon_apply_two]
    simp [hh]

/-- The lower ribbon of the standard crossing is, on the negative side, the port ribbon of the
direction `3`. -/
theorem underRibbon_of_le_neg_one {y : ℝ} (hy : y ≤ -1) (σ : ℝ) :
    underRibbon (y, σ) = portRibbon 3 (-y, σ) := by
  have hh : hill y = 0 := hill_of_one_le (by rw [abs_of_nonpos (by linarith)]; linarith)
  refine ext3 ?_ ?_ ?_
  · rw [underRibbon_apply_zero, portRibbon_apply_zero]
    simp [axis]
  · rw [underRibbon_apply_one, portRibbon_apply_one]
    simp [axis]
  · rw [underRibbon_apply_two, portRibbon_apply_two]
    simp [hh]

/-- The coordinates of the four turning ribbons of the two smoothings. -/
private theorem turnRibbon_two_one (p : ℝ × ℝ) :
    turnRibbon 2 1 p 0 = -((smoothAbs p.1 - p.1) / 2) ∧
      turnRibbon 2 1 p 1 = (smoothAbs p.1 + p.1) / 2 := by
  rw [turnRibbon_apply_zero, turnRibbon_apply_one]
  simp [axis]

private theorem turnRibbon_three_zero (p : ℝ × ℝ) :
    turnRibbon 3 0 p 0 = (smoothAbs p.1 + p.1) / 2 ∧
      turnRibbon 3 0 p 1 = -((smoothAbs p.1 - p.1) / 2) := by
  rw [turnRibbon_apply_zero, turnRibbon_apply_one]
  simp [axis]

private theorem turnRibbon_three_two (p : ℝ × ℝ) :
    turnRibbon 3 2 p 0 = -((smoothAbs p.1 + p.1) / 2) ∧
      turnRibbon 3 2 p 1 = -((smoothAbs p.1 - p.1) / 2) := by
  rw [turnRibbon_apply_zero, turnRibbon_apply_one]
  simp [axis]

private theorem turnRibbon_zero_one (p : ℝ × ℝ) :
    turnRibbon 0 1 p 0 = (smoothAbs p.1 - p.1) / 2 ∧
      turnRibbon 0 1 p 1 = (smoothAbs p.1 + p.1) / 2 := by
  rw [turnRibbon_apply_zero, turnRibbon_apply_one]
  simp [axis]

/-- The standard `A`-smoothing inside the standard ball is swept out by two turning ribbons. -/
theorem ribbonASmoothing_inter_standardBall :
    ribbonASmoothing ∩ standardBall =
      turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨⟨hz, habs⟩, hball⟩
    have hσ : 4 * p 2 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hz
      constructor <;> linarith [hz.1, hz.2]
    rcases abs_cases (p 1 - p 0) with ⟨hc, -⟩ | ⟨hc, -⟩
    · left
      have hs : smoothAbs (p 0 + p 1) = p 1 - p 0 := by rw [← habs, hc]
      have hp : turnRibbon 2 1 (p 0 + p 1, 4 * p 2) = p := by
        refine ext3 ?_ ?_ ?_
        · rw [(turnRibbon_two_one _).1]
          simp only [hs]
          ring
        · rw [(turnRibbon_two_one _).2]
          simp only [hs]
          ring
        · rw [turnRibbon_apply_two]
          ring
      refine ⟨(p 0 + p 1, 4 * p 2), ⟨?_, hσ⟩, hp⟩
      rw [← hp] at hball
      exact abs_le.1 ((turnRibbon_mem_standardBall_iff (Or.inr (by decide)) hσ).1 hball)
    · right
      have hs : smoothAbs (p 0 + p 1) = -(p 1 - p 0) := by rw [← habs, hc]
      have hp : turnRibbon 3 0 (p 0 + p 1, 4 * p 2) = p := by
        refine ext3 ?_ ?_ ?_
        · rw [(turnRibbon_three_zero _).1]
          simp only [hs]
          ring
        · rw [(turnRibbon_three_zero _).2]
          simp only [hs]
          ring
        · rw [turnRibbon_apply_two]
          ring
      refine ⟨(p 0 + p 1, 4 * p 2), ⟨?_, hσ⟩, hp⟩
      rw [← hp] at hball
      exact abs_le.1 ((turnRibbon_mem_standardBall_iff (Or.inl (by decide)) hσ).1 hball)
  · rintro (⟨⟨θ, σ⟩, ⟨hθ, hσ⟩, rfl⟩ | ⟨⟨θ, σ⟩, ⟨hθ, hσ⟩, rfl⟩)
    · refine ⟨⟨?_, ?_⟩, (turnRibbon_mem_standardBall_iff (Or.inr (by decide)) hσ).2
        (abs_le.2 hθ)⟩
      · rw [turnRibbon_apply_two, abs_le]
        constructor <;> linarith [hσ.1, hσ.2]
      · rw [(turnRibbon_two_one _).1, (turnRibbon_two_one _).2,
          show (smoothAbs θ + θ) / 2 - -((smoothAbs θ - θ) / 2) = smoothAbs θ by ring,
          show -((smoothAbs θ - θ) / 2) + (smoothAbs θ + θ) / 2 = θ by ring,
          abs_of_pos (smoothAbs_pos θ)]
    · refine ⟨⟨?_, ?_⟩, (turnRibbon_mem_standardBall_iff (Or.inl (by decide)) hσ).2
        (abs_le.2 hθ)⟩
      · rw [turnRibbon_apply_two, abs_le]
        constructor <;> linarith [hσ.1, hσ.2]
      · rw [(turnRibbon_three_zero _).1, (turnRibbon_three_zero _).2,
          show -((smoothAbs θ - θ) / 2) - (smoothAbs θ + θ) / 2 = -smoothAbs θ by ring,
          show (smoothAbs θ + θ) / 2 + -((smoothAbs θ - θ) / 2) = θ by ring, abs_neg,
          abs_of_pos (smoothAbs_pos θ)]

/-- The standard `B`-smoothing inside the standard ball is swept out by two turning ribbons. -/
theorem ribbonBSmoothing_inter_standardBall :
    ribbonBSmoothing ∩ standardBall =
      turnRibbon 3 2 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon 0 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨⟨hz, habs⟩, hball⟩
    have hσ : 4 * p 2 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hz
      constructor <;> linarith [hz.1, hz.2]
    rcases abs_cases (p 0 + p 1) with ⟨hc, -⟩ | ⟨hc, -⟩
    · right
      have hs : smoothAbs (p 1 - p 0) = p 0 + p 1 := by rw [← habs, hc]
      have hp : turnRibbon 0 1 (p 1 - p 0, 4 * p 2) = p := by
        refine ext3 ?_ ?_ ?_
        · rw [(turnRibbon_zero_one _).1]
          simp only [hs]
          ring
        · rw [(turnRibbon_zero_one _).2]
          simp only [hs]
          ring
        · rw [turnRibbon_apply_two]
          ring
      refine ⟨(p 1 - p 0, 4 * p 2), ⟨?_, hσ⟩, hp⟩
      rw [← hp] at hball
      exact abs_le.1 ((turnRibbon_mem_standardBall_iff (Or.inl (by decide)) hσ).1 hball)
    · left
      have hs : smoothAbs (p 1 - p 0) = -(p 0 + p 1) := by rw [← habs, hc]
      have hp : turnRibbon 3 2 (p 1 - p 0, 4 * p 2) = p := by
        refine ext3 ?_ ?_ ?_
        · rw [(turnRibbon_three_two _).1]
          simp only [hs]
          ring
        · rw [(turnRibbon_three_two _).2]
          simp only [hs]
          ring
        · rw [turnRibbon_apply_two]
          ring
      refine ⟨(p 1 - p 0, 4 * p 2), ⟨?_, hσ⟩, hp⟩
      rw [← hp] at hball
      exact abs_le.1 ((turnRibbon_mem_standardBall_iff (Or.inr (by decide)) hσ).1 hball)
  · rintro (⟨⟨θ, σ⟩, ⟨hθ, hσ⟩, rfl⟩ | ⟨⟨θ, σ⟩, ⟨hθ, hσ⟩, rfl⟩)
    · refine ⟨⟨?_, ?_⟩, (turnRibbon_mem_standardBall_iff (Or.inr (by decide)) hσ).2
        (abs_le.2 hθ)⟩
      · rw [turnRibbon_apply_two, abs_le]
        constructor <;> linarith [hσ.1, hσ.2]
      · rw [(turnRibbon_three_two _).1, (turnRibbon_three_two _).2,
          show -((smoothAbs θ + θ) / 2) + -((smoothAbs θ - θ) / 2) = -smoothAbs θ by ring,
          show -((smoothAbs θ - θ) / 2) - -((smoothAbs θ + θ) / 2) = θ by ring, abs_neg,
          abs_of_pos (smoothAbs_pos θ)]
    · refine ⟨⟨?_, ?_⟩, (turnRibbon_mem_standardBall_iff (Or.inl (by decide)) hσ).2
        (abs_le.2 hθ)⟩
      · rw [turnRibbon_apply_two, abs_le]
        constructor <;> linarith [hσ.1, hσ.2]
      · rw [(turnRibbon_zero_one _).1, (turnRibbon_zero_one _).2,
          show (smoothAbs θ - θ) / 2 + (smoothAbs θ + θ) / 2 = smoothAbs θ by ring,
          show (smoothAbs θ + θ) / 2 - (smoothAbs θ - θ) / 2 = θ by ring,
          abs_of_pos (smoothAbs_pos θ)]

end RibbonSurgery

end Skein
