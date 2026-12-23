/-
The standard punctured bigon on the closed annulus: coordinates, the two arcs of a presenting
graph, their slides into the boundary and the retraction of the annulus onto them.
-/
import Canon.Lemmas.Skein.AnnulusArcComponents
import Mathlib.Topology.Homotopy.Basic

/-!
# A presenting graph in the closed annulus

The closed annulus `circle × [0, 1]` carries the boundary circle `circle × {0}`, whose point at
the angle `t` is `annulusPt t`.  This file draws in the annulus a closed curve that goes once
around it and touches the circle `circle × {0}` in exactly two points, those at the angles `1 / 2`
and `5 / 2`: the point of the curve at the angle `θ` has the height
`‖exp θ - exp (1 / 2)‖ ‖exp θ - exp (5 / 2)‖ / 8`.  The two points cut the curve into two arcs,
`alpha`, over the angles from `5 / 2` down to `1 / 2`, and `beta`, over the angles from `5 / 2`
up to `2 π + 1 / 2`.

## Main definitions

* `Skein.PuncturedBigonModel.graphPt`: the point of the curve at a given angle.
* `Skein.PuncturedBigonModel.arc`: the part of the curve between two angles, as a map from the
  unit interval.
* `Skein.PuncturedBigonModel.alpha`, `Skein.PuncturedBigonModel.beta`: the two arcs.
* `Skein.PuncturedBigonModel.graphRetraction`: the retraction of the annulus onto the curve
  along the segments `{z} × [0, 1]`.

## Main statements

* `Skein.PuncturedBigonModel.exists_slide`: an arc of the curve between two of its points on
  the boundary can be moved into the boundary circle, through injective maps with the same end
  points.
* `Skein.PuncturedBigonModel.homotopicRel_graphRetraction`: the retraction is homotopic to the
  identity by a homotopy that fixes the curve.
* `Skein.PuncturedBigonModel.alpha_eq_beta`: the two arcs meet only at their end points.
-/

open Set Real unitInterval Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace Skein.PuncturedBigonModel

/-! ### Coordinates on the annulus -/

/-- The point of the closed annulus `circle × [0, 1]` with the direction `z` and the
height `s`. -/
def annulusOf (z : Circle) (s : Icc (0 : ℝ) 1) : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ (z, s)

/-- The direction of a point of the closed annulus: its coordinate on the circle. -/
def annulusDir (p : Annulus) : Circle :=
  ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm p).1

/-- The height of a point of the closed annulus, as a point of the interval `[0, 1]`. -/
def annulusLevel (p : Annulus) : Icc (0 : ℝ) 1 :=
  ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm p).2

/-- A point of the annulus is given by its direction and its height. -/
theorem annulusOf_dir_level (p : Annulus) : annulusOf (annulusDir p) (annulusLevel p) = p :=
  (Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).apply_symm_apply p

/-- The direction of the point with the direction `z` and the height `s`. -/
theorem annulusDir_annulusOf (z : Circle) (s : Icc (0 : ℝ) 1) :
    annulusDir (annulusOf z s) = z := by
  unfold annulusDir annulusOf
  rw [Equiv.symm_apply_apply]

/-- The height of the point with the direction `z` and the height `s`. -/
theorem annulusLevel_annulusOf (z : Circle) (s : Icc (0 : ℝ) 1) :
    annulusLevel (annulusOf z s) = s := by
  unfold annulusLevel annulusOf
  rw [Equiv.symm_apply_apply]

/-- The point with given direction and height depends continuously on both. -/
theorem continuous_annulusOf :
    Continuous fun q : Circle × Icc (0 : ℝ) 1 => annulusOf q.1 q.2 :=
  (Manifold.ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).continuous

/-- The direction is a continuous function on the annulus. -/
theorem continuous_annulusDir : Continuous annulusDir :=
  continuous_fst.comp
    (Manifold.ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).symm.continuous

/-- The height is a continuous function from the annulus to the interval `[0, 1]`. -/
theorem continuous_annulusLevel : Continuous annulusLevel :=
  continuous_snd.comp
    (Manifold.ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).symm.continuous

/-- The point at the angle `t` of the circle `circle × {0}` has the direction `exp t` and the
height `0`. -/
theorem annulusPt_eq (t : ℝ) : annulusPt t = annulusOf (Circle.exp t) ⊥ :=
  rfl

/-- The direction of the point at the angle `t` of the circle `circle × {0}`. -/
theorem annulusDir_annulusPt (t : ℝ) : annulusDir (annulusPt t) = Circle.exp t :=
  annulusDir_annulusOf _ _

/-- The real height of the point with the direction `z` and the height `s`. -/
theorem annulusHeight_annulusOf (z : Circle) (s : Icc (0 : ℝ) 1) :
    annulusHeight (annulusOf z s) = s :=
  annulusHeight_equiv _

/-- A point of the annulus whose height is neither `0` nor `1` is not a boundary point. -/
theorem annulusOf_notMem_boundary {z : Circle} {s : Icc (0 : ℝ) 1} (h0 : s ≠ ⊥)
    (h1 : (s : ℝ) < 1) : annulusOf z s ∉ (𝓡∂ 2).boundary Annulus := by
  intro hb
  rcases annulusHeight_eq_of_mem_boundary hb with h | h
  · rw [annulusHeight_annulusOf] at h
    exact h0 (Subtype.ext h)
  · rw [annulusHeight_annulusOf] at h
    linarith

/-- Two angles that differ by less than `2 π` and have the same point of the circle are
equal. -/
theorem eq_of_exp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (hst : |s - t| < 2 * π) :
    s = t :=
  eq_of_annulusPt_eq (congrArg (fun z => annulusOf z ⊥) h) hst

/-! ### Convex combinations of heights -/

/-- The point that divides the segment from `s` to `s'` of the interval `[0, 1]` in the
ratio `u`. -/
def mix (u : I) (s s' : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 - u) * s + u * s',
    add_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) s.2.1) (mul_nonneg u.2.1 s'.2.1), by
    have h1 := mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 s.2.2)
    have h2 := mul_nonneg u.2.1 (sub_nonneg.2 s'.2.2)
    linarith⟩

/-- The division point for the ratio `0` is the first end point. -/
theorem mix_zero (s s' : Icc (0 : ℝ) 1) : mix 0 s s' = s :=
  Subtype.ext (by simp [mix])

/-- The division point for the ratio `1` is the second end point. -/
theorem mix_one (s s' : Icc (0 : ℝ) 1) : mix 1 s s' = s' :=
  Subtype.ext (by simp [mix])

/-- Every division point of a segment with equal end points is that point. -/
theorem mix_self (u : I) (s : Icc (0 : ℝ) 1) : mix u s s = s :=
  Subtype.ext (by simp only [mix]; ring)

/-- The division point depends continuously on the ratio and on the end points. -/
theorem continuous_mix :
    Continuous fun q : I × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => mix q.1 q.2.1 q.2.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-! ### The curve -/

/-- The height of the curve above the point `z` of the circle. -/
def graphLevel (z : Circle) : Icc (0 : ℝ) 1 :=
  ⟨‖(z : ℂ) - Circle.exp (1 / 2)‖ * ‖(z : ℂ) - Circle.exp (5 / 2)‖ / 8, by positivity, by
    have h1 : ‖(z : ℂ) - Circle.exp (1 / 2)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Circle.norm_coe, Circle.norm_coe]
      norm_num
    have h2 : ‖(z : ℂ) - Circle.exp (5 / 2)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Circle.norm_coe, Circle.norm_coe]
      norm_num
    nlinarith [norm_nonneg ((z : ℂ) - Circle.exp (1 / 2)),
      norm_nonneg ((z : ℂ) - Circle.exp (5 / 2))]⟩

/-- The curve stays below the height `1`: its height is at most `1 / 2`. -/
theorem graphLevel_le (z : Circle) : (graphLevel z : ℝ) ≤ 1 / 2 := by
  have h1 : ‖(z : ℂ) - Circle.exp (1 / 2)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, Circle.norm_coe]
    norm_num
  have h2 : ‖(z : ℂ) - Circle.exp (5 / 2)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, Circle.norm_coe]
    norm_num
  change ‖(z : ℂ) - Circle.exp (1 / 2)‖ * ‖(z : ℂ) - Circle.exp (5 / 2)‖ / 8 ≤ 1 / 2
  nlinarith [norm_nonneg ((z : ℂ) - Circle.exp (1 / 2)),
    norm_nonneg ((z : ℂ) - Circle.exp (5 / 2))]

/-- The curve has the height `0` exactly above the two points `exp (1 / 2)` and `exp (5 / 2)`
of the circle. -/
theorem graphLevel_eq_bot_iff (z : Circle) :
    graphLevel z = ⊥ ↔ z = Circle.exp (1 / 2) ∨ z = Circle.exp (5 / 2) := by
  have h : graphLevel z = ⊥ ↔
      ‖(z : ℂ) - Circle.exp (1 / 2)‖ * ‖(z : ℂ) - Circle.exp (5 / 2)‖ / 8 = 0 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [h, div_eq_zero_iff, mul_eq_zero, norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero,
    Circle.coe_inj, Circle.coe_inj]
  constructor
  · rintro (h | h)
    · exact h
    · norm_num at h
  · exact Or.inl

/-- The height of the curve is a continuous function on the circle. -/
theorem continuous_graphLevel : Continuous graphLevel := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  fun_prop

/-- The point of the curve at the angle `θ`. -/
def graphPt (θ : ℝ) : Annulus :=
  annulusOf (Circle.exp θ) (graphLevel (Circle.exp θ))

/-- The point of the curve depends continuously on the angle. -/
theorem continuous_graphPt : Continuous graphPt :=
  continuous_annulusOf.comp
    (Circle.exp.continuous.prodMk (continuous_graphLevel.comp Circle.exp.continuous))

/-- The point of the curve depends only on the angle modulo `2 π`. -/
theorem periodic_graphPt : Function.Periodic graphPt (2 * π) := fun θ => by
  unfold graphPt
  rw [Circle.exp_add_two_pi]

/-- The point of the curve at an angle above which the curve has the height `0` is the point of
the circle `circle × {0}` at this angle. -/
theorem graphPt_eq_annulusPt {θ : ℝ} (h : graphLevel (Circle.exp θ) = ⊥) :
    graphPt θ = annulusPt θ := by
  unfold graphPt
  rw [h]
  rfl

/-- The curve has the height `0` at the angle `1 / 2`. -/
theorem graphLevel_exp_half : graphLevel (Circle.exp (1 / 2)) = ⊥ :=
  (graphLevel_eq_bot_iff _).2 (Or.inl rfl)

/-- The curve has the height `0` at the angle `5 / 2`. -/
theorem graphLevel_exp_five_half : graphLevel (Circle.exp (5 / 2)) = ⊥ :=
  (graphLevel_eq_bot_iff _).2 (Or.inr rfl)

/-- The curve has the height `0` at the angle `2 π + 1 / 2`. -/
theorem graphLevel_exp_two_pi_add_half : graphLevel (Circle.exp (2 * π + 1 / 2)) = ⊥ := by
  rw [add_comm, Circle.exp_add_two_pi]
  exact graphLevel_exp_half

/-- The curve has the height `0` at the angle `θ` exactly when `θ` is `1 / 2` or `5 / 2` up to a
multiple of `2 π`. -/
theorem graphLevel_exp_eq_bot_iff (θ : ℝ) : graphLevel (Circle.exp θ) = ⊥ ↔
    ∃ m : ℤ, θ = 1 / 2 + m * (2 * π) ∨ θ = 5 / 2 + m * (2 * π) := by
  rw [graphLevel_eq_bot_iff, Circle.exp_eq_exp, Circle.exp_eq_exp]
  constructor
  · rintro (⟨m, h⟩ | ⟨m, h⟩)
    · exact ⟨m, Or.inl h⟩
    · exact ⟨m, Or.inr h⟩
  · rintro ⟨m, h | h⟩
    · exact Or.inl ⟨m, h⟩
    · exact Or.inr ⟨m, h⟩

/-- A point of the curve is a boundary point of the annulus only if the curve has the height
`0` there. -/
theorem graphLevel_eq_bot_of_mem_boundary {θ : ℝ}
    (h : graphPt θ ∈ (𝓡∂ 2).boundary Annulus) : graphLevel (Circle.exp θ) = ⊥ := by
  by_contra h0
  exact annulusOf_notMem_boundary h0 (by linarith [graphLevel_le (Circle.exp θ)]) h

/-! ### Arcs of the curve -/

/-- The part of the curve from the angle `θ₀` to the angle `θ₁`, as a map from the unit
interval: the point at the time `t` has the angle `θ₀ + t (θ₁ - θ₀)`. -/
def arc (θ₀ θ₁ : ℝ) (t : I) : Annulus :=
  graphPt (θ₀ + t * (θ₁ - θ₀))

/-- An arc of the curve is a continuous map. -/
theorem continuous_arc (θ₀ θ₁ : ℝ) : Continuous (arc θ₀ θ₁) :=
  continuous_graphPt.comp (by fun_prop)

/-- An arc of the curve starts at the point of its first angle. -/
theorem arc_zero (θ₀ θ₁ : ℝ) : arc θ₀ θ₁ 0 = graphPt θ₀ := by
  simp [arc]

/-- An arc of the curve ends at the point of its second angle. -/
theorem arc_one (θ₀ θ₁ : ℝ) : arc θ₀ θ₁ 1 = graphPt θ₁ := by
  simp [arc]

/-- The reverse of the arc from `θ₀` to `θ₁` is the arc from `θ₁` to `θ₀`. -/
theorem arc_symm (θ₀ θ₁ : ℝ) (t : I) : arc θ₀ θ₁ (σ t) = arc θ₁ θ₀ t := by
  unfold arc
  rw [unitInterval.coe_symm_eq]
  congr 1
  ring

/-- Along an arc shorter than `2 π`, different times have different directions. -/
theorem eq_of_exp_affine_eq {θ₀ θ₁ : ℝ} (hne : θ₀ ≠ θ₁) (h : |θ₁ - θ₀| < 2 * π) {s t : I}
    (hst : Circle.exp (θ₀ + s * (θ₁ - θ₀)) = Circle.exp (θ₀ + t * (θ₁ - θ₀))) : s = t := by
  have h1 : |(θ₀ + s * (θ₁ - θ₀)) - (θ₀ + t * (θ₁ - θ₀))| < 2 * π := by
    have e : (θ₀ + s * (θ₁ - θ₀)) - (θ₀ + t * (θ₁ - θ₀)) = ((s : ℝ) - t) * (θ₁ - θ₀) := by ring
    rw [e, abs_mul]
    have h2 : |(s : ℝ) - t| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
    calc |(s : ℝ) - t| * |θ₁ - θ₀| ≤ 1 * |θ₁ - θ₀| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ < 2 * π := by rwa [one_mul]
  have h3 := eq_of_exp_eq hst h1
  have h4 : ((s : ℝ) - t) * (θ₁ - θ₀) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact Subtype.ext (by linarith)
  · exact absurd (by linarith) hne

/-- An arc of the curve shorter than `2 π` between different angles is injective. -/
theorem arc_injective {θ₀ θ₁ : ℝ} (hne : θ₀ ≠ θ₁) (h : |θ₁ - θ₀| < 2 * π) :
    Function.Injective (arc θ₀ θ₁) := fun s t hst => by
  have h1 := congrArg annulusDir hst
  unfold arc graphPt at h1
  rw [annulusDir_annulusOf, annulusDir_annulusOf] at h1
  exact eq_of_exp_affine_eq hne h h1

/-- An arc of the curve between two of its points of height `0` can be moved into the circle
`circle × {0}`: there is a continuous family of injective maps with the end points of the arc
that starts with the arc and ends with the arc of the circle over the same angles. -/
theorem exists_slide {θ₀ θ₁ : ℝ} (h₀ : graphLevel (Circle.exp θ₀) = ⊥)
    (h₁ : graphLevel (Circle.exp θ₁) = ⊥) (hne : θ₀ ≠ θ₁) (h : |θ₁ - θ₀| < 2 * π) :
    ∃ K : I × I → Annulus, Continuous K ∧ (∀ t, K (0, t) = arc θ₀ θ₁ t) ∧
      (∀ u, K (u, 0) = arc θ₀ θ₁ 0 ∧ K (u, 1) = arc θ₀ θ₁ 1) ∧
      (∀ u, Function.Injective fun t => K (u, t)) ∧
      ∀ t : I, K (1, t) = annulusPt (θ₀ + t * (θ₁ - θ₀)) := by
  refine ⟨fun q => annulusOf (Circle.exp (θ₀ + q.2 * (θ₁ - θ₀)))
    (mix q.1 (graphLevel (Circle.exp (θ₀ + q.2 * (θ₁ - θ₀)))) ⊥), ?_, ?_, ?_, ?_, ?_⟩
  · have hθ : Continuous fun q : I × I => Circle.exp (θ₀ + q.2 * (θ₁ - θ₀)) :=
      Circle.exp.continuous.comp (by fun_prop)
    exact continuous_annulusOf.comp (hθ.prodMk (continuous_mix.comp
      (continuous_fst.prodMk ((continuous_graphLevel.comp hθ).prodMk continuous_const))))
  · intro t
    simp only [mix_zero]
    rfl
  · intro u
    simp only [arc, graphPt, Icc.coe_zero, zero_mul, add_zero, Icc.coe_one, one_mul,
      add_sub_cancel, h₀, h₁, mix_self]
    exact ⟨trivial, trivial⟩
  · intro u s t hst
    have h1 := congrArg annulusDir hst
    simp only [annulusDir_annulusOf] at h1
    exact eq_of_exp_affine_eq hne h h1
  · intro t
    simp only [mix_one]
    rfl

/-- An arc of the curve between two of its points of height `0`, with both angles in
`[lo, hi]`, can be moved into the arc of the circle `circle × {0}` with the angles in
`[lo, hi]`, through injective maps with the end points of the arc. -/
theorem exists_slide_Icc {θ₀ θ₁ lo hi : ℝ} (h₀ : graphLevel (Circle.exp θ₀) = ⊥)
    (h₁ : graphLevel (Circle.exp θ₁) = ⊥) (hne : θ₀ ≠ θ₁) (h : |θ₁ - θ₀| < 2 * π)
    (hθ₀ : θ₀ ∈ Icc lo hi) (hθ₁ : θ₁ ∈ Icc lo hi) :
    ∃ K : I × I → Annulus, Continuous K ∧ (∀ t, K (0, t) = arc θ₀ θ₁ t) ∧
      (∀ u, K (u, 0) = arc θ₀ θ₁ 0 ∧ K (u, 1) = arc θ₀ θ₁ 1) ∧
      (∀ u, Function.Injective fun t => K (u, t)) ∧
      ∀ t : I, K (1, t) ∈ annulusPt '' Icc lo hi := by
  obtain ⟨K, hK, hK0, hKe, hKi, hK1⟩ := exists_slide h₀ h₁ hne h
  refine ⟨K, hK, hK0, hKe, hKi, fun t => ⟨θ₀ + t * (θ₁ - θ₀), ⟨?_, ?_⟩, (hK1 t).symm⟩⟩
  · have h2 := mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hθ₀.1)
    have h3 := mul_nonneg t.2.1 (sub_nonneg.2 hθ₁.1)
    linarith
  · have h2 := mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hθ₀.2)
    have h3 := mul_nonneg t.2.1 (sub_nonneg.2 hθ₁.2)
    linarith

/-! ### The two arcs -/

/-- The arc `alpha` of the curve, over the angles from `5 / 2` down to `1 / 2`. -/
def alpha : I → Annulus :=
  arc (5 / 2) (1 / 2)

/-- The arc `beta` of the curve, over the angles from `5 / 2` up to `2 π + 1 / 2`. -/
def beta : I → Annulus :=
  arc (5 / 2) (2 * π + 1 / 2)

/-- The arc `alpha` starts at the point at the angle `5 / 2` of the circle `circle × {0}`. -/
theorem alpha_zero : alpha 0 = annulusPt (5 / 2) :=
  (arc_zero _ _).trans (graphPt_eq_annulusPt graphLevel_exp_five_half)

/-- The arc `alpha` ends at the point at the angle `1 / 2` of the circle `circle × {0}`. -/
theorem alpha_one : alpha 1 = annulusPt (1 / 2) :=
  (arc_one _ _).trans (graphPt_eq_annulusPt graphLevel_exp_half)

/-- The arc `beta` starts at the point at the angle `5 / 2` of the circle `circle × {0}`. -/
theorem beta_zero : beta 0 = annulusPt (5 / 2) :=
  (arc_zero _ _).trans (graphPt_eq_annulusPt graphLevel_exp_five_half)

/-- The arc `beta` ends at the point at the angle `1 / 2` of the circle `circle × {0}`. -/
theorem beta_one : beta 1 = annulusPt (1 / 2) := by
  refine (arc_one _ _).trans ((graphPt_eq_annulusPt graphLevel_exp_two_pi_add_half).trans ?_)
  rw [add_comm]
  exact periodic_annulusPt _

/-- The arcs `alpha` and `beta` meet only at their common first point and at their common last
point. -/
theorem alpha_eq_beta {s t : I} (h : alpha s = beta t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  have hpi := Real.pi_gt_three
  have h1 := congrArg annulusDir h
  unfold alpha beta arc graphPt at h1
  rw [annulusDir_annulusOf, annulusDir_annulusOf, Circle.exp_eq_exp] at h1
  obtain ⟨m, hm⟩ := h1
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have e : -(2 * (s : ℝ)) - t * (2 * π - 2) = m * (2 * π) := by linarith
  have ht2 : 0 ≤ (t : ℝ) * (2 * π - 2) := mul_nonneg ht0 (by linarith)
  have ht3 : (t : ℝ) * (2 * π - 2) ≤ 2 * π - 2 := by nlinarith
  have hm1 : (-2 : ℝ) < m := by
    by_contra hc
    have : (m : ℝ) ≤ -2 := not_lt.1 hc
    nlinarith
  have hm2 : (m : ℝ) < 1 := by
    by_contra hc
    have : (1 : ℝ) ≤ m := not_lt.1 hc
    nlinarith
  have hm3 : -2 < m := by exact_mod_cast hm1
  have hm4 : m < 1 := by exact_mod_cast hm2
  have hm5 : m = -1 ∨ m = 0 := by omega
  rcases hm5 with rfl | rfl
  · right
    have e1 : 2 * (s : ℝ) + t * (2 * π - 2) = 2 * π := by
      push_cast at e
      linarith
    have hs : (s : ℝ) = 1 := by linarith
    have ht : (t : ℝ) * (2 * π - 2) = 2 * π - 2 := by linarith
    have ht' : (t : ℝ) = 1 := by
      have h0 : ((t : ℝ) - 1) * (2 * π - 2) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h2 | h2
      · linarith
      · linarith
    exact ⟨Subtype.ext hs, Subtype.ext ht'⟩
  · left
    have e1 : 2 * (s : ℝ) + t * (2 * π - 2) = 0 := by
      push_cast at e
      linarith
    have hs : (s : ℝ) = 0 := by linarith
    have ht : (t : ℝ) * (2 * π - 2) = 0 := by linarith
    have ht' : (t : ℝ) = 0 := by
      rcases mul_eq_zero.1 ht with h0 | h0
      · exact h0
      · linarith
    exact ⟨Subtype.ext hs, Subtype.ext ht'⟩

/-- The arc `alpha` meets the boundary of the annulus only at its end points. -/
theorem alpha_mem_boundary {t : I} (h : alpha t ∈ (𝓡∂ 2).boundary Annulus) : t = 0 ∨ t = 1 := by
  have hpi := Real.pi_gt_three
  have ht0 := t.2.1
  have ht1 := t.2.2
  obtain ⟨m, hm⟩ := (graphLevel_exp_eq_bot_iff _).1 (graphLevel_eq_bot_of_mem_boundary h)
  rcases hm with hm | hm
  · have hm1 : (-1 : ℝ) < m := by
      by_contra hc
      have : (m : ℝ) ≤ -1 := not_lt.1 hc
      nlinarith
    have hm2 : (m : ℝ) < 1 := by
      by_contra hc
      have : (1 : ℝ) ≤ m := not_lt.1 hc
      nlinarith
    have hm3 : -1 < m := by exact_mod_cast hm1
    have hm4 : m < 1 := by exact_mod_cast hm2
    have hm5 : m = 0 := by omega
    subst hm5
    right
    exact Subtype.ext (by push_cast at hm; change (t : ℝ) = 1; linarith)
  · have hm1 : (-1 : ℝ) < m := by
      by_contra hc
      have : (m : ℝ) ≤ -1 := not_lt.1 hc
      nlinarith
    have hm2 : (m : ℝ) < 1 := by
      by_contra hc
      have : (1 : ℝ) ≤ m := not_lt.1 hc
      nlinarith
    have hm3 : -1 < m := by exact_mod_cast hm1
    have hm4 : m < 1 := by exact_mod_cast hm2
    have hm5 : m = 0 := by omega
    subst hm5
    left
    exact Subtype.ext (by push_cast at hm; change (t : ℝ) = 0; linarith)

/-- The arc `beta` meets the boundary of the annulus only at its end points. -/
theorem beta_mem_boundary {t : I} (h : beta t ∈ (𝓡∂ 2).boundary Annulus) : t = 0 ∨ t = 1 := by
  have hpi := Real.pi_gt_three
  have ht0 := t.2.1
  have ht1 := t.2.2
  have ht2 : 0 ≤ (t : ℝ) * (2 * π - 2) := mul_nonneg ht0 (by linarith)
  have ht3 : (t : ℝ) * (2 * π - 2) ≤ 2 * π - 2 := by nlinarith
  obtain ⟨m, hm⟩ := (graphLevel_exp_eq_bot_iff _).1 (graphLevel_eq_bot_of_mem_boundary h)
  rcases hm with hm | hm
  · have hm1 : (0 : ℝ) < m := by
      by_contra hc
      have : (m : ℝ) ≤ 0 := not_lt.1 hc
      nlinarith
    have hm2 : (m : ℝ) < 2 := by
      by_contra hc
      have : (2 : ℝ) ≤ m := not_lt.1 hc
      nlinarith
    have hm3 : 0 < m := by exact_mod_cast hm1
    have hm4 : m < 2 := by exact_mod_cast hm2
    have hm5 : m = 1 := by omega
    subst hm5
    right
    have h0 : ((t : ℝ) - 1) * (2 * π - 2) = 0 := by
      push_cast at hm
      linarith
    rcases mul_eq_zero.1 h0 with h2 | h2
    · exact Subtype.ext (by change (t : ℝ) = 1; linarith)
    · linarith
  · have hm1 : (-1 : ℝ) < m := by
      by_contra hc
      have : (m : ℝ) ≤ -1 := not_lt.1 hc
      nlinarith
    have hm2 : (m : ℝ) < 1 := by
      by_contra hc
      have : (1 : ℝ) ≤ m := not_lt.1 hc
      nlinarith
    have hm3 : -1 < m := by exact_mod_cast hm1
    have hm4 : m < 1 := by exact_mod_cast hm2
    have hm5 : m = 0 := by omega
    subst hm5
    left
    have h0 : (t : ℝ) * (2 * π - 2) = 0 := by
      push_cast at hm
      linarith
    rcases mul_eq_zero.1 h0 with h2 | h2
    · exact Subtype.ext h2
    · linarith

/-- The arc `alpha` is injective. -/
theorem injective_alpha : Function.Injective alpha :=
  arc_injective (by norm_num) (by
    have hpi := Real.pi_gt_three
    rw [abs_lt]
    constructor <;> linarith)

/-- The arc `beta` is injective. -/
theorem injective_beta : Function.Injective beta :=
  arc_injective (by
    have hpi := Real.pi_gt_three
    intro h
    linarith) (by
    have hpi := Real.pi_gt_three
    rw [abs_lt]
    constructor <;> linarith)

/-! ### The retraction onto the curve -/

/-- Every point of the circle has an angle between `1 / 2` and `2 π + 1 / 2`. -/
theorem exists_exp_eq (z : Circle) :
    ∃ θ ∈ Icc (1 / 2 : ℝ) (2 * π + 1 / 2), Circle.exp θ = z := by
  have hpi := Real.pi_gt_three
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := Complex.arg_le_pi (z : ℂ)
  by_cases h : 1 / 2 ≤ Complex.arg (z : ℂ)
  · exact ⟨Complex.arg (z : ℂ), ⟨h, by linarith⟩, Circle.exp_arg z⟩
  · exact ⟨Complex.arg (z : ℂ) + 2 * π, ⟨by linarith, by linarith [not_le.1 h]⟩, by
      rw [Circle.exp_add_two_pi]
      exact Circle.exp_arg z⟩

/-- The curve is the union of the arcs `alpha` and `beta`. -/
theorem range_alpha_union_range_beta : range alpha ∪ range beta = range graphPt := by
  have hpi := Real.pi_gt_three
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact mem_range_self _
    · exact mem_range_self _
  · rintro _ ⟨θ', rfl⟩
    obtain ⟨θ, hθ, he⟩ := exists_exp_eq (Circle.exp θ')
    have hg : graphPt θ' = graphPt θ := by
      unfold graphPt
      rw [he]
    rw [hg]
    by_cases h : θ ≤ 5 / 2
    · refine Or.inl ⟨⟨(5 / 2 - θ) / 2, by linarith [hθ.1], by linarith [hθ.1]⟩, ?_⟩
      change graphPt _ = graphPt θ
      congr 1
      ring
    · have h0 : (2 * π - 2) ≠ 0 := by linarith
      refine Or.inr ⟨⟨(θ - 5 / 2) / (2 * π - 2), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hθ.2])⟩, ?_⟩
      change graphPt (5 / 2 + (θ - 5 / 2) / (2 * π - 2) * (2 * π + 1 / 2 - 5 / 2)) = graphPt θ
      have e : (2 * π + 1 / 2 - 5 / 2 : ℝ) = 2 * π - 2 := by ring
      rw [e, div_mul_cancel₀ _ h0]
      congr 1
      ring

/-- The retraction of the annulus onto the curve: a point goes to the point of the curve in the
same direction. -/
def graphRetraction : C(Annulus, Annulus) :=
  ⟨fun p => annulusOf (annulusDir p) (graphLevel (annulusDir p)),
    continuous_annulusOf.comp
      (continuous_annulusDir.prodMk (continuous_graphLevel.comp continuous_annulusDir))⟩

/-- The retraction takes its values in the curve. -/
theorem graphRetraction_mem (p : Annulus) : graphRetraction p ∈ range graphPt := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (annulusDir p)
  refine ⟨θ, ?_⟩
  change annulusOf (Circle.exp θ) (graphLevel (Circle.exp θ)) =
    annulusOf (annulusDir p) (graphLevel (annulusDir p))
  rw [hθ]

/-- The retraction of the annulus onto the curve is homotopic to the identity of the annulus by
a homotopy that fixes every point of the curve: the annulus retracts by deformation onto the
curve. -/
theorem homotopicRel_graphRetraction :
    (ContinuousMap.id Annulus).HomotopicRel graphRetraction (range graphPt) :=
  ⟨{ toFun := fun q => annulusOf (annulusDir q.2)
        (mix q.1 (annulusLevel q.2) (graphLevel (annulusDir q.2)))
     continuous_toFun := continuous_annulusOf.comp ((continuous_annulusDir.comp
        continuous_snd).prodMk (continuous_mix.comp (continuous_fst.prodMk
          ((continuous_annulusLevel.comp continuous_snd).prodMk
            (continuous_graphLevel.comp (continuous_annulusDir.comp continuous_snd))))))
     map_zero_left := fun p => by
        simp only [mix_zero]
        exact annulusOf_dir_level p
     map_one_left := fun p => by
        simp only [mix_one]
        rfl
     prop' := by
        rintro u _ ⟨θ, rfl⟩
        change annulusOf (annulusDir (graphPt θ))
          (mix u (annulusLevel (graphPt θ)) (graphLevel (annulusDir (graphPt θ)))) = graphPt θ
        unfold graphPt
        rw [annulusDir_annulusOf, annulusLevel_annulusOf, mix_self] }⟩

end Skein.PuncturedBigonModel
