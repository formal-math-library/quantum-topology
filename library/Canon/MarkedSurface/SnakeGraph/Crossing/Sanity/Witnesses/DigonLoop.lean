import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.MarkedSurface.TaggedArc.Witnesses.Digon

/-!
# A further loop of the punctured digon

The half turn of the hyperbolic plane about the puncture exchanges the two marked points on the
boundary of the punctured digon. It carries the loop of the triangulation, which encloses the
puncture, to a loop at the other marked point. This loop is no arc of the triangulation.

## Main definition

* `MarkedSurface.DigonModel.eastLoop`: the loop at the other marked point.

## Main results

* `MarkedSurface.DigonModel.ends_eastLoop`: its end.
* `MarkedSurface.DigonModel.eastLoop_notMem`: it is no arc of the triangulation.
-/

open Set Manifold
open scoped Manifold

noncomputable section

namespace MarkedSurface.DigonModel

open SquareModel

/-- The denominator of the half turn. -/
def denominator (y : Disc) : ℝ :=
  (17 + 8 * y.val 0) ^ 2 + (8 * y.val 1) ^ 2

theorem denominator_pos (y : Disc) : 0 < denominator y := by
  have h := sq_add_sq_le y
  have : -1 ≤ y.val 0 := by nlinarith [sq_nonneg (y.val 1)]
  unfold denominator
  nlinarith [sq_nonneg (y.val 1)]

/-- The half turn of the hyperbolic plane about the puncture. -/
def halfTurn (y : Disc) : Disc :=
  point (-(136 * (1 + y.val 0 ^ 2 + y.val 1 ^ 2) + 353 * y.val 0) / denominator y)
    (-(225 * y.val 1) / denominator y) (by
      have h := denominator_pos y
      have h1 := mul_nonneg h.le (sub_nonneg.2 (sq_add_sq_le y))
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      unfold denominator at h1 ⊢
      nlinarith)

theorem halfTurn_halfTurn (y : Disc) : halfTurn (halfTurn y) = y := by
  have hD := (denominator_pos y).ne'
  have h' := (denominator_pos (halfTurn y)).ne'
  set a := (halfTurn y).val 0 with ha
  set b := (halfTurn y).val 1 with hb
  have h₁ : a * denominator y = -(136 * (1 + y.val 0 ^ 2 + y.val 1 ^ 2) + 353 * y.val 0) :=
    div_mul_cancel₀ _ hD
  have h₂ : b * denominator y = -(225 * y.val 1) := div_mul_cancel₀ _ hD
  have h₃ : (a ^ 2 + b ^ 2) * denominator y = (8 + 17 * y.val 0) ^ 2 + (17 * y.val 1) ^ 2 := by
    refine mul_right_cancel₀ hD ?_
    have : (a * denominator y) ^ 2 + (b * denominator y) ^ 2 =
        ((8 + 17 * y.val 0) ^ 2 + (17 * y.val 1) ^ 2) * denominator y := by
      rw [h₁, h₂, denominator]
      ring
    linear_combination this
  have h₄ : denominator (halfTurn y) * denominator y = 50625 := by
    have : denominator (halfTurn y) * denominator y =
        289 * denominator y + 272 * (a * denominator y) +
          64 * ((a ^ 2 + b ^ 2) * denominator y) := by
      rw [denominator, ← ha, ← hb]
      ring
    rw [this, h₁, h₃, denominator]
    ring
  refine ext_coords ?_ ?_
  · change -(136 * (1 + a ^ 2 + b ^ 2) + 353 * a) / denominator (halfTurn y) = _
    rw [div_eq_iff h']
    refine mul_right_cancel₀ hD ?_
    have e : denominator y = (17 + 8 * y.val 0) ^ 2 + (8 * y.val 1) ^ 2 := rfl
    linear_combination -136 * h₃ - 353 * h₁ - y.val 0 * h₄ - 136 * e
  · change -(225 * b) / denominator (halfTurn y) = _
    rw [div_eq_iff h']
    refine mul_right_cancel₀ hD ?_
    linear_combination -225 * h₂ - y.val 1 * h₄

theorem continuous_halfTurn : Continuous halfTurn := by
  have hc (i : Fin 2) : Continuous fun y : Disc ↦ y.val i := by fun_prop
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · refine Continuous.div (by fun_prop) ?_ fun y ↦ (denominator_pos y).ne'
    unfold denominator
    fun_prop
  · refine Continuous.div (by fun_prop) ?_ fun y ↦ (denominator_pos y).ne'
    unfold denominator
    fun_prop

/-- The half turn as a homeomorphism of the disc. -/
def halfTurnHomeomorph : Disc ≃ₜ Disc where
  toFun := halfTurn
  invFun := halfTurn
  left_inv := halfTurn_halfTurn
  right_inv := halfTurn_halfTurn
  continuous_toFun := continuous_halfTurn
  continuous_invFun := continuous_halfTurn

theorem halfTurn_west : halfTurn west = east :=
  ext_coords (by norm_num [halfTurn, denominator, west, east])
    (by norm_num [halfTurn, denominator, west, east])

/-- The half turn exchanges the marked points of the boundary. -/
theorem image_halfTurn_marked : halfTurnHomeomorph '' (marked : Set Disc) = marked := by
  have hc : halfTurn centre = centre :=
    ext_coords (by norm_num [halfTurn, denominator, centre])
      (by norm_num [halfTurn, denominator, centre])
  have he : halfTurn east = west := halfTurn_west ▸ halfTurn_halfTurn west
  have h : (marked : Set Disc) = {centre, west, east} := by simp [marked]
  rw [h, image_insert_eq, image_pair]
  change {halfTurn centre, halfTurn west, halfTurn east} = _
  rw [hc, halfTurn_west, he, pair_comm]

/-- The loop around the puncture with the end `(1, 0)`. -/
def eastLoop : Arc (𝓡∂ 2) marked :=
  Arc.mk (halfTurnHomeomorph '' range loopPath)
    (IsSimpleArcCurve.image image_halfTurn_marked (isSimpleArcCurve_loop_iff.2 not_cutsOut_loop))

theorem ends_eastLoop : eastLoop.ends = {east} := by
  change halfTurnHomeomorph '' range loopPath ∩ ↑marked = _
  have h : range loopPath ∩ ↑marked = {west} := by
    ext y
    rw [mem_inter_iff, mem_range_loopPath, Finset.mem_coe, mem_marked_iff', mem_singleton_iff]
    constructor
    · rintro ⟨h, ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · norm_num [h0, h1] at h
      · exact ext_coords h0 h1
      · norm_num [h0, h1] at h
    · rintro rfl
      norm_num [west]
  conv_lhs => rw [← image_halfTurn_marked]
  rw [← image_inter halfTurnHomeomorph.injective, h, image_singleton]
  exact congrArg _ halfTurn_west

theorem eastLoop_notMem : eastLoop ∉ range arcs := by
  rintro ⟨i, h⟩
  have : east ∈ (arcs i).ends := by rw [h, ends_eastLoop]; rfl
  obtain ⟨h, -⟩ : east ∈ range (paths i) ∩ ↑marked := by
    fin_cases i
    · exact this
    · exact this
  fin_cases i
  · have h := (mem_range_spokePath east).1 h
    norm_num [east] at h
  · have h := (mem_range_loopPath east).1 h
    norm_num [east] at h

end MarkedSurface.DigonModel
