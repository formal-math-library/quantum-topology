/-
Link diagrams on a surface: the Kauffman relation at the crossing of two lines of a chart.
-/
import Canon.Lemmas.SurfaceDiagram.BigonCrossing

/-!
# The Kauffman relation at the crossing of two lines

In smooth plane coordinates `(u, v)` in which a link diagram is, near the origin, the union of
the two lines `v = u` and `v = -u`, the class of the diagram in `Skein.LoopSkein T R A B` is a
combination of the classes of the two diagrams in which the crossing is replaced, in a small
disc, by the two arcs `|u| = ρ v` and by the two arcs `|v| = ρ u`, where
`ρ t = roundedAbs (μ * t) / μ` is the rounded absolute value at the scale `1 / μ`:
`Skein.LoopSkein.exists_isSurgery_lines`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- The rounded absolute value at the scale `1 / μ`: a smooth function which is `|t|` for
`√2 ≤ μ |t|` and at least `1 / μ` everywhere. -/
def roundedAbsAt (μ t : ℝ) : ℝ :=
  roundedAbs (μ * t) / μ

theorem contDiff_roundedAbsAt (μ : ℝ) : ContDiff ℝ ∞ (roundedAbsAt μ) :=
  (contDiff_roundedAbs.comp (contDiff_const.mul contDiff_id)).div_const μ

theorem roundedAbsAt_neg (μ t : ℝ) : roundedAbsAt μ (-t) = roundedAbsAt μ t := by
  rw [roundedAbsAt, mul_neg, roundedAbs_neg, roundedAbsAt]

theorem abs_le_roundedAbsAt {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : |t| ≤ roundedAbsAt μ t := by
  rw [roundedAbsAt, le_div_iff₀ hμ]
  have h := abs_le_roundedAbs (μ * t)
  rwa [abs_mul, abs_of_pos hμ, mul_comm] at h

theorem roundedAbsAt_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : 0 < roundedAbsAt μ t :=
  div_pos (roundedAbs_pos _) hμ

/-- Away from the origin the rounded absolute value is the absolute value. -/
theorem roundedAbsAt_eq_abs {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (h : 2 ≤ (μ * t) * (μ * t)) :
    roundedAbsAt μ t = |t| := by
  rw [roundedAbsAt, roundedAbs_eq_abs h, abs_mul, abs_of_pos hμ, mul_div_cancel_left₀ _ hμ.ne']

theorem roundedAbsAt_sq_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    roundedAbsAt μ t ^ 2 ≤ t ^ 2 + 1 / μ ^ 2 := by
  have h := roundedAbs_sq_le (μ * t)
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [roundedAbsAt, div_pow, div_le_iff₀ hμ2]
  have e : (t ^ 2 + 1 / μ ^ 2) * μ ^ 2 = μ * t * (μ * t) + 1 := by
    field_simp
  rw [e]
  exact h

/-- The open disc about the origin of the plane, in coordinates. -/
theorem mem_ball_zero_plane_iff {z : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ↔ z 0 ^ 2 + z 1 ^ 2 < r ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  rw [h0, mem_ball_plane_iff hr, sub_zero]

/-- The closed disc about the origin of the plane, in coordinates. -/
theorem mem_closedBall_zero_plane_iff {z : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ↔ z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left hr]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- The affine map `(u, v) ↦ (μ u + 6, μ v)` of the plane, which carries the origin to the
crossing `(6, 0)` of the model. -/
def crossScale (μ : ℝ) (hμ : μ ≠ 0) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[μ * z 0 + 6, μ * z 1]
  invFun w := !₂[(w 0 - 6) / μ, w 1 / μ]
  left_inv z := by
    ext i
    fin_cases i <;> simp <;> field_simp
  right_inv w := by
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  continuous_toFun := by
    have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
        (!₂[μ * z 0 + 6, μ * z 1] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using (contDiff_const.mul (contDiff_plane_apply 0)).add contDiff_const
      · simpa using contDiff_const.mul (contDiff_plane_apply 1)
    exact h.continuous
  continuous_invFun := by
    have h : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
        (!₂[(w 0 - 6) / μ, w 1 / μ] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using ((contDiff_plane_apply 0).sub contDiff_const).div_const μ
      · simpa using (contDiff_plane_apply 1).div_const μ
    exact h.continuous

theorem crossScale_apply {μ : ℝ} (hμ : μ ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    crossScale μ hμ z = !₂[μ * z 0 + 6, μ * z 1] :=
  rfl

theorem crossScale_symm_apply {μ : ℝ} (hμ : μ ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    (crossScale μ hμ).symm w = !₂[(w 0 - 6) / μ, w 1 / μ] :=
  rfl

theorem contDiff_crossScale {μ : ℝ} (hμ : μ ≠ 0) : ContDiff ℝ ∞ (crossScale μ hμ) := by
  show ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
    (!₂[μ * z 0 + 6, μ * z 1] : EuclideanSpace ℝ (Fin 2))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using (contDiff_const.mul (contDiff_plane_apply 0)).add contDiff_const
  · simpa using contDiff_const.mul (contDiff_plane_apply 1)

theorem contDiff_crossScale_symm {μ : ℝ} (hμ : μ ≠ 0) :
    ContDiff ℝ ∞ (crossScale μ hμ).symm := by
  show ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
    (!₂[(w 0 - 6) / μ, w 1 / μ] : EuclideanSpace ℝ (Fin 2))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using ((contDiff_plane_apply 0).sub contDiff_const).div_const μ
  · simpa using (contDiff_plane_apply 1).div_const μ

/-- The scaled disc about the origin corresponds to the disc of radius `3` about the crossing
of the model. -/
theorem crossScale_mem_ball_iff {μ : ℝ} (hμ : 0 < μ) (z : EuclideanSpace ℝ (Fin 2)) :
    crossScale μ hμ.ne' z ∈ Metric.ball (!₂[6 * 1, 0] : EuclideanSpace ℝ (Fin 2)) 3 ↔
      z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) := by
  rw [mem_ball_plane_iff (by norm_num), mem_ball_zero_plane_iff (by positivity),
    crossScale_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [div_pow, lt_div_iff₀ hμ2]
  constructor <;> intro h <;> nlinarith

end SurfaceDiagram

open SurfaceDiagram in
/-- **The Kauffman relation at the crossing of two lines.**  Let a link diagram be, in smooth
plane coordinates `(u, v)` whose image contains the closed disc of radius `3 / μ` about the
origin, the union of the lines `v = u` and `v = -u` in the open disc, with the pair of corners
`κ (v² - u²) > 0` marked at the origin.  Then its class is a combination of the classes of the
diagrams with the two lines replaced in the open disc by the arcs `|u| = roundedAbsAt μ v` and
by the arcs `|v| = roundedAbsAt μ u`: the coefficient of the first is `A` and that of the second
`A⁻¹` if the marked corners are those that contain the `v`-axis (`κ = 1`), and the other way
round if they contain the `u`-axis (`κ = -1`). -/
theorem LoopSkein.exists_isSurgery_lines {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
        {B : Set F} [T2Space F] (T : Set F → Prop)
    (R : Type*) [CommRing R] (A : Rˣ) {X : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {μ κ : ℝ} (hμ : 0 < μ) (hκ : κ = 1 ∨ κ = -1)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) ⊆ e.target)
    (hX : ∀ q ∈ e.source, e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) →
      (q ∈ X.carrier ↔ |e q 1| = |e q 0|))
    (hm : X.mark (e.symm 0) =
      ((fun q => 0 < κ * (e q 1 ^ 2 - e q 0 ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm 0)) Prop)) :
    ∃ Xc Xp : SurfaceDiagram B,
      IsSurgery X Xc (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
        Metric.isOpen_ball) {z | |z 0| = roundedAbsAt μ (z 1)} ∧
      IsSurgery X Xp (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
        Metric.isOpen_ball) {z | |z 1| = roundedAbsAt μ (z 0)} ∧
      LoopSkein.mk T R A X =
        (if κ = 1 then (A : R) else ((A⁻¹ : Rˣ) : R)) • LoopSkein.mk T R A Xc +
          (if κ = 1 then ((A⁻¹ : Rˣ) : R) else (A : R)) • LoopSkein.mk T R A Xp := by
  set S := crossScale μ hμ.ne' with hS
  set e' := e.transHomeomorph S with he'
  have hs1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have he's : IsSmoothChart (𝓡 2) e' :=
    he.transHomeomorph S (contDiff_crossScale hμ.ne') (contDiff_crossScale_symm hμ.ne')
  have hSsymm : S.symm !₂[6 * 1, 0] = 0 := by
    rw [hS, crossScale_symm_apply]
    ext i
    fin_cases i <;> simp
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
    hball (Metric.mem_closedBall_self (by positivity))
  have h0b : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
      (3 / μ) := Metric.mem_ball_self (by positivity)
  -- near the origin the gap function of the model is `μ u`
  have hgap : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ),
      bigonGap (μ * z 0 + 6) = μ * z 0 := by
    intro z hz
    rw [mem_ball_zero_plane_iff (by positivity), div_pow, lt_div_iff₀ (by positivity)] at hz
    have h1 : |μ * z 0 + 6 - 6 * 1| < 4 := by
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (z 1), sq_nonneg (μ * z 0)]
    rw [bigonGap_of_abs_sub_lt hs1 h1]
    ring
  have hball' : Metric.closedBall (!₂[6 * 1, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e'.target := by
    intro w hw
    show S.symm w ∈ e.target
    refine hball ?_
    rw [mem_closedBall_zero_plane_iff (by positivity), hS, crossScale_symm_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num), dist_sq_plane] at hw
    rw [div_pow, div_pow, div_pow, ← add_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hX' : ∀ q ∈ e'.source, e' q ∈ Metric.ball (!₂[6 * 1, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      (q ∈ X.carrier ↔ e' q ∈ bigonCross) := by
    intro q hq hqb
    have hq' : e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) :=
      (crossScale_mem_ball_iff hμ (e q)).1 hqb
    rw [hX q hq hq']
    show _ ↔ |S (e q) 1| = |bigonGap (S (e q) 0)|
    rw [hS, crossScale_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hgap _ hq', abs_mul, abs_mul, abs_of_pos hμ]
    constructor
    · intro h
      rw [h]
    · intro h
      exact mul_left_cancel₀ hμ.ne' h
  have hpt : e'.symm !₂[6 * 1, 0] = e.symm 0 := by
    show e.symm (S.symm !₂[6 * 1, 0]) = e.symm 0
    rw [hSsymm]
  have hm' : X.mark (e'.symm !₂[6 * 1, 0]) =
      ((fun q => 0 < κ * (e' q 1 ^ 2 - bigonGap (e' q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e'.symm !₂[6 * 1, 0])) Prop) := by
    rw [mark_congr X hpt, hm, germ_eq_iff]
    have hp : e.symm 0 ∈ (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
        Metric.isOpen_ball).source :=
      (mem_restrPreimage_source e _).2 ⟨e.map_target h0t, by rwa [e.right_inv h0t]⟩
    filter_upwards [(restrPreimage e _ Metric.isOpen_ball).open_source.mem_nhds hp] with q hq
    have hq' := ((mem_restrPreimage_source e _).1 hq).2
    show _ ↔ 0 < κ * (S (e q) 1 ^ 2 - bigonGap (S (e q) 0) ^ 2)
    rw [hS, crossScale_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hgap _ hq']
    have e1 : κ * ((μ * e q 1) ^ 2 - (μ * e q 0) ^ 2) =
        μ ^ 2 * (κ * (e q 1 ^ 2 - e q 0 ^ 2)) := by ring
    rw [e1]
    exact (mul_pos_iff_of_pos_left (by positivity)).symm
  obtain ⟨Xc, Xp, hc, hp, hrel⟩ := LoopSkein.exists_isSurgery_bigon T R A he's hs1 hκ hball'
    hX' hm'
  have hsrc : (restrPreimage e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ))
      Metric.isOpen_ball).source = (restrPreimage e'
      (Metric.ball (!₂[6 * 1, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball).source := by
    ext q
    rw [mem_restrPreimage_source, mem_restrPreimage_source]
    exact and_congr_right fun _ => (crossScale_mem_ball_iff hμ (e q)).symm
  refine ⟨Xc, Xp, hc.congr hsrc fun q hq => ?_, hp.congr hsrc fun q hq => ?_, hrel⟩
  · have hq' : e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) :=
      (crossScale_mem_ball_iff hμ (e q)).1 ((mem_restrPreimage_source e' _).1 hq).2
    show |e q 0| = roundedAbsAt μ (e q 1) ↔
      |bigonGap (S (e q) 0)| = roundedAbs (S (e q) 1)
    rw [hS, crossScale_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hgap _ hq', abs_mul, abs_of_pos hμ, roundedAbsAt, eq_div_iff hμ.ne', mul_comm]
  · have hq' : e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / μ) :=
      (crossScale_mem_ball_iff hμ (e q)).1 ((mem_restrPreimage_source e' _).1 hq).2
    show |e q 1| = roundedAbsAt μ (e q 0) ↔
      |S (e q) 1| = roundedAbs (bigonGap (S (e q) 0))
    rw [hS, crossScale_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hgap _ hq', abs_mul, abs_of_pos hμ, roundedAbsAt, eq_div_iff hμ.ne', mul_comm]

end Skein
