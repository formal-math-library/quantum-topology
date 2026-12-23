/-
The standard chart of the cone on a regular tetrahedron.
-/
import Canon.Lemmas.StatementNotions.ConicalBifold.TetrahedralPoints
import Canon.Lemmas.WebFoams.Tetrahedral.ConeChart

/-!
# The chart of the cone on a regular tetrahedron

Space-time is the quotient of `ℝ⁴` by the even sign changes, with the cone on the edges of a regular
tetrahedron as the image of the points with a stabiliser.  The quotient map is a chart of this cone:
across the seams it is the corner map in linear coordinates.

## Main definitions

* `WebFoams.axisPoint`: coordinates of `ℝ⁴` across an axis.
* `WebFoams.acrossMap`: coordinates of space-time across the image of this axis.

## Main results

* `WebFoams.isConeChart_regular`: the quotient map is a chart of the cone.
-/

open Function Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis.TetrahedralCone GaugeAnalysis.WebAtlas StatementNotions.ConicalBifold
open FarTopology.Excision
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace WebFoams

/-- The coordinate along the axis, in terms of the square of the distance. -/
private def axisTime (s : ℝ) : ℝ := √(√(1 + s ^ 2) * (4 * √2 + 2 * s) / (4 * √2 + 11 * s))

/-- The scale of the coordinates across the axis. -/
private def axisScale (s : ℝ) : ℝ := 3 * √(√(1 + s ^ 2) / (4 * √2 + 11 * s))

/-- Coordinates of `ℝ⁴` across the first axis, in which the quotient map is a corner map. -/
def axisPoint (y : E3) : Coord 4 := joinTime (axisTime (‖y‖ ^ 2)) (axisScale (‖y‖ ^ 2) • y)

private theorem blend_eq {v : Coord 4} (hv : 0 < v 0) (h : 1260 * ‖spaceProj v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    ∃ c : ℝ, 0 < c ∧ blend v = c • unfoldSeam (joinTime (along v) (seamMap (spaceProj v))) := by
  by_cases h0 : spaceProj v = 0
  · exact blend_eq_on_axis h0
  · exact blend_eq_near_axis hv h0 h

private theorem joinTime_smul (r t : ℝ) (x : E3) : joinTime (r * t) (r • x) = r • joinTime t x :=
  timeEquiv.map_smul r (t, x)

private theorem norm_joinTime_sq (t : ℝ) (x : E3) : ‖joinTime t x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, joinTime, Fin.sum_univ_succ]

private theorem inner_joinTime (t : ℝ) (x y : E3) : ⟪joinTime 0 x, joinTime t y⟫ = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, joinTime]

/-- The isometry onto the vectors at right angles to the first vertex of the tetrahedron. -/
def acrossMap : E3 →ₗ[ℝ] Coord 4 :=
  (9 * (√216)⁻¹) • (unfoldSeam.toLinearMap ∘ₗ timeEquiv.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ E3)

theorem acrossMap_apply (x : E3) :
    acrossMap x = (9 * (√216)⁻¹) • unfoldSeam (joinTime 0 x) := rfl

theorem norm_acrossMap (x : E3) : ‖acrossMap x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [acrossMap_apply, norm_smul, mul_pow, norm_unfoldSeam_sq, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem inner_acrossMap (x : E3) :
    ⟪joinTime 0 (Tetrahedron.corner 0), acrossMap x⟫ = 0 := by
  rw [acrossMap_apply, real_inner_smul_right, unfoldSeam_joinTime]
  simp [PiLp.inner_apply, Fin.sum_univ_succ, joinTime, Tetrahedron.corner]
  ring

private theorem unfoldSeam_eq (x : E3) : unfoldSeam (joinTime (6 * √2) ((9 : ℝ) • x)) =
    √216 • (joinTime 0 (Tetrahedron.corner 0) + acrossMap x) := by
  have h3 : √216 = 6 * √2 * √3 := by
    rw [mul_assoc, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (show (0 : ℝ) ≤ 6 by norm_num),
      ← Real.sqrt_mul (by norm_num)]
    norm_num
  have h4 : joinTime 0 (Tetrahedron.corner 0) = PlaneModel.pt 0 (√3)⁻¹ (√3)⁻¹ (√3)⁻¹ :=
    coord_ext fun k => by fin_cases k; exacts [rfl, mul_one _, mul_one _, mul_one _]
  have h5 : √216 * (√3)⁻¹ = 6 * √2 := by
    rw [h3]
    field_simp
  rw [acrossMap_apply, smul_add, smul_smul, mul_left_comm, mul_inv_cancel₀ (by positivity), h4,
    unfoldSeam_joinTime, unfoldSeam_joinTime]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [h5] <;> ring

/-- **Across the first axis the quotient map is a corner map.** -/
theorem fold_axisPoint {y : E3} (hy : 3000 * ‖y‖ ^ 2 ≤ 1) : fold (axisPoint y) =
    joinTime 0 (Tetrahedron.corner 0) + acrossMap (seamMap y) := by
  set s := ‖y‖ ^ 2 with hs
  set N := √(1 + s ^ 2) with hN
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hs0 : 0 ≤ s := by positivity
  have hN0 : 0 < N := by positivity
  have hN2 : N ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  set D := 4 * √2 + 11 * s with hD
  have hD0 : 0 < D := by positivity
  have hT : axisTime s ^ 2 = N * (4 * √2 + 2 * s) / D := Real.sq_sqrt (by positivity)
  have hR : axisScale s ^ 2 = 9 * N / D := by
    rw [axisScale, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hT0 : 0 < axisTime s := Real.sqrt_pos.2 (by positivity)
  have hR0 : 0 ≤ axisScale s := by unfold axisScale; positivity
  have hv0 : axisPoint y 0 = axisTime s := rfl
  have hv1 : spaceProj (axisPoint y) = axisScale s • y := rfl
  have hw : ‖spaceProj (axisPoint y)‖ ^ 2 = 9 * N / D * s := by
    rw [hv1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hR]
  have hn : ‖axisPoint y‖ ^ 2 = N := by
    rw [axisPoint, norm_joinTime_sq, ← hv1, hw, hT]
    field_simp
    ring
  obtain ⟨c, hc, hb⟩ := blend_eq (v := axisPoint y) (hv0 ▸ hT0) (by
    rw [hw, hn, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hD0]
    have := mul_le_mul_of_nonneg_left (show 11340 * s ≤ D by linarith) hN0.le
    linarith)
  have ha : along (axisPoint y) = N / D * (6 * √2) := by
    rw [along, hw, hv0, hT]
    field_simp
    ring
  have hm : seamMap (spaceProj (axisPoint y)) = (N / D) • (9 : ℝ) • seamMap y := by
    rw [hv1, seamMap_smul hR0, hR, smul_smul]
    ring_nf
  set W := unfoldSeam (joinTime (6 * √2) ((9 : ℝ) • seamMap y)) with hW
  have hWn : ‖W‖ = √216 * N := by
    rw [← Real.sqrt_sq (norm_nonneg W), hN, ← Real.sqrt_mul (by norm_num), hW, norm_unfoldSeam_sq,
      norm_smul, norm_seamMap, Real.norm_of_nonneg (by norm_num)]
    congr 1
    linear_combination 108 * h2
  rw [ha, hm, joinTime_smul, map_smul, ← hW] at hb
  rw [fold, hn, hb, smul_smul, norm_smul, norm_smul, hWn, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (by positivity), smul_smul]
  rw [hW, unfoldSeam_eq, smul_smul]
  convert one_smul ℝ _ using 2
  field_simp

private theorem hasFDerivAt_sq {H : ℝ → ℝ} (hH : DifferentiableAt ℝ H 0) :
    HasFDerivAt (fun y : E3 => H (‖y‖ ^ 2)) (0 : E3 →L[ℝ] ℝ) 0 := by
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) (0 : E3 →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : E3)).hasFDerivAt
  have h2 : HasDerivAt H (deriv H 0) (‖(0 : E3)‖ ^ 2) := by simpa using hH.hasDerivAt
  exact (h2.comp_hasFDerivAt (0 : E3) h1).congr_fderiv (smul_zero _)

private theorem contDiffAt_axis {s : ℝ} (hs : 0 ≤ s) :
    ContDiffAt ℝ ∞ axisTime s ∧ ContDiffAt ℝ ∞ axisScale s := by
  have h1 : 0 < √(1 + s ^ 2) := by positivity
  have h2 : 0 < 4 * √2 + 11 * s := by positivity
  have h3 : ContDiffAt ℝ ∞ (fun s : ℝ => √(1 + s ^ 2)) s :=
    (contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt (by positivity)
  have h4 (a : ℝ) : ContDiffAt ℝ ∞ (fun s : ℝ => 4 * √2 + a * s) s :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  exact ⟨((h3.mul (h4 2)).div (h4 11) h2.ne').sqrt
    (div_pos (mul_pos h1 (by positivity : 0 < 4 * √2 + 2 * s)) h2).ne',
    contDiffAt_const.mul ((h3.div (h4 11) h2.ne').sqrt (div_pos h1 h2).ne')⟩

/-- The coordinates across the first axis, and a factor. -/
theorem isLocalDiffeomorphAt_axisPoint : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E3) 𝓘(ℝ, Coord 4) ∞
    (fun p : ℝ × E3 => p.1 • axisPoint p.2) (1, 0) := by
  have h1 (y : E3) := contDiffAt_axis (sq_nonneg ‖y‖)
  have hc : ContDiff ℝ ∞ axisPoint := contDiff_iff_contDiffAt.2 fun y =>
    timeEquiv.contDiff.contDiffAt.comp y
      (((h1 y).1.comp y (contDiff_norm_sq ℝ).contDiffAt).prodMk
        (((h1 y).2.comp y (contDiff_norm_sq ℝ).contDiffAt).smul contDiffAt_id))
  obtain ⟨h2, h3⟩ := contDiffAt_axis le_rfl
  have h4 := hasFDerivAt_sq (h2.differentiableAt (by simp))
  have h5 := hasFDerivAt_sq (h3.differentiableAt (by simp))
  have hs : HasFDerivAt (Prod.snd : ℝ × E3 → E3) (.snd ℝ ℝ E3) (1, 0) := hasFDerivAt_snd
  have hf : HasFDerivAt (Prod.fst : ℝ × E3 → ℝ) (.fst ℝ ℝ E3) (1, 0) := hasFDerivAt_fst
  have h6 := hf.mul (h4.comp (1, 0) hs)
  have h7 := (hf.mul (h5.comp (1, 0) hs)).smul hs
  have h8 := timeEquiv.hasFDerivAt.comp (1, 0) (h6.prodMk h7)
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun p => contDiffAt_fst.smul (hc.contDiffAt.comp p contDiffAt_snd))
    (h8.congr_of_eventuallyEq (.of_forall fun p => ?_)) ?_
  · change p.1 • joinTime _ _ = _
    rw [← joinTime_smul, smul_smul]
    rfl
  · have ha : axisTime (‖(0 : E3)‖ ^ 2) ≠ 0 := by simp [axisTime]
    have hb : axisScale (‖(0 : E3)‖ ^ 2) ≠ 0 := by simp [axisScale]
    convert timeEquiv.bijective.comp ((MulAction.bijective₀ ha).prodMap (MulAction.bijective₀ hb))
      using 1
    funext p
    simp
    rfl

/-- **The quotient map is a chart of the cone on a regular tetrahedron.** -/
theorem isConeChart_regular :
    IsConeChart Tetrahedron.corner Tetrahedron.middleArc (atlas.chart ()) where
  continuous := timeEquiv.symm.continuous.comp continuous_fold
  surjective := timeEquiv.symm.surjective.comp surjective_fold
  smul r hr x := (congrArg timeEquiv.symm (fold_smul hr x)).trans (map_smul _ _ _)
  eq_iff x y := atlas.chart_eq_iff () x (Set.mem_univ x) y (Set.mem_univ y)
  mem_iff x := by
    rw [tetrahedralModel_corner]
    exact mem_cone_iff x
  isLocalDiffeomorphAt x hx := (isLocalDiffeomorphAt_fold (isFree_iff.1 hx)).comp _ _
    (timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph _)
  isNormalAt x J hJ hc := by
    have hp : atlas.chart () x ∈ FoamBifolds.tetrahedralCone := (mem_cone_iff x).2 fun hf => by
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (hc ▸ one_lt_two : 1 < J.card)
      rw [hJ] at hi hj
      exact hij (isFree_iff.1 hf i j (by simpa using hi) (by simpa using hj))
    obtain ⟨⟨⟩, φ, ψ, q, -, hx, hφ, hψ, hq, hv⟩ := isConicalAt_atlas hp
    obtain ⟨s, hs, rfl⟩ :=
      (atlas.chart_eq_iff () _ (Set.mem_univ _) x (Set.mem_univ _)).1 hx
    have hJ' : J = ({k ∈ atlas.axes () | φ 0 k = 0} : Finset (Fin 4)) :=
      hJ.trans (by simp [GaugeAnalysis.TetrahedralCone.atlas])
    refine SameChart.isNormalAt ⟨signAct s,
      (move s (.refl _)).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _, rfl,
      .of_forall fun r => ?_⟩ ⟨φ, ψ, q, hφ, rfl, hψ, hJ' ▸ hq, hv⟩
    exact ((atlas.chart_eq_iff () r (Set.mem_univ _) _ (Set.mem_univ _)).2 ⟨s, hs, rfl⟩).symm
  seam i := by
    let P : Coord 4 ≃ₗᵢ[ℝ] Coord 4 := move 1 (Equiv.swap 0 i)
    let Q : Coord 4 ≃ₗᵢ[ℝ] Coord 4 := turn 1 (Equiv.swap 0 i)
    have hQ : Q (joinTime 0 (Tetrahedron.corner 0)) = joinTime 0 (Tetrahedron.corner i) := by
      have h (j : Fin 4) :
          joinTime 0 (Tetrahedron.corner j) = place 0 (Pi.single j (√3)⁻¹) := by
        simp [place, Pi.single_apply, ite_smul]
        rfl
      rw [h, h, turn_place]
      congr 1
      · simp
      · exact funext fun k => by simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
    have hP (v : Coord 4) : fold (P v) = Q (fold v) := (fold_move 1 _ v).trans (by simp [Q])
    have hA (y : E3) : timeEquiv (timeEquiv.symm (Q (acrossMap y))) = Q (acrossMap y) :=
      timeEquiv.apply_symm_apply _
    refine ⟨i, 1, fun y => P (axisPoint y),
      timeEquiv.symm.toLinearMap ∘ₗ Q.toLinearIsometry.toLinearMap ∘ₗ acrossMap, boost (1 / 2),
      coord_ext fun k => ?_, ?_, fun y => ⟨?_, ?_⟩, ⟨lorentz_boost (by norm_num), fun x hx =>
        (boost_future (by norm_num) x hx).1⟩, ?_⟩
    · have h (k : Fin 4) : axisPoint 0 k = if k = 0 then 1 else 0 := by
        cases k using Fin.cases <;> simp [axisPoint, joinTime, axisTime]
      simp [P, h, Equiv.swap_apply_eq_iff]
    · have h : (fun p : ℝ × E3 => p.1 • P (axisPoint p.2)) = P ∘ fun p => p.1 • axisPoint p.2 :=
        funext fun p => (map_smul P _ _).symm
      rw [h]
      exact isLocalDiffeomorphAt_axisPoint.comp _ _
        (P.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
    · have h := inner_acrossMap y
      rwa [← Q.inner_map_map, hQ, ← hA, timeEquiv_apply, inner_joinTime] at h
    · rw [← norm_joinTime_sq, ← norm_acrossMap y, ← Q.norm_map (acrossMap y), ← hA]
      rfl
    · have h : ∀ᶠ y : E3 in 𝓝 0, 3000 * ‖y‖ ^ 2 < 1 :=
        (by fun_prop : Continuous fun y : E3 => 3000 * ‖y‖ ^ 2).tendsto' 0 0 (by simp)
          |>.eventually_lt_const one_pos
      filter_upwards [h] with y hy
      refine timeEquiv.symm_apply_eq.2 ?_
      rw [hP, fold_axisPoint hy.le, map_add, hQ, map_add, ← hA]
      rfl

end WebFoams
