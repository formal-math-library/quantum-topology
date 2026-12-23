/-
Distances on the product of the line with a three-manifold in Euclidean space.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# Distances in Euclidean space

An embedding of a closed three-manifold in Euclidean space gives distances on the product of the
line with it. For near points they are comparable to those of a frame.

## Main results

* `SeibergWitten.VortexPosition.exists_dist_le_of_isWithin`,
  `SeibergWitten.VortexPosition.exists_isWithin_of_dist_le`: both distances are comparable.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeibergWitten.VortexPosition

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ)

include he hκ

omit [T2Space Y] in
/-- **Near points are near in Euclidean space**. -/
theorem exists_dist_le_of_isWithin : ∃ C, 0 < C ∧ ∀ ρ p q, IsWithin e ρ p q →
    dist (p.1, κ p.2) (q.1, κ q.2) ≤ C * ρ := by
  obtain ⟨B, hB, hκB⟩ := VortexSurface.exists_norm_pathDeriv_le he hκ
  refine ⟨4 * B + 1, by positivity, fun ρ p q h => ?_⟩
  have hρ := h.nonneg
  refine max_le ?_ ?_
  · have h1 := h (fun t _ => t) contMDiff_fst fun t y h => by
      have h2 (i : Fin 3) : frameDeriv e i (fun _ : Y => t) y = 0 :=
        FrameHodge.frameDeriv_constant t i y
      simpa [VortexSurface.pathDeriv, h2, Quaternion.inner_def] using abs_real_inner_le_norm h 1
    rw [dist_comm, Real.dist_eq]
    nlinarith
  · set w := κ q.2 - κ p.2
    have h1 := h.abs_sub_le (f := fun _ y => ⟪w, κ y⟫_ℝ)
      (((innerSL ℝ w).contMDiff.comp hκ).comp contMDiff_snd) (C := 4 * B * ‖w‖) (by positivity)
      fun t y h => by
        have h2 := VortexSurface.pathDeriv_comp (e := e) (f := fun _ => κ) (g := innerSL ℝ w)
          (t := t) (y := y) ((hκ.comp contMDiff_snd).mdifferentiableAt (by simp))
          (innerSL ℝ w).differentiableAt h
        rw [ContinuousLinearMap.fderiv] at h2
        refine (congrArg abs h2).trans_le ((abs_real_inner_le_norm w _).trans ?_)
        rw [mul_comm (4 * B), mul_assoc]
        gcongr
        exact VortexSurface.norm_pathDeriv_le (fun k => hκB k t y) h
    rw [dist_comm, dist_eq_norm]
    have h2 : ⟪w, κ q.2⟫_ℝ - ⟪w, κ p.2⟫_ℝ = ‖w‖ ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    simp only [h2, abs_sq] at h1
    change ‖w‖ ≤ _
    by_contra! h3
    have h4 : 0 < ‖w‖ := (by positivity : 0 ≤ (4 * B + 1) * ρ).trans_lt h3
    nlinarith [mul_lt_mul_of_pos_left h3 h4, mul_nonneg h4.le hρ]

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ)
  (hi : Function.Injective κ)
  (hd : ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))

include he hκ hd

/-- Near points of the embedded manifold are near. -/
private theorem eventually_isWithin (y : Y) : ∃ C, 0 < C ∧ ∀ᶠ w in 𝓝 (((0 : ℝ), y), ((0 : ℝ), y)),
    IsWithin e (C * dist (w.1.1, κ w.1.2) (w.2.1, κ w.2.2)) w.1 w.2 := by
  obtain ⟨R, hR, hbox⟩ := exists_isBox_near he
  obtain ⟨Φ, J, x, hΦ, hx, -, -⟩ := hbox (0, y)
  have hx0 : x ∈ ball x R⁻¹ := mem_ball_self (by positivity)
  obtain ⟨Θ, -, hΘt, -, hΘs, -, -⟩ := hΦ.exists_openPartialHomeomorph isOpen_ball
  have hΦx := hΦ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hx0)
  have hF1 : ContDiffAt ℝ ∞ (fun p => (Φ p).1) x := hΦx.fst.contDiffAt
  have hF2 : ContDiffAt ℝ ∞ (fun p => κ (Φ p).2) x := (hκ.contMDiffAt.comp x hΦx.snd).contDiffAt
  have hF := (hF1.hasStrictFDerivAt (by simp)).prodMk (hF2.hasStrictFDerivAt (by simp))
  have hF' : Function.Injective ((fderiv ℝ (fun p => (Φ p).1) x).prod
      (fderiv ℝ (fun p => κ (Φ p).2) x)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hΦ.injective_boxDeriv x hx0 ?_
    have h2 := mfderiv_comp (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) x
      (hκ.mdifferentiableAt (by simp)) (hΦx.snd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h2
    rw [map_zero]
    have h3 : fderiv ℝ (fun p => (Φ p).1) x v = 0 := congrArg Prod.fst hv
    have h4 : fderiv ℝ (fun p => κ (Φ p).2) x v = 0 := congrArg Prod.snd hv
    exact Prod.ext h3 (hd _ (((DFunLike.congr_fun h2 v).symm.trans h4).trans (map_zero _).symm))
  obtain ⟨C, hC⟩ := (hF.isTheta_sub (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hF')).isInducing).2.bound
  have hr : closedBall x (R⁻¹ / 2) ⊆ ball x R⁻¹ :=
    closedBall_subset_ball (half_lt_self (by positivity))
  obtain ⟨B, hB⟩ := (isCompact_closedBall x (R⁻¹ / 2)).exists_bound_of_continuousOn
    (f := LargeField.boxQuaternion he Φ)
      ((LargeField.continuousOn_boxQuaternion isOpen_ball hΦ.contMDiffOn).mono hr)
  have h2 : closedBall x (R⁻¹ / 2) ∈ 𝓝 x := closedBall_mem_nhds x (by positivity)
  have h3 : map Φ (𝓝 x) = 𝓝 (0, y) := by
    have h4 := Θ.symm.map_nhds_eq (x := x) (by simpa [hΘt] using hx0)
    rwa [hΘs, hx] at h4
  refine ⟨|B| * |C| + 1, by positivity, ?_⟩
  rw [nhds_prod_eq, ← h3, prod_map_map_eq, eventually_map, ← nhds_prod_eq]
  filter_upwards [hC, prod_mem_nhds h2 h2] with w hw1 hw2
  refine (isWithin_of_chart (he := he) isOpen_ball hΦ.contMDiffOn (convex_closedBall x (R⁻¹ / 2)) hr
    (C := |B|) (fun p hp v => ?_) hw2.1 hw2.2).mono ?_
  · exact ContinuousLinearMap.le_of_opNorm_le _ ((hB p hp).trans (le_abs_self B)) v
  · rw [norm_sub_rev, add_mul, one_mul, mul_assoc, dist_eq_norm]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hw1.trans ?_) (abs_nonneg B))
      (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)

include hi

/-- **Points that are near in Euclidean space are near**. -/
theorem exists_isWithin_of_dist_le : ∃ C, 0 < C ∧ ∀ p q : ℝ × Y,
    dist (p.1, κ p.2) (q.1, κ q.2) ≤ C⁻¹ →
      IsWithin e (C * dist (p.1, κ p.2) (q.1, κ q.2)) p q := by
  have h1 : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set Y), 0 < a → ∀ q : ℝ × Y,
      dist (0, κ y) (q.1, κ q.2) ≤ a → IsWithin e (a⁻¹ * dist (0, κ y) (q.1, κ q.2)) (0, y) q := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    obtain ⟨C, hC, h⟩ := eventually_isWithin he hκ hd y
    have hg : IsInducing fun p : ℝ × Y => (p.1, κ p.2) :=
      IsInducing.id.prodMap (hκ.continuous.isClosedEmbedding hi).isInducing
    rw [nhds_prod_eq, hg.nhds_eq_comap, prod_comap_comap_eq, eventually_comap] at h
    obtain ⟨δ, hδ, h2⟩ := (nhds_basis_ball.prod_self).mem_iff.1 h
    have h3 : ∀ᶠ z : ℝ × Y in 𝓝 (0, y), z.1 < min (δ / 2) C⁻¹ :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const (by positivity)
    have h4 : ∀ᶠ z : ℝ × Y in 𝓝 (0, y), dist (κ z.2) (κ y) < δ / 2 :=
      ((hκ.continuous.comp continuous_snd).dist continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using hδ)
    filter_upwards [h3, h4] with z h5 h6 hz q hq
    have h7 : (((0 : ℝ), κ z.2), (q.1, κ q.2)) ∈ ball (0, κ y) δ ×ˢ ball (0, κ y) δ := by
      have h8 : dist ((0 : ℝ), κ z.2) (0, κ y) < δ / 2 := by simpa [Prod.dist_eq, hδ] using h6
      refine ⟨mem_ball.2 (by linarith),
        mem_ball.2 ((dist_triangle_left _ _ (0, κ z.2)).trans_lt ?_)⟩
      linarith [min_le_left (δ / 2) C⁻¹]
    refine (h2 h7 (((0 : ℝ), z.2), q) rfl).mono ?_
    gcongr
    exact (le_inv_comm₀ hC hz).2 (h5.le.trans (min_le_right _ _))
  obtain ⟨a, ha, ha0 : 0 < a⟩ :=
    ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨a⁻¹, by positivity, fun p q hpq f hf hf1 => ?_⟩
  have h2 : dist (0, κ p.2) (q.1 - p.1, κ q.2) = dist (p.1, κ p.2) (q.1, κ q.2) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, neg_sub]
  have h3 := ha p.2 trivial ha0 (q.1 - p.1, q.2) (by rwa [h2, ← inv_inv a])
    (fun t => f (p.1 + t)) (hf.comp (g := fun p : ℝ × Y => f p.1 p.2)
      (f := fun q : ℝ × Y => (p.1 + q.1, q.2))
      ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)) fun t y h => by
        rw [VortexSurface.pathDeriv_comp_add]
        exact hf1 _ y h
  simpa [h2] using h3

end SeibergWitten.VortexPosition
