/-
Small coordinates of the product of the line with a three-manifold in terms of finitely many ones.
-/
import Canon.Lemmas.Analysis.Calculus.DerivativeEquation
import Canon.Lemmas.EmbeddedContact.Nearby.BoxCongr
import Canon.Lemmas.SeibergWitten.LargeField.BoxFunction
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChart
import Canon.Lemmas.SeibergWitten.VortexPosition.Coordinates
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallPartition

/-!
# Small coordinates

The product of the line with a compact three-manifold is covered by finitely many boxes, moved in
time. We show that small coordinates have their values in one of these boxes, and that coordinates
along a surface then are a change of coordinates, with bounds that do not depend on the surface.

## Main results

* `SeibergWitten.VortexPosition.exists_forall_mem_image`: small maps.
* `SeibergWitten.VortexPosition.exists_isChange`: coordinates along surfaces.
-/

open EmbeddedContact FarFloer.Taubes Filter Manifold Metric SeibergWitten.LargeField Set Topology
open FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface (leftMul)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {Φ Ψ : ℂ × ℂ → ℝ × Y}
  {p : ℂ × ℂ}

/-- The differential as a quaternion depends only on the germ of the map. -/
theorem boxQuaternion_congr (h : Φ =ᶠ[𝓝 p] Ψ) : boxQuaternion he Φ p = boxQuaternion he Ψ p := by
  have h1 := boxDeriv_congr h
  have h2 := h.self_of_nhds
  have h3 (i : Option (Fin 3)) : boxComponent he Φ p i = boxComponent he Ψ p i := by
    cases i with
    | none => exact congrArg (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)) ∘L ·) h1
    | some k => rw [boxComponent, boxComponent, h1, h2]
  simp only [boxQuaternion, h3]

/-- The differential of composed coordinates, moved in time. -/
theorem boxQuaternion_raise_comp {ψ : ℂ × ℂ → ℂ × ℂ} (a : ℝ)
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 Φ (ψ p)) (hψ : DifferentiableAt ℝ ψ p) :
    boxQuaternion he (fun p => raise a (Φ (ψ p))) p =
      (boxQuaternion he Φ (ψ p)).comp (fderiv ℝ ψ p) := by
  have h1 : boxDeriv (fun p => raise a (Φ (ψ p))) p = (boxDeriv Φ (ψ p)).comp (fderiv ℝ ψ p) :=
    (LargeField.boxDeriv_raise (fun p => Φ (ψ p)) a p).trans (boxDeriv_comp hΦ hψ)
  have h2 (x : ℂ × ℂ) (i : Option (Fin 3)) :
      boxComponent he (fun p => raise a (Φ (ψ p))) p i x =
        boxComponent he Φ (ψ p) i (fderiv ℝ ψ p x) := by
    have h3 := DFunLike.congr_fun h1 x
    cases i with
    | none => exact congrArg Prod.fst h3
    | some k =>
      exact congrArg (fun w => (he.toBasisAt (mem_univ (Φ (ψ p)).2)).equivFun w.2 k) h3
  refine ContinuousLinearMap.ext fun x => ?_
  simp [boxQuaternion, h2]

/-- The components of a vector are at most its length. -/
theorem abs_boxComponent_le (i : Option (Fin 3)) (x : ℂ × ℂ) :
    |boxComponent he Φ p i x| ≤ ‖boxQuaternion he Φ p x‖ := by
  rw [← inner_boxQuaternion]
  simpa [norm_pathUnit] using abs_real_inner_le_norm (boxQuaternion he Φ p x) (pathUnit i)

variable [CompactSpace Y] [T2Space Y]

/-- **Small maps** have their values in one of finitely many boxes, moved in time. -/
theorem exists_forall_mem_image {κ : Type*} {Φ : κ → ℂ × ℂ → ℝ × Y}
    {U : κ → Set (ℂ × ℂ)} (hU : ∀ j, IsOpen (U j))
    (hΦ : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ j) (U j) ∧ InjOn (Φ j) (U j) ∧
      ∀ p ∈ U j, Function.Injective (boxDeriv (Φ j) p))
    (hcov : ∀ y, ∃ j, ∃ p ∈ U j, (Φ j p).2 = y) : ∃ c > 0, ∀ Ψ : ℂ × ℂ → ℝ × Y,
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ (ball 0 2) →
      (∀ p ∈ ball 0 2, ∀ x, ‖boxQuaternion he Ψ p x‖ ≤ c * ‖x‖) →
      ∃ j a, ∀ p ∈ ball 0 2, ∃ q ∈ U j, raise a (Φ j q) = Ψ p := by
  obtain ⟨C, N, hC⟩ := exists_partition_of_boxes he hU hΦ hcov
  obtain ⟨σ, χ, j, s, c, h1, h2⟩ := hC (max C 1) (le_max_left _ _)
  set D := |C * max C 1|
  refine ⟨1 / (16 * (N + 1) * (D + 1)), by positivity, fun Ψ hΨ hd => ?_⟩
  obtain ⟨S, hS, h3⟩ := h2 (Ψ 0)
  have h4 := h3.self_of_nhds.2
  obtain ⟨i, hi, h5⟩ : ∃ i ∈ S, 1 / (N + 1 : ℝ) ≤ χ i (Ψ 0) := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_of_sum_ne_zero (h4 ▸ one_ne_zero)) ?_
    rw [h4, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hS.trans N.le_succ
  refine ⟨j i, s i, fun p hp => ?_⟩
  obtain ⟨h6, h7, h8, h9⟩ := h1 i
  have h10 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := hasFDerivAt_comp_box he (f := fun t y => χ i (t, y))
    h7 ((hΨ.contMDiffAt (isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp))
  have h11 : ‖χ i (Ψ p) - χ i (Ψ 0)‖ ≤ 1 / (4 * (N + 1)) * ‖p - 0‖ := by
    refine (convex_ball (0 : ℂ × ℂ) 2).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun p => χ i (Ψ p)) (fun p hp => (h10 p hp).hasFDerivWithinAt) (fun p hp => ?_)
      (mem_ball_self two_pos) hp
    have h12 (k : Option (Fin 3)) (t : ℝ) (y : Y) :
        |pathDeriv e k (fun t y => χ i (t, y)) t y| ≤ D := by
      refine le_trans (le_of_eq ?_) (((h9 t y).2 (k.elim 0 Fin.succ)).trans (le_abs_self _))
      rcases k with _ | k
      · simp [VortexSurface.pathDeriv, VortexSurface.unit, pathDeriv]
      · fin_cases k <;>
          simp [VortexSurface.pathDeriv, VortexSurface.unit, pathDeriv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [sum_apply]
    refine (norm_sum_le_of_le _ (n := fun _ => 1 / (16 * (N + 1) * (D + 1)) * ‖x‖ * D)
      fun k _ => ?_).trans ?_
    · rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      exact mul_le_mul ((abs_boxComponent_le k x).trans (hd p hp x)) (h12 k _ _) (norm_nonneg _)
        (by positivity)
    · have h13 : D / (D + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc _ = 1 / (4 * (N + 1)) * (D / (D + 1)) * ‖x‖ := by
            simp
            field_simp
            ring
        _ ≤ 1 / (4 * (N + 1)) * 1 * ‖x‖ := by gcongr
        _ = _ := by rw [mul_one]
  have h12 : 0 < χ i (Ψ p) := by
    rw [sub_zero, Real.norm_eq_abs, abs_le] at h11
    have h13 : 1 / (4 * (N + 1) : ℝ) * ‖p‖ < 1 / (N + 1) :=
      calc 1 / (4 * (N + 1) : ℝ) * ‖p‖ < 1 / (4 * (N + 1)) * 4 := by
            gcongr
            linarith [mem_ball_zero_iff.1 hp]
        _ = 1 / (N + 1) := by field_simp
    linarith
  obtain ⟨q, hq, hqp⟩ := h8 (subset_tsupport _ h12.ne')
  exact ⟨q, h6 (ball_subset_closedBall hq), hqp⟩

omit [CompactSpace Y] [T2Space Y] in
/-- **Coordinates along a surface** with values in a box are a change of coordinates. -/
theorem exists_isChange {v : Y → Fin 3 → ℝ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΦ : IsBox (leftMul he v) (ball 0 3) Φ J) (K : ℝ) : ∃ K', ∀ {Z Ψ J' a},
      IsAxisChart he v K Z Ψ J' → (∀ p ∈ ball 0 2, ∃ q ∈ ball 0 (1 / 2), raise a (Φ q) = Ψ p) →
        ∃ ψ, IsChange ψ K' ∧ ∀ p ∈ ball 0 2, raise a (Φ (ψ p)) = Ψ p ∧
          boxQuaternion he Ψ p = (boxQuaternion he Φ (ψ p)).comp (fderiv ℝ ψ p) := by
  obtain ⟨Θ, hΘ, hΘΦ⟩ := hΦ.exists_inverse isOpen_ball
  have h1 : ContDiffOn ℝ ∞ (boxQuaternion he Φ) (ball 0 3) :=
    ContDiffOn.sum fun i _ => (contDiffOn_boxComponent he isOpen_ball hΦ.contMDiffOn i).smulRight
      contDiffOn_const
  have hinv (q) (hq : q ∈ ball (0 : ℂ × ℂ) 3) :=
    isInvertible_boxQuaternion he (hΦ.injective_boxDeriv q hq)
  set G : ℂ × ℂ → ℍ[ℝ] →L[ℝ] ℂ × ℂ := fun q => (boxQuaternion he Φ q).inverse with hG
  have h2 : ContDiffOn ℝ ∞ G (ball 0 3) := fun q hq =>
    (hinv q hq).contDiffAt_map_inverse.comp_contDiffWithinAt q (h1 q hq)
  have h13 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_bound_of_continuousOn
    (f := boxQuaternion he Φ) (h1.continuousOn.mono h13)
  choose C hC using fun k : ℕ => (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_bound_of_continuousOn
    (f := iteratedFDerivWithin ℝ k G (ball 0 3))
    ((h2.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      isOpen_ball.uniqueDiffOn).mono h13)
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_le_of_fderiv_eq (E := ℂ × ℂ) (H := ℍ[ℝ])
    (|K| + ∑ k ∈ Finset.range 3, |C k|) 3
  refine ⟨2 + |M| + |K| * |B|, fun {Z Ψ J' a} h hm => ?_⟩
  have hr (x : ℝ × Y) : raise (-a) (raise a x) = x := Prod.ext (by simp [raise]) rfl
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (raise (-a) : ℝ × Y → ℝ × Y) := by
    have hs' : (raise (-a) : ℝ × Y → ℝ × Y) = fun x => (x.1 + -a, x.2) :=
      funext fun x => Prod.ext (by simp [raise, add_comm]) rfl
    rw [hs']
    refine ContMDiff.prodMk ?_ contMDiff_snd
    exact contMDiff_fst.add contMDiff_const
  set ψ : ℂ × ℂ → ℂ × ℂ := fun p => Θ (raise (-a) (Ψ p)) with hψ
  have h3 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      ψ p ∈ ball (0 : ℂ × ℂ) (1 / 2) ∧ raise a (Φ (ψ p)) = Ψ p := by
    obtain ⟨q, hq, hqp⟩ := hm p hp
    have h4 : ψ p = q := by
      rw [hψ]
      beta_reduce
      rw [← hqp, hr]
      exact hΘΦ (ball_subset_ball (by norm_num) hq)
    rw [h4]
    exact ⟨hq, hqp⟩
  have h4 : MapsTo ψ (ball 0 2) (ball 0 3) := fun p hp => ball_subset_ball (by norm_num) (h3 p hp).1
  have h5 : ContDiffOn ℝ ∞ ψ (ball 0 2) := contMDiffOn_iff_contDiffOn.1
    (hΘ.comp (hs.comp_contMDiffOn h.isBox.contMDiffOn) fun p hp =>
      ⟨ψ p, h4 hp, ((congrArg (raise (-a)) (h3 p hp).2.symm).trans (hr _)).symm⟩)
  have h6 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      boxQuaternion he Ψ p = (boxQuaternion he Φ (ψ p)).comp (fderiv ℝ ψ p) := by
    rw [← boxQuaternion_raise_comp a ((hΦ.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds (h4 hp))).of_le (by simp))
      ((h5.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp))]
    exact boxQuaternion_congr (eventually_of_mem (isOpen_ball.mem_nhds hp) fun q hq =>
      (h3 q hq).2.symm)
  have h7 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      fderiv ℝ ψ p = (G (ψ p)).comp (boxQuaternion he Ψ p) := by
    rw [h6 p hp, ← ContinuousLinearMap.comp_assoc, hG, (hinv _ (h4 hp)).inverse_comp_self,
      ContinuousLinearMap.id_comp]
  have h8 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : ψ p ∈ closedBall (0 : ℂ × ℂ) 1 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num) (h3 p hp).1)
  have h9 : ContDiffOn ℝ ∞ (boxQuaternion he Ψ) (ball 0 2) := ContDiffOn.sum fun i _ =>
    (contDiffOn_boxComponent he isOpen_ball h.isBox.contMDiffOn i).smulRight contDiffOn_const
  have h10 := hM isOpen_ball isOpen_ball h5 h2 h9 h4 h7 fun p hp k hk => by
    refine ⟨?_, (h.norm_iteratedFDeriv_le p hp k (by omega)).trans ((le_abs_self K).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => abs_nonneg _)))⟩
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball (h4 hp)]
    exact (hC k _ (h8 p hp)).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_range.2 hk)).trans
      (le_add_of_nonneg_left (abs_nonneg K))))
  have h11 : 0 ≤ |M| := abs_nonneg M
  have h12 : 0 ≤ |K| * |B| := by positivity
  refine ⟨ψ, ⟨h5, fun p hp q hq hpq => ?_, fun p hp => ?_, fun p hp x => ?_, fun p hp k hk => ?_⟩,
    fun p hp => ⟨(h3 p hp).2, h6 p hp⟩⟩
  · refine h.isBox.injOn hp hq ?_
    rw [← (h3 p hp).2, ← (h3 q hq).2, hpq]
  · refine closedBall_subset_ball' ?_
    have h14 := mem_ball.1 (h3 p hp).1
    have h15 : 1 / (2 + |M| + |K| * |B|) ≤ 1 / 2 := by gcongr; linarith
    linarith
  · calc ‖x‖ ≤ K * ‖boxQuaternion he Ψ p x‖ := h.norm_le p hp x
      _ ≤ |K| * (|B| * ‖fderiv ℝ ψ p x‖) := by
        rw [h6 p hp]
        gcongr
        · exact le_abs_self K
        · exact ContinuousLinearMap.le_of_opNorm_le _ ((hB _ (h8 p hp)).trans (le_abs_self B)) _
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        linarith
  · cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      linarith [mem_closedBall_zero_iff.1 (h8 p hp)]
    | succ k => linarith [h10 p hp k hk, le_abs_self M]

end SeibergWitten.VortexPosition
