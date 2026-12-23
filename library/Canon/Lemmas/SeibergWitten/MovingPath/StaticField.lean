/-
Fields on a three-manifold that do not change in time, near a point where they are not zero.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxVolume
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists

/-!
# Fields that do not change in time

Near a point where a smooth field on a three-manifold is not zero, it is the product of its length
and its direction. Both extend to the manifold, and there are coordinates of the product with the
line in which left multiplication by the direction is an almost complex structure.

## Main results

* `SeibergWitten.MovingPath.exists_length_direction`: the length and the direction.
* `SeibergWitten.MovingPath.exists_isFieldAt_const`: their derivatives are bounded.
* `SeibergWitten.MovingPath.exists_isFieldChart_const`: the coordinates.
-/

open EmbeddedContact Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **The length and the direction** of a field near a point where it is not zero. -/
theorem exists_length_direction {w : Y → Fin 3 → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    {y : Y} (hy : w y ≠ 0) : ∃ (l : Y → ℝ) (v : Y → Fin 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧ (∀ z, 0 < l z) ∧ (∀ z, v z ⬝ᵥ v z = 1) ∧
        ∀ᶠ z in 𝓝 y, w z = l z • v z := by
  have h1 : {z | ‖w z - w y‖ < ‖w y‖} ∈ 𝓝 y := by
    have h2 : ContinuousAt (fun z => ‖w z - w y‖) y :=
      (hw.continuous.continuousAt.sub continuousAt_const).norm
    exact h2.tendsto.eventually_lt_const (by simpa using hy)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) y).mem_iff.1 h1
  let F (z : Y) : Fin 3 → ℝ := w y + χ z • (w z - w y)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F :=
    contMDiff_const.add (χ.contMDiff.smul (hw.sub contMDiff_const))
  have hF0 (z : Y) : F z ≠ 0 := fun h => by
    by_cases hz : z ∈ tsupport χ
    · have h2 : ‖w y‖ ≤ ‖w z - w y‖ := by
        refine (congrArg norm (eq_neg_of_add_eq_zero_left h)).trans_le ?_
        rw [norm_neg, norm_smul, Real.norm_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
      exact absurd (hχ hz) (not_lt.2 h2)
    · refine hy ?_
      simpa [F, image_eq_zero_of_notMem_tsupport hz] using h
  have hF1 (z : Y) : 0 < F z ⬝ᵥ F z :=
    (Finset.sum_nonneg fun k _ => mul_self_nonneg (F z k)).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 (hF0 z))
  have hFF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => F z ⬝ᵥ F z := by
    simp only [dotProduct]
    exact contMDiff_finsetSum fun k _ => (contMDiff_pi_space.1 hF k).mul (contMDiff_pi_space.1 hF k)
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => √(F z ⬝ᵥ F z) := fun z =>
    (Real.contDiffAt_sqrt (hF1 z).ne').contMDiffAt.comp z (hFF z)
  have hl0 (z : Y) : 0 < √(F z ⬝ᵥ F z) := Real.sqrt_pos.2 (hF1 z)
  refine ⟨fun z => √(F z ⬝ᵥ F z), fun z => (√(F z ⬝ᵥ F z))⁻¹ • F z, hl,
    (hl.inv₀ fun z => (hl0 z).ne').smul hF, hl0, fun z => ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h2 := Real.mul_self_sqrt (hF1 z).le
    have h3 := (hl0 z).ne'
    field_simp
    linarith
  · filter_upwards [χ.eventuallyEq_one] with z hz
    rw [smul_inv_smul₀ (hl0 z).ne']
    simp [F, hz]

omit [T2Space Y] in
/-- Fields that do not move have bounded derivatives. -/
theorem exists_isFieldAt_const [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l : Y → ℝ} {v : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hl0 : ∀ y, 0 < l y) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) :
    ∃ D, ∀ t y, IsFieldAt e D (fun _ => l) (fun _ => v) t y := by
  obtain ⟨D₁, -, h1⟩ := exists_derivSize_const_le he hl 3
  obtain ⟨D₂, -, h2⟩ := exists_derivSize_const_le he hv 3
  obtain ⟨D₃, h3⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hl.continuous.inv₀ fun y => (hl0 y).ne').continuousOn
  refine ⟨max D₁ (max D₂ D₃), fun t y => ⟨LargeField.isSmoothFunctionFamily_const hl,
    LargeField.isSmoothFunctionFamily_const hv, .of_forall fun p => hv1 p.2, ?_,
    (h1 t y).trans (le_max_left _ _), (h2 t y).trans ((le_max_left _ _).trans (le_max_right _ _))⟩⟩
  have h4 := (le_abs_self _).trans (h3 y (mem_univ y))
  rw [← mul_inv_cancel₀ (hl0 y).ne', mul_comm]
  exact mul_le_mul_of_nonneg_right (h4.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (hl0 y).le

/-- **Coordinates for a field that does not move.** -/
theorem exists_isFieldChart_const [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (x : ℝ × Y)
    {W : Set (ℝ × Y)} (hW : W ∈ 𝓝 x) : ∃ K Φ J, IsFieldChart he (fun _ => v) K (ball 0 2) Φ J ∧
      MapsTo Φ (ball 0 2) W ∧ Φ 0 = x ∧ ∀ w, J 0 w = Complex.I • w := by
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1
  obtain ⟨-, Φ, J, hΦ, hΦW, hΦ0, hJ0, hJ, -⟩ := hX.exists_isBox_volume_le he x hW
  have h23 : closedBall (0 : ℂ × ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have h23' : ball (0 : ℂ × ℂ) 2 ⊆ ball 0 3 := ball_subset_closedBall.trans h23
  obtain ⟨K₁, hK₁⟩ := hΦ.exists_isNearlyStandard_of_lt hX (s := 2) (by norm_num) fun q hq v =>
    (hJ q hq v).trans (by gcongr; norm_num)
  obtain ⟨K₂, -, hK₂⟩ := exists_norm_le_boxQuaternion (he := he) hΦ isOpen_ball
    (isCompact_closedBall 0 2) h23
  have h1 : ContDiffOn ℝ ∞ (boxQuaternion he Φ) (ball 0 3) := ContDiffOn.sum fun i _ =>
    (contDiffOn_boxComponent he isOpen_ball hΦ.contMDiffOn i).smulRight contDiffOn_const
  have h2 (k : ℕ) : ∃ C, ∀ p ∈ closedBall (0 : ℂ × ℂ) 2,
      ‖iteratedFDeriv ℝ k (boxQuaternion he Φ) p‖ ≤ C := by
    refine (isCompact_closedBall 0 2).exists_bound_of_continuousOn (ContinuousOn.mono ?_ h23)
    exact (h1.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      isOpen_ball.uniqueDiffOn).congr fun p hp =>
        (iteratedFDerivWithin_of_isOpen k isOpen_ball hp).symm
  choose C hC using h2
  refine ⟨max K₁ (max K₂ (max (C 0) (max (C 1) (C 2)))), Φ, J, ⟨hΦ.contMDiffOn.mono h23',
    hΦ.injOn.mono h23', hΦ.contDiffOn.mono h23', hK₁.of_le (le_max_left _ _),
    fun p hp x => boxQuaternion_apply hΦ (h23' hp) x, fun p hp x => ?_, fun p hp k hk => ?_⟩,
    hΦW.mono_left h23', hΦ0, hJ0⟩
  · exact (hK₂ p (ball_subset_closedBall hp) x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · refine (hC k p (ball_subset_closedBall hp)).trans ?_
    interval_cases k <;> simp

end SeibergWitten.MovingPath
