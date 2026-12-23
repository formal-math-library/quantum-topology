/-
The integral over the last point of a product with a volume form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.ChartIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.LastPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FrontWedge

/-!
# The integral over the last point of a volume form times a form of the other points

Let a form on configurations be the product of `n` one-forms, a function and a form of the first
points, where the one-forms are on the last point the differentials of its coordinates in a ball
of a chart.  Its integral over the last point is, up to a sign, the integral of the function over
the ball times the form of the first points.

## Main results

* `QuantisationTheory.BVBFV.lastSlot_frontWedge`
* `QuantisationTheory.BVBFV.lastPointIntegral_eq_smul`
-/

open MeasureTheory Module Set Function Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The contraction of `n` one-forms which are the coordinates on `ℝⁿ`. -/
theorem lastSlot_frontWedge {ℓ : Fin n → X × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hℓ : ∀ i w, ℓ i (0, w) = w i) (Z : X [⋀^Fin r]→L[ℝ] ℝ) :
    lastSlot (frontWedge ℓ (Z.compContinuousLinearMap (ContinuousLinearMap.fst ℝ X _))) =
      (-1 : ℝ) ^ (r * n) • Z := by
  let A : X →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => -(ℓ i).comp (ContinuousLinearMap.inl ℝ X _))
  have hA : ∀ x i, A x i = -ℓ i (x, 0) := fun x i => rfl
  rw [← lastSlot_shear _ A, frontWedge_compContinuousLinearMap]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hsplit : ∀ i (x : X) (w : EuclideanSpace ℝ (Fin n)), ℓ i (x, w) = ℓ i (x, 0) + w i :=
    fun i x w => by rw [← hℓ i w, ← map_add]; simp
  rw [lastSlot_apply, frontWedge_append]
  · rfl
  · intro i j
    simp [hsplit i (v j) (A (v j)), hA]
  · intro i j
    simp [lastFrame, hℓ]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- The integral of zero. -/
theorem lastPointIntegral_eq_zero {y : Fin m → N}
    {γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ}
    (hγ : ∀ x, γ (Fin.snoc y x) = 0) : lastPointIntegral oN γ y = 0 := by
  have h : ∀ x, lastPointDensity oN γ y x = 0 := fun x => by
    rw [lastPointDensity, hγ]
    split_ifs
    · rfl
    · exact smul_eq_zero_of_right _ (ContinuousAlternatingMap.ext fun v => by simp [lastSlot_apply])
  exact finsum_eq_zero_of_forall_eq_zero fun c => by simp [chartIntegral, h]

/-- **The integral over the last point** of a function of its coordinates in a ball of a chart times
their differentials and a form of the first points. -/
theorem lastPointIntegral_eq_smul (hn : n ≠ 0) {y : Fin m → N} {c : N}
    {u₀ : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hρ : 0 < ρ)
    (hball : ∀ u ∈ Metric.ball u₀ ρ, u ∈ (extChartAt (𝓡 n) c).target ∧
      chartSign oN c ((extChartAt (𝓡 n) c).symm u) = s)
    {γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f (Metric.ball 0 1))
    (Z : PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
    (hin : ∀ x ∈ (extChartAt (𝓡 n) c).source, x ∉ range y →
      extChartAt (𝓡 n) c x ∈ Metric.ball u₀ ρ →
        ∃ ℓ : Fin n → PowerVector n (m + 1) →L[ℝ] ℝ,
          γ (Fin.snoc y x) = f (ρ⁻¹ • (extChartAt (𝓡 n) c x - u₀)) •
            frontWedge ℓ (Z.compContinuousLinearMap
              (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc)) ∧
          ∀ i (w : EuclideanSpace ℝ (Fin n)),
            ℓ i (Fin.snoc 0 (tangentCoordChange (𝓡 n) c x x w : EuclideanSpace ℝ (Fin n))) =
              ρ⁻¹ * w i)
    (hout : ∀ x ∉ range y, γ (Fin.snoc y x) ≠ 0 →
      x ∈ (extChartAt (𝓡 n) c).source ∧ extChartAt (𝓡 n) c x ∈ Metric.ball u₀ ρ) :
    lastPointIntegral oN γ y =
      (s * (-1) ^ (r * n) * ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f v) • Z := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  set U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  set g : EuclideanSpace ℝ (Fin n) → N := fun v => (extChartAt (𝓡 n) c).symm (u₀ + ρ • v)
  have hmem : ∀ v ∈ U, u₀ + ρ • v ∈ Metric.ball u₀ ρ := fun v hv => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (by simpa [U] using hv)
  have hgx : ∀ v ∈ U, g v ∈ (extChartAt (𝓡 n) c).source ∧
      extChartAt (𝓡 n) c (g v) = u₀ + ρ • v := fun v hv =>
    ⟨(extChartAt (𝓡 n) c).map_target (hball _ (hmem v hv)).1,
      (extChartAt (𝓡 n) c).right_inv (hball _ (hmem v hv)).1⟩
  have hsymm : ∀ v ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (extChartAt (𝓡 n) c).symm (u₀ + ρ • v) := fun v hv =>
    ((contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds
      (hball _ (hmem v hv)).1)).mdifferentiableAt (n := ∞) (by simp)
  have haff : ∀ v, HasFDerivAt (fun v => u₀ + ρ • v)
      (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v := fun v =>
    ((hasFDerivAt_id v).const_smul ρ).const_add u₀
  have hg : ∀ v ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) g v := fun v hv =>
    (hsymm v hv).comp v (haff v).differentiableAt.mdifferentiableAt
  have hderiv : ∀ v ∈ U, (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) g v :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        tangentCoordChange (𝓡 n) c (g v) (g v)).comp
          (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := fun v hv => by
    rw [show g = (extChartAt (𝓡 n) c).symm ∘ fun v => u₀ + ρ • v from rfl,
      mfderiv_comp v (hsymm v hv) (haff v).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      (haff v).fderiv]
    refine congrArg (fun t : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => t.comp
      (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) ?_
    show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) c).symm (u₀ + ρ • v) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = _
    rw [← (hgx v hv).2, ← mfderivWithin_univ, ← (𝓡 n).range_eq_univ]
    exact Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange
      (extChartAt_source (𝓡 n) c ▸ (hgx v hv).1)
  have hinj : InjOn g U := fun v hv w hw h => by
    have h1 := (hgx v hv).2.symm.trans ((congrArg _ h).trans (hgx w hw).2)
    exact smul_right_injective _ hρ.ne' (add_left_cancel h1)
  have hsupp : ∀ x, lastPointDensity oN γ y x ≠ 0 → x ∈ g '' U := fun x hx => by
    by_cases hy : x ∈ range y
    · exact absurd (by rw [lastPointDensity, if_pos hy]) hx
    obtain ⟨hxs, hxb⟩ := hout x hy fun h0 => hx (by
      rw [lastPointDensity, if_neg hy, h0]
      exact smul_eq_zero_of_right _
        (ContinuousAlternatingMap.ext fun v => by simp [lastSlot_apply]))
    refine ⟨ρ⁻¹ • (extChartAt (𝓡 n) c x - u₀), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ,
        mul_one]
      exact mem_ball_iff_norm.1 hxb
    · simp only [g]
      rw [smul_inv_smul₀ hρ.ne', add_sub_cancel, (extChartAt (𝓡 n) c).left_inv hxs]
  have hval : ∀ v ∈ U, g v ∉ range y →
      |(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) g v :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| •
          lastPointDensity oN γ y (g v) = (s * (-1) ^ (r * n) * f v) • Z := fun v hv hy => by
    obtain ⟨ℓ, hγ, hℓ⟩ := hin (g v) (hgx v hv).1 hy ((hgx v hv).2 ▸ hmem v hv)
    rw [hderiv v hv]
    refine (abs_det_smul_lastPointDensity oN γ (hgx v hv).1 hy _).trans ?_
    have hdet : (SignType.sign (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det : ℝ) =
        1 := by
      have h := LinearMap.det_smul ρ (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
      rw [finrank_euclideanSpace_fin, LinearMap.det_id, mul_one] at h
      rw [show (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = ρ ^ n from h,
        sign_pos (by positivity), SignType.coe_one]
    rw [(hgx v hv).2, add_sub_cancel_left, inv_smul_smul₀ hρ.ne'] at hγ
    set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      tangentCoordChange (𝓡 n) c (g v) (g v)
    set M : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
        Fin (m + 1) → EuclideanSpace ℝ (Fin n) :=
      (appendLast m (EuclideanSpace ℝ (Fin n))).comp ((ContinuousLinearMap.id ℝ _).prodMap
        (T.comp (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) with hM
    have hfst : (ContinuousLinearMap.pi fun i : Fin m => ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (m + 1) => EuclideanSpace ℝ (Fin n)) i.castSucc).comp M =
          ContinuousLinearMap.fst ℝ _ _ := by
      refine ContinuousLinearMap.ext fun z => funext fun i => ?_
      simp [hM, appendLast_apply]
    have hslot : lastSlot ((frontWedge ℓ (Z.compContinuousLinearMap (ContinuousLinearMap.pi
        fun i : Fin m => ContinuousLinearMap.proj i.castSucc))).compContinuousLinearMap M) =
          (-1 : ℝ) ^ (r * n) • Z := by
      rw [frontWedge_compContinuousLinearMap, ← lastSlot_frontWedge (ℓ := fun i => (ℓ i).comp M)]
      · rw [← hfst]
        rfl
      · intro i w
        have h := hℓ i (ρ • w)
        rw [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hρ.ne'] at h
        rw [← h]
        exact congrArg (ℓ i) (appendLast_apply _)
    rw [hdet, one_mul, hγ, show chartSign oN c (g v) = s from (hball _ (hmem v hv)).2]
    refine (congrArg (s • ·)
      ((map_smul lastSlot (f v) _).trans (congrArg (f v • ·) hslot))).trans ?_
    simp only [smul_smul]
    congr 1
    ring
  have hnull : volume (U ∩ g ⁻¹' range y) = 0 :=
    (Finite.of_finite_image ((finite_range y).subset (image_subset_iff.2 fun v hv => hv.2))
      (hinj.mono inter_subset_left)).measure_zero _
  have hae : ∀ᵐ v ∂volume.restrict U,
      |(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) g v :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| •
          lastPointDensity oN γ y (g v) = (s * (-1) ^ (r * n) * f v) • Z :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (measure_mono_null (fun v hv => by
      by_contra h
      exact hv fun hvU => hval v hvU fun hy => h ⟨hvU, hy⟩) hnull)
  rw [lastPointIntegral, finsum_chartIntegral_eq_setIntegral_parametrization (𝓡 n) volume
    Metric.isOpen_ball.measurableSet hg hinj hsupp
    (((hf.const_mul _).smul_const Z).congr (hae.mono fun _ h => h.symm)), integral_congr_ae hae,
    integral_smul_const, integral_const_mul]

end QuantisationTheory.BVBFV

end
