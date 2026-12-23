/-
The functional along moving cylinders near one time.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineSlope

/-!
# The functional hardly grows along slowly moving cylinders

Let a cylinder move slowly near one time of a path of data.  Then the functional of this time
hardly grows along the solutions of the monopole equations: its derivative is nearly minus the
square of the gradient.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_fieldNorm_add_sub_le`: the gradients.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_hasDerivAt_le`: the functional.
-/

open scoped ContDiff Manifold Matrix Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [ConnectedSpace Y] in
/-- The term which comes from the motion of the frames is smooth. -/
theorem isSmoothField_rateTerm (P : DataPath Y) (τ : ℝ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : IsSmoothField (0, fun y => -rateTerm (P.rate τ y) * x.2 y) :=
  ⟨contMDiff_const, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (P.contMDiff_rateTerm.comp (f := fun y => (τ, y)) (contMDiff_const.prodMk contMDiff_id)).neg
      hx.2⟩

variable (P : DataPath Y V)

/-- **Slowly moving frames** near one time hardly change the gradients there. -/
theorem exists_forall_fieldNorm_add_sub_le (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {τ}, ‖σ τ - t‖ ≤ ρ → ‖deriv σ τ‖ ≤ ρ → ∀ {x w}, IsSmoothField x →
      IsSmoothField w → P.IsNearForm (σ τ) ρ x w →
        fieldNorm (P.datum t).frame 0 (P.transfer (σ τ) t (P.slope (σ τ) x w) +
          (0, fun y => -rateTerm ((P.comp hσ).rate τ y) * x.2 y) -
            P.slope t (P.transfer (σ τ) t x) (P.form t, 0)) ≤
              ε * (1 + P.slopeNorm t (P.transfer (σ τ) t x) (P.form t, 0)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨L, hL0, hL⟩ := P.exists_sqrt_integral_le t
  obtain ⟨ρ₀, hρ₀, Z, hZ0, hZ⟩ := P.exists_norm_rateTerm_le t
  obtain ⟨ρ₁, hρ₁, h2⟩ := P.exists_forall_fieldNorm_sub_le t (half_pos hε)
  set ρ := min (min ρ₀ ρ₁) (ε / 2 / (Z * L + 1))
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, fun {σ} hσ {τ} h3 h4 {x w} hx hw h5 => ?_⟩
  set G := P.slope t (P.transfer (σ τ) t x) (P.form t, 0)
  set T := P.transfer (σ τ) t (P.slope (σ τ) x w)
  set R : MonopoleFloer.Field Y := (0, fun y => -rateTerm ((P.comp hσ).rate τ y) * x.2 y)
  set N := P.slopeNorm t (P.transfer (σ τ) t x) (P.form t, 0)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hG : IsSmoothField G :=
    P.isSmoothField_slope t (isSmoothField_transfer hx) (P.isSmoothField_form t)
  have hT : IsSmoothField T := isSmoothField_transfer (P.isSmoothField_slope _ hx hw)
  have h6 : fieldNorm (P.frame t) 0 (T - G) ≤ ε / 2 * (1 + N) := by
    refine h2 (σ τ) (h3.trans ((min_le_left _ _).trans (min_le_right _ _))) x w hx hw ?_
    exact h5.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      (by positivity))
  have h7 : fieldNorm (P.frame t) 0 R ≤ Z * ρ * (L * (1 + N)) := by
    have h8 : 0 ≤ Z * ρ := by positivity
    refine (fieldNorm_spinor _).trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left
      (hL _ (isSmoothField_transfer (P := P) (s := σ τ) (t := t) hx)) h8))
    rw [← Real.sqrt_sq h8, ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
    refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun y => by positivity)
      ((integrable_frameVolume (P.isLocalFrameOn t) (hx.2.continuous.norm.pow 2)).const_mul _)
        (.of_forall fun y => ?_))
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_neg _).trans_le ((hZ hσ (h3.trans ((min_le_left _ _).trans (min_le_left _ _))) y).trans
        (mul_le_mul_of_nonneg_left h4 hZ0))) (norm_nonneg _))) 2).trans_eq (mul_pow _ _ _)
  have h9 : ρ * (Z * L + 1) ≤ ε / 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h10 := fieldNorm_add_le (P.isLocalFrameOn t) 0 (x := T - G)
    ⟨hT.1.sub hG.1, hT.2.sub hG.2⟩ ((P.comp hσ).isSmoothField_rateTerm τ hx)
  have h11 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ 1 + N)
  have h12 := mul_nonneg hρ.le hN
  refine (congrArg (fieldNorm (P.frame t) 0) (add_sub_right_comm T R G)).trans_le ?_
  linarith

/-- **The functional of the time `t` hardly grows** along slowly moving cylinders near this time. -/
theorem exists_forall_hasDerivAt_le (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {p v}, (P.comp hσ).IsLineSolution p v → ∀ τ, ‖σ τ - t‖ ≤ ρ →
      ‖deriv σ τ‖ ≤ ρ →
      P.IsNearForm (σ τ) ρ ((P.comp hσ).slice v τ) (p τ ((P.comp hσ).slice v τ)) →
        ∃ c ≤ ε - P.slopeNorm t (P.transfer (σ τ) t ((P.comp hσ).slice v τ)) (P.form t, 0) ^ 2 / 8,
          HasDerivAt
            (fun τ => (P.datum t).functional (P.transfer (σ τ) t ((P.comp hσ).slice v τ))) c τ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set δ := min (1 / 64) (ε / 64)
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ, hρ, h2⟩ := P.exists_forall_fieldNorm_add_sub_le t (mul_pos two_pos hδ)
  refine ⟨ρ, hρ, fun {σ} hσ {p v} hv τ h3 h4 h5 => ?_⟩
  refine ⟨_, ?_, hasDerivAt_functional_transfer hσ hv t τ⟩
  set x := (P.comp hσ).slice v τ
  set G := P.slope t (P.transfer (σ τ) t x) (P.form t, 0)
  set T := P.transfer (σ τ) t (P.slope (σ τ) x (p τ x))
  set R : MonopoleFloer.Field Y := (0, fun y => -rateTerm ((P.comp hσ).rate τ y) * x.2 y)
  set N := P.slopeNorm t (P.transfer (σ τ) t x) (P.form t, 0)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hx : IsSmoothField x := hv.isSmoothField_slice τ
  have hw : IsSmoothField (p τ x) := hv.isSmoothField_perturbation τ
  have hG : IsSmoothField G :=
    P.isSmoothField_slope t (isSmoothField_transfer hx) (P.isSmoothField_form t)
  have hT : IsSmoothField T := isSmoothField_transfer (P.isSmoothField_slope _ hx hw)
  have hR : IsSmoothField R := (P.comp hσ).isSmoothField_rateTerm τ hx
  have hD : IsSmoothField (T + R - G) := ⟨(hT.1.add hR.1).sub hG.1, (hT.2.add hR.2).sub hG.2⟩
  have h10 := (abs_fieldInner_le (P.isLocalFrameOn t) hG hD).trans
    (mul_le_mul_of_nonneg_left (h2 hσ h3 h4 hx hw h5) hN)
  have h11 : N ^ 2 ≤ 4 * fieldInner (P.frame t) G G :=
    fieldNorm_zero_sq_le_fieldInner (P.isLocalFrameOn t) hG
  have h12 : δ ≤ 1 / 64 := min_le_left _ _
  have h13 : δ ≤ ε / 64 := min_le_right _ _
  have h14 := neg_abs_le (fieldInner (P.frame t) G (T + R - G))
  change -fieldInner (P.frame t) G (T + R) ≤ _
  rw [← add_sub_cancel G (T + R), fieldInner_add_right (P.isLocalFrameOn t) hG hG hD]
  change _ ≤ N * (2 * δ * (1 + N)) at h10
  nlinarith [sq_nonneg (N - 32 * δ), mul_le_mul_of_nonneg_right h12 (sq_nonneg N)]

end FurtherProofs.MonopoleKnot.DataPath
