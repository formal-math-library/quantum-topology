/-
Solutions of the Seiberg-Witten equations whose zeros have a limit, at all times.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.LineOver
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroLimit

/-!
# Solutions whose zeros have a limit, at all times

Let the perturbations of the Seiberg-Witten equations on the product of the line with a closed
three-manifold be large multiples of moving fields. Sequences of solutions whose zeros tend to those
of a section solve the equations for the length and the direction of the field, and off the zeros of
the section their spinors are nearly as long as those of the vacua.

## Main result

* `SeibergWitten.MovingPath.exists_isLineOver`: these solutions at all times.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.VortexSurface (HasZeroLimitOver)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- The length of a variation. -/
private theorem sum_sq_add_le {Y : Type*} (w : MonopoleFloer.Field Y) (y : Y) :
    ∑ k, w.1 y k ^ 2 + ‖w.2 y‖ ^ 2 ≤ 4 * ‖extendedSection (0, w) y‖ ^ 2 := by
  have h1 : extendedSection (0, w) y = WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w.1 y), w.2 y) :=
    congrArg (fun a => WithLp.toLp 2 (a, _)) (sub_zero _)
  have h2 : ‖imQ (w.1 y)‖ ^ 2 = ∑ i, w.1 y i ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
    simp [imQ]
  rw [h1, WithLp.prod_norm_sq_eq_of_L2]
  change _ ≤ 4 * (‖(1 / 2 : ℝ) • imQ (w.1 y)‖ ^ 2 + ‖w.2 y‖ ^ 2)
  rw [norm_smul, mul_pow, h2]
  norm_num
  nlinarith [sq_nonneg ‖w.2 y‖]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The energy of a trajectory over any interval, in the scale of the perturbation. -/
theorem integral_energy_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {E r : ℝ} (hr : 0 < r)
    (h : ∀ S : ℝ, ∫ t in (-S)..S, ∫ y,
      ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2 ∂frameVolume e ≤ E * r)
    (a b : ℝ) :
    ∫ t in a..b, ∫ y, (∑ k, deriv (fun s => (z s).1 y k) t ^ 2 +
      r * ‖deriv (fun s => (√r)⁻¹ • (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ 4 * E * r := by
  have := isFiniteMeasure_frameVolume he
  set g : ℝ → Y → ℝ := fun t y => ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2
  have hg : Continuous fun p : ℝ × Y => g p.1 p.2 :=
    (isSmoothFamily_extendedSection_iff (w := fun t => (0, timeDeriv 1 z t)).2
      ⟨contMDiff_const, isSmoothFamily_timeDeriv hz 1⟩).continuous.norm.pow 2
  have hI : Continuous fun t => 4 * ∫ y, g t y ∂frameVolume e := by
    have h1 := continuous_parametric_integral_of_continuous (μ := frameVolume e) (f := g) hg
      isCompact_univ
    simp only [Measure.restrict_univ] at h1
    exact continuous_const.mul h1
  have hI0 (t : ℝ) : 0 ≤ 4 * ∫ y, g t y ∂frameVolume e :=
    mul_nonneg (by norm_num) (integral_nonneg fun y => sq_nonneg _)
  have h1 (t : ℝ) : ∫ y, (∑ k, deriv (fun s => (z s).1 y k) t ^ 2 +
      r * ‖deriv (fun s => (√r)⁻¹ • (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤
        4 * ∫ y, g t y ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun y => by positivity)
      ((continuous_const.mul (hg.comp (by fun_prop : Continuous fun y => (t, y)))
        ).integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun y => ?_)
    refine le_trans (le_of_eq ?_) (sum_sq_add_le (timeDeriv 1 z t) y)
    have h2 := hasDerivAt_timeDeriv hz t y
    have h3 : deriv (fun s => (√r)⁻¹ • (z s).2 y) t = (√r)⁻¹ • (timeDeriv 1 z t).2 y :=
      (h2.2.const_smul (√r)⁻¹).deriv
    beta_reduce
    rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hr.le, mul_inv_cancel_left₀ hr.ne']
    simp only [(hasDerivAt_pi.1 h2.1 _).deriv]
  have h0 : 0 ≤ E * r := by simpa using h 0
  rcases le_total b a with hab | hab
  · rw [intervalIntegral.integral_symm]
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hab fun t _ =>
      integral_nonneg (μ := frameVolume e) (f := fun y => ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 +
        r * ‖deriv (fun s => (√r)⁻¹ • (z s).2 y) t‖ ^ 2) fun y => by positivity
    linarith
  have hS : Ioc a b ⊆ Ioc (-max |a| |b|) (max |a| |b|) := Ioc_subset_Ioc
    (neg_le_of_abs_le (le_max_left _ _)) ((le_abs_self b).trans (le_max_right _ _))
  have h2 := h (max |a| |b|)
  rw [intervalIntegral.integral_of_le (by linarith [abs_nonneg a, le_max_left |a| |b|])] at h2
  rw [intervalIntegral.integral_of_le hab]
  refine (integral_mono_of_nonneg (.of_forall fun t => integral_nonneg fun y => by positivity)
    hI.integrableOn_Ioc (.of_forall h1)).trans ((setIntegral_mono_set hI.integrableOn_Ioc
      (.of_forall hI0) hS.eventuallyLE).trans ?_)
  rw [integral_const_mul]
  linarith

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The defect of a trajectory, in the scale of the perturbation. -/
theorem mul_defect (l : ℝ → Y → ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ)
    (y : Y) : r * defect l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) t y =
      r * l t y - ‖(z t).2 y‖ ^ 2 := by
  change r * (l t y - ‖(√r)⁻¹ • (z t).2 y‖ ^ 2) = _
  rw [mul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hr.le,
    mul_inv_cancel_left₀ hr.ne']

/-- **Solutions whose zeros have a limit** solve the equations at all times, for the length and the
direction of the field. Off the zeros of `σ` they are nearly as long as the vacua. -/
theorem exists_isLineOver (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {c : ℝ} (hc : 0 < c) (M E : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ D : ℝ,
    ∀ {u : (y : Y) → TangentSpace (𝓡 3) y} {O U : Set Y} {r : ℕ → ℝ} {F : ℕ → ℝ → Y → Fin 3 → ℝ}
      {σ : ℝ → Y → ℍ[ℝ]} {ι : Type*} [Finite ι] {z : ι → ℕ → ℝ → MonopoleFloer.Field Y},
      U ∈ 𝓝ˢ O → Tendsto r atTop atTop → (∀ n, IsSmoothFunctionFamily (F n)) →
      (∀ n t, ∀ y ∈ O, derivSize e 3 (F n) t y ≤ M ∧ c ≤ √(F n t y ⬝ᵥ F n t y)) →
      (∀ j, HasZeroLimitOver he u U E r (fun n t y => r n • F n t y) σ (z j)) →
      ∀ᶠ n in atTop, ∃ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ), (∀ t y, l t y • v t y = F n t y) ∧
        (∀ t, ∀ y ∈ O, l t y = √(F n t y ⬝ᵥ F n t y) ∧ IsFieldAt e D l v t y) ∧ ∀ j,
          let z' (t : ℝ) : MonopoleFloer.Field Y := ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)
          IsLineOver he u O D (4 * E) l v (r n) z' ∧
            ∀ t, ∀ y ∈ O, δ ≤ ‖σ t y‖ → 4 * defect l z' t y ≤ l t y := by
  obtain ⟨D, hD⟩ := exists_isFieldAt he hc M
  refine ⟨D, fun {u O U r F σ ι} _ {z} hU hr hF hO hz => ?_⟩
  filter_upwards [hr.eventually_gt_atTop 0, eventually_all.2 fun j => (hz j).eventually_flow,
    eventually_all.2 fun j => (hz j).eventually_integral_le, eventually_all.2 fun j =>
      (hz j).eventually_isVacuumOff (min δ (c / 4)) (by positivity)] with n hr h1 h2 h3
  obtain ⟨l, v, h4, h5⟩ := hD (F n) (hF n)
  have h6 (t : ℝ) (y : Y) (hy : y ∈ O) := h5 t y (hO n t y hy).2
  refine ⟨l, v, fun t y => (h4 t y).2, fun t y hy => ⟨(h6 t y hy).1, (h6 t y hy).2 (hO n t y hy).1⟩,
    fun j => ⟨⟨?_, fun t y hy => (h6 t y hy).2 (hO n t y hy).1, fun t y hy => ?_, fun a b => ?_⟩,
      fun t y hy hσ => ?_⟩⟩
  · exact ⟨(h1 j).1.1, ((√(r n))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (h1 j).1.2⟩
  · refine isPathAt_of_eventually_timeDeriv_eq (w := fun t y => r n • F n t y) hr (h1 j).1
      ((continuousAt_snd.eventually_mem (mem_nhdsSet_iff_forall.1 hU y hy)).mono fun p hp =>
        (h1 j).2 p.1 p.2 hp) (.of_forall fun p => ?_)
    rw [mul_smul, (h4 _ _).2]
  · exact integral_energy_le he (h1 j).1 hr (h2 j) a b
  · have h7 := h3 j t y (subset_of_mem_nhdsSet hU hy) ((min_le_left _ _).trans hσ)
    have h8 : √((r n • F n t y) ⬝ᵥ (r n • F n t y)) = r n * l t y := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hr.le, (h6 t y hy).1]
    have h9 := (hO n t y hy).2
    rw [← (h6 t y hy).1] at h9
    have h10 : r n * defect l (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) t y ≤
        r n * (c / 4) := by
      rw [mul_defect l hr, sub_le_iff_le_add', mul_comm (r n) (c / 4)]
      exact (h8.symm.trans_le h7).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le) _)
    linarith [le_of_mul_le_mul_left h10 hr]

end SeibergWitten.MovingPath
