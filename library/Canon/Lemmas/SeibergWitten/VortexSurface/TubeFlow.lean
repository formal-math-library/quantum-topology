/-
The Reeb flow in a tube in which it is linear.
-/
import Canon.Lemmas.EmbeddedContact.ReebFlow
import Canon.Lemmas.SeibergWitten.VortexLine.OperatorBound
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# The Reeb flow in a linear tube

Let the Reeb field be the first field of the frame in a linear tube. Then the core of the tube is a
closed Reeb orbit, and the linearised flow along it is the flow of the linear equation of the tube.

## Main results

* `SeibergWitten.VortexLine.LinearTube.isReebOrbit`: the core is a closed orbit.
* `SeibergWitten.VortexLine.LinearTube.flowDifferential_eq`: the linearised flow.
-/

open Complex EmbeddedContact.Ends Manifold Manifold3 Set Topology
open SeibergWitten.VortexSurface (IsReebFrame)
open scoped ComplexConjugate ContDiff Manifold NNReal

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-! ### The linear equation -/

section Equation

variable {w w' : ℝ → ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ}

theorem exists_lipschitzWith :
    ∃ C : ℝ≥0, ∀ t, LipschitzWith C (flow (T.rotation t) (T.shear t)) := by
  have h1 : Function.Periodic (fun t => (T.rotation t, T.shear t)) T.period := fun t =>
    Prod.ext (T.rotation_add t) (T.shear_add t)
  obtain ⟨C, hC⟩ := (h1.isBounded_of_continuous T.period_pos.ne'
    (T.contDiff_rotation.continuous.prodMk T.contDiff_shear.continuous)).exists_norm_le
  refine ⟨(2 * C).toNNReal, fun t => LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  have h2 := hC _ (mem_range_self t)
  have h3 : flow (T.rotation t) (T.shear t) z - flow (T.rotation t) (T.shear t) w =
      flow (T.rotation t) (T.shear t) (z - w) := by
    simp only [flow, map_sub]
    ring
  rw [dist_eq_norm, dist_eq_norm, h3]
  exact (norm_flow_le ((norm_fst_le _).trans h2) ((norm_snd_le _).trans h2) le_rfl).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

variable {T}

/-- Two solutions that agree at one time are equal. -/
theorem eq_of_hasDerivAt (hw : ∀ t, HasDerivAt w (flow (T.rotation t) (T.shear t) (w t)) t)
    (hw' : ∀ t, HasDerivAt w' (flow (T.rotation t) (T.shear t) (w' t)) t) {t : ℝ}
    (h : w t = w' t) : w = w' := by
  obtain ⟨C, hC⟩ := T.exists_lipschitzWith
  exact ODE_solution_unique_univ (s := fun _ => univ) (fun t => (hC t).lipschitzOnWith)
    (fun t => ⟨hw t, trivial⟩) (fun t => ⟨hw' t, trivial⟩) h

variable (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t)
include hΦ

theorem continuous_flow : Continuous Φ :=
  continuous_clm_apply.2 fun z => continuous_iff_continuousAt.2 fun t => (hΦ t z).continuousAt

variable (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
include h0

theorem injective_flow (t : ℝ) : Function.Injective (Φ t) := fun z z' h => by
  simpa [h0] using congrFun (eq_of_hasDerivAt (hΦ · z) (hΦ · z') h) 0

/-- The flow after several periods. -/
theorem flow_add_mul (k : ℕ) (t : ℝ) (z : ℂ) :
    Φ (t + k * T.period) z = Φ t (Φ (k * T.period) z) := by
  refine congrFun (eq_of_hasDerivAt (w := fun t => Φ (t + k * T.period) z) (t := 0) (fun t => ?_)
    (hΦ · _) (by simp [h0])) t
  have h1 : Function.Periodic T.rotation T.period := T.rotation_add
  have h2 : Function.Periodic T.shear T.period := T.shear_add
  have h3 := (hΦ (t + k * T.period) z).comp_add_const t (k * T.period)
  rwa [h1.nat_mul k, h2.nat_mul k] at h3

end Equation

/-! ### The Reeb flow -/

variable {T} {w : ℝ → ℂ}

/-- The solutions of the linear equation are trajectories of the first field of the frame. -/
theorem hasMFDerivAt_solution {t : ℝ}
    (hw : HasDerivAt w (flow (T.rotation t) (T.shear t) (w t)) t) (ht : ‖w t‖ < T.radius) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => T (t, w t)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (e 0 (T (t, w t)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, w t) _ :=
    ((contMDiffAt (p := (t, w t)) ht).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (HasMFDerivAt.comp t h1
    ((hasDerivAt_id t).prodMk hw).hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
  refine Eq.trans (congrArg (modelDeriv T (t, w t)) (one_smul ℝ _)) ?_
  exact (T.mfderiv_line (t, w t) ht).trans (one_smul ℝ _).symm

variable [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- The core is a closed Reeb orbit if the Reeb field along it is the first field of the frame. -/
theorem isReebOrbit_of_forall (h : ∀ t, IsReebVector α (T (t, 0)) (e 0 (T (t, 0)))) :
    IsReebOrbit α (fun t => T (t, 0)) T.period := by
  have h0 (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
  have h1 (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => T (t, 0)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (e 0 (T (t, 0)))) :=
    hasMFDerivAt_solution (w := fun _ => 0) ((hasDerivAt_const t 0).congr_deriv (by simp [flow]))
      (h0 t)
  refine ⟨T.period_pos, ⟨fun t => (h1 t).mdifferentiableAt, fun t => ?_⟩, fun t => ?_,
    fun s hs t ht h => ?_⟩
  · exact Eq.mpr (congrArg (IsReebVector α (T (t, 0))) ((DFunLike.congr_fun (h1 t).mfderiv
      (1 : ℝ)).trans (one_smul ℝ (e 0 (T (t, 0)))))) (h t)
  · exact ((T.eq_iff (t, 0) (t + T.period, 0) (h0 _) (h0 _)).2 ⟨rfl, 1, by simp⟩).symm
  · obtain ⟨-, k, hk⟩ := (T.eq_iff (s, 0) (t, 0) (h0 _) (h0 _)).1 h
    have h2 := T.period_pos
    simp only at hk
    have h3 : (k : ℝ) < 1 := by nlinarith [hs.1, ht.2]
    have h4 : (-1 : ℝ) < k := by nlinarith [hs.2, ht.1]
    have h5 : k = 0 := by
      have h6 : k < 1 := by exact_mod_cast h3
      have h7 : -1 < k := by exact_mod_cast h4
      lia
    rw [hk, h5, Int.cast_zero, zero_mul, add_zero]

variable {o : Manifold.Orientation (𝓡 3) Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {φ : ℝ → Y → Y}

theorem field_apply (hα : IsReebFrame o he α v) {y : Y} (hy : v y = ![1, 0, 0]) :
    e 0 y = Reeb.field hα.isContactForm y :=
  Reeb.eq_field _ (by simpa [hy, Fin.sum_univ_three] using hα.isReebVector y)

variable (hα : IsReebFrame o he α v)
  (hv : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → v (T p) = ![1, 0, 0])
include hα hv

/-- The Reeb flow moves the points of a solution in the tube along it. -/
theorem flow_solution [T2Space Y] (hφ : IsReebFlow α φ)
    (hw : ∀ t, HasDerivAt w (flow (T.rotation t) (T.shear t) (w t)) t) {a b s t : ℝ}
    (h : ∀ t ∈ Ioo a b, ‖w t‖ < T.radius) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    φ (t - s) (T (s, w s)) = T (t, w t) := by
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (γ := fun t => φ (t - s) (T (s, w s))) (γ' := fun t => T (t, w t)) hs
    (Reeb.contMDiff_field hα.isContactForm hφ) ?_ (fun t ht => ?_) (by simp [hφ.2.1]) ht
  · exact (isMIntegralCurve_comp_sub.2
      (Reeb.isMIntegralCurve_field hα.isContactForm (hφ.2.2 _))).isMIntegralCurveOn _
  · rw [← field_apply hα (hv (t, w t) (h t ht))]
    exact (hasMFDerivAt_solution (hw t) (h t ht)).hasMFDerivWithinAt

/-- **The core is a closed Reeb orbit.** -/
theorem isReebOrbit : IsReebOrbit α (fun t => T (t, 0)) T.period :=
  isReebOrbit_of_forall fun t => by
    simpa [hv (t, 0) (by simpa using T.radius_pos), Fin.sum_univ_three]
      using hα.isReebVector (T (t, 0))

/-- **The linearised flow along the core** is the flow of the linear equation. -/
theorem flowDifferential_eq [T2Space Y] (hφ : IsReebFlow α φ) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t)
    (a t σ : ℝ) (z : ℂ) : flowDifferential φ t (T (a, 0)) (modelDeriv T (a, 0) (σ, Φ a z)) =
      modelDeriv T (a + t, 0) (σ, Φ (a + t) z) := by
  have h0 (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
  let c (b ε : ℝ) : ℝ × ℂ := (b + ε * σ, ε • Φ (b + ε * σ) z)
  have hc (b : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun ε => T (c b ε)) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (modelDeriv T (b, 0) (σ, Φ b z))) := by
    have h1 : c b 0 = (b, 0) := by simp [c]
    have h2 : HasDerivAt (fun ε : ℝ => b + ε * σ) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add b
    have h3 : HasDerivAt (c b) (σ, Φ b z) 0 := by
      refine h2.prodMk (((hasDerivAt_id (0 : ℝ)).smul
        ((hΦ _ z).scomp (0 : ℝ) h2)).congr_deriv ?_)
      simp
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (c b 0) (modelDeriv T (b, 0)) := by
      rw [h1]
      exact ((contMDiffAt (p := (b, 0)) (h0 b)).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (HasMFDerivAt.comp (0 : ℝ) h4 h3.hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    exact (congrArg (modelDeriv T (b, 0)) (one_smul ℝ _)).trans (one_smul ℝ _).symm
  have h1 : (fun ε => φ t (T (c a ε))) =ᶠ[𝓝 0] fun ε => T (c (a + t) ε) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (a - |t| - 1) (a + |t| + 1))
      ((continuous_flow hΦ).clm_apply (continuous_const (y := z))).continuousOn
    have h2 : ∀ᶠ ε : ℝ in 𝓝 0, |ε * σ| < 1 :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_lt_const one_pos
    have h3 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| * C < T.radius :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_lt_const T.radius_pos
    filter_upwards [h2, h3] with ε h4 h5
    obtain ⟨h6, h7⟩ := abs_lt.1 h4
    have h8 := flow_solution hα hv hφ (w := fun s => Φ s (ε • z)) (fun t => hΦ t _)
      (a := a - |t| - 1) (b := a + |t| + 1) (s := a + ε * σ) (t := a + t + ε * σ) (fun s hs => ?_)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    · rw [add_sub_add_right_eq_sub, add_sub_cancel_left] at h8
      simpa only [map_smul] using h8
    · rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hC s (Ioo_subset_Icc_self hs)) (abs_nonneg ε)).trans_lt h5
  have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (φ t) (T (c a 0)) (flowDifferential φ t (T (a, 0))) := by
    have h3 : c a 0 = (a, 0) := by simp [c]
    rw [h3]
    exact (EmbeddedContact.mdifferentiableAt_flow hφ t _).hasMFDerivAt
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique (HasMFDerivAt.comp (0 : ℝ) h2 (hc a))
    ((hc (a + t)).congr_of_eventuallyEq h1)) (1 : ℝ)
  have h4 : flowDifferential φ t (T (a, 0)) ((1 : ℝ) • modelDeriv T (a, 0) (σ, Φ a z)) =
    (1 : ℝ) • modelDeriv T (a + t, 0) (σ, Φ (a + t) z) := h3
  rwa [one_smul, one_smul] at h4

end SeibergWitten.VortexLine.LinearTube
