/-
The forcing of solutions is small on short intervals of time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ConcentratedDeriv
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# No forcing concentrates at a time

The velocities `v n` of bounded energy may concentrate at finitely many points of a slice.  If
their fourth powers are bounded away from these points, then `w n = DG (v n)` has little mass on
short intervals of time, uniformly in `n`: the derivative of the gradient is small on forms
supported near finitely many points, and on the part away from them the length of the interval
gives the smallness.

## Main results

* `FarTopology.InstantonClosed.exists_forcing_window_le`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

omit [CompactSpace M] [T2Space M] in
/-- The slice integrals over a compact set of a continuous function are continuous in the time. -/
theorem continuous_setIntegral_slices (e : OrientedFrame o) {F : ℝ → M → ℝ}
    (hF : Continuous fun p : ℝ × M => F p.1 p.2) {K : Set M} (hK : IsCompact K) :
    Continuous fun t => ∫ x in K, F t x ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  exact continuous_parametric_integral_of_continuous hF hK

/-- **The forcing has little mass on short intervals of time**, uniformly in the sequence. -/
theorem exists_forcing_window_le (π : P.Element) {A v : ℕ → ℝ → Form M}
    (hA : ∀ n t, IsConnection (A n t)) (hv : ∀ n t, IsConnection (v n t))
    (hvc : ∀ n i, Continuous fun p : ℝ × M => v n p.1 i p.2)
    (hwc : ∀ n i, Continuous fun p : ℝ × M => P.gradientDeriv π (A n p.1) (v n p.1) i p.2)
    {S : Set M} (hS : S.Finite)
    {a t₀ b E : ℝ} (ht : t₀ ∈ Ioo a b)
    (hE : ∀ᶠ n in atTop,
      ∫ t in Icc a b, ∫ x, velocityDensity (v n t) x ∂Manifold.frameVolume e.toFun ≤ E)
    (hQ : ∀ U, IsOpen U → S ⊆ U → ∃ Q : ℝ, ∀ᶠ n in atTop, ∫ t in Icc a b,
      ∫ x in Uᶜ, velocityDensity (v n t) x ^ 2 ∂Manifold.frameVolume e.toFun ≤ Q)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ Icc a b ∧ ∀ᶠ n in atTop,
      ∫ t in Icc (t₀ - δ) (t₀ + δ), ∫ x, velocityDensity (P.gradientDeriv π (A n t) (v n t)) x
        ∂Manifold.frameVolume e.toFun ≤ η := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have : IsFiniteMeasure ν := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, hK0, hK⟩ := exists_l2_gradientDeriv_le P
  set κ := (K * P.norm π) ^ 2
  have hκ : 0 ≤ κ := sq_nonneg _
  set ε := η / (4 * (|E| + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨U, hUo, hSU, hU⟩ := exists_isOpen_l2_gradientDeriv_le P π hS (Real.sqrt_pos.2 hε)
  simp only [Real.sq_sqrt hε.le] at hU
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := (⊤ : ℕ∞))
    hS.isClosed (t := U) (by rwa [hUo.interior_eq])
  obtain ⟨W, hWo, hSW, hW⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hWc : IsCompact Wᶜ := hWo.isClosed_compl.isCompact
  obtain ⟨Q, hQ⟩ := hQ W hWo hSW
  -- the pieces of the velocity
  set p : ℕ → ℝ → Form M := fun n t i x => χ x • v n t i x with hp
  set q : ℕ → ℝ → Form M := fun n t i x => (1 - χ x) • v n t i x with hq
  have hpc : ∀ n t, IsConnection (p n t) := fun n t i =>
    ⟨χ.contMDiff.smul (hv n t i).1, fun x => by simp [hp, (hv n t i).2 x]⟩
  have hqc : ∀ n t, IsConnection (q n t) := fun n t i =>
    ⟨(contMDiff_const.sub χ.contMDiff).smul (hv n t i).1, fun x => by simp [hq, (hv n t i).2 x]⟩
  have hpq : ∀ n t, v n t = p n t + q n t := fun n t => funext fun i => funext fun x => by
    simp [hp, hq, sub_smul]
  have hdc : ∀ {f : M → ℝ}, Continuous f → Integrable f ν := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hden : ∀ {b : Form M}, IsConnection b → Continuous (velocityDensity b) := fun hb =>
    continuous_finsetSum _ fun i _ => (hb i).1.continuous.norm.pow 2
  have hden0 : ∀ (b : Form M) x, 0 ≤ velocityDensity b x := fun b x =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  set u : ℕ → ℝ → M → ℝ := fun n t x => velocityDensity (v n t) x with hu
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n =>
    continuous_finsetSum _ fun i _ => (hvc n i).norm.pow 2
  -- the inequality on a slice
  have hslice : ∀ r > 0, ∀ n t,
      ∫ x, velocityDensity (P.gradientDeriv π (A n t) (v n t)) x ∂ν ≤
        2 * ε * (∫ x, u n t x ∂ν) + 2 * κ * (r * (∫ x in Wᶜ, u n t x ^ 2 ∂ν) +
          ν.real univ / (4 * r)) := by
    intro r hr n t
    set G := fun b => P.gradientDeriv π (A n t) b
    have hG : ∀ {b : Form M}, IsConnection b → IsConnection (G b) := fun hb =>
      isConnection_gradientDeriv P π (hA n t) hb
    have hsplit : ∀ x, velocityDensity (G (v n t)) x ≤
        2 * velocityDensity (G (p n t)) x + 2 * velocityDensity (G (q n t)) x := fun x => by
      have he : G (v n t) = G (p n t) + G (q n t) := by
        simp only [G]; rw [hpq n t, gradientDeriv_add P π (hA n t) (hpc n t) (hqc n t)]
      simp only [velocityDensity, he, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [norm_add_le (G (p n t) i x) (G (q n t) i x),
          norm_nonneg (G (p n t) i x + G (q n t) i x),
          sq_nonneg (‖G (p n t) i x‖ - ‖G (q n t) i x‖)]
    refine (integral_mono (hdc (hden (hG (hv n t))))
      (((hdc (hden (hG (hpc n t)))).const_mul 2).add ((hdc (hden (hG (hqc n t)))).const_mul 2))
      hsplit).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add ((hdc (hden (hG (hpc n t)))).const_mul 2)
      ((hdc (hden (hG (hqc n t)))).const_mul 2), integral_const_mul, integral_const_mul, mul_assoc,
      mul_assoc 2 κ]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    · refine (hU _ _ (hA n t) (hpc n t) fun i x hx => by simp [hp, hχ0 x hx]).trans
        (mul_le_mul_of_nonneg_left (integral_mono (hdc (hden (hpc n t))) (hdc (hden (hv n t)))
          fun x => Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hε.le)
      simp only [hp, norm_smul, Real.norm_of_nonneg (hχI x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχI x).2
    · refine (hK π (A n t) (q n t) (hA n t) (hqc n t)).trans
        (mul_le_mul_of_nonneg_left ?_ hκ)
      change ∫ x, velocityDensity (q n t) x ∂ν ≤ _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Wᶜ) fun x hx => by
        simp [velocityDensity, hq, hW x (not_not.1 hx)]]
      have hbd : ∀ x ∈ Wᶜ, velocityDensity (q n t) x ≤ r * u n t x ^ 2 + (4 * r)⁻¹ := fun x _ => by
        have h1 : velocityDensity (q n t) x ≤ u n t x := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (by
            simp only [hq, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hχI x).2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχI x).1])) 2
        refine h1.trans ?_
        have h2 := sq_nonneg (2 * r * u n t x - 1)
        have h3 : r * u n t x ^ 2 + (4 * r)⁻¹ - u n t x = (2 * r * u n t x - 1) ^ 2 / (4 * r) := by
          field_simp; ring
        linarith [div_nonneg h2 (by positivity : (0 : ℝ) ≤ 4 * r)]
      have hi : IntegrableOn (fun x => r * u n t x ^ 2) Wᶜ ν :=
        (hdc (continuous_const.mul ((hden (hv n t)).pow 2))).integrableOn
      refine (setIntegral_mono_on (hdc (hden (hqc n t))).integrableOn (hi.add (integrable_const _))
        hWc.measurableSet hbd).trans ?_
      rw [Pi.add_def, integral_add hi (integrable_const _), integral_const_mul, setIntegral_const,
        smul_eq_mul, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (measureReal_mono (μ := ν) (subset_univ Wᶜ)) (by positivity : (0 : ℝ) ≤ 4 * r))
  -- the choice of the weight and of the interval
  obtain ⟨r, hr, hrQ⟩ : ∃ r > 0, 2 * κ * (r * |Q|) ≤ η / 4 :=
    ⟨η / (8 * (κ * |Q| + 1)), by positivity, by
      rw [show 2 * κ * (η / (8 * (κ * |Q| + 1)) * |Q|) =
        η / 4 * (κ * |Q| / (κ * |Q| + 1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith)
        (by positivity))⟩
  set c := 2 * κ * (ν.real univ / (4 * r))
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg zero_le_two hκ)
    (div_nonneg ENNReal.toReal_nonneg (by positivity))
  obtain ⟨δ, hδ, hδa, hδb, hδc⟩ : ∃ δ > 0, δ ≤ t₀ - a ∧ δ ≤ b - t₀ ∧ 2 * δ * c ≤ η / 4 :=
    ⟨min (min (t₀ - a) (b - t₀)) (η / (8 * (c + 1))),
      lt_min (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), by
        have h := mul_le_mul_of_nonneg_right
          (min_le_right (min (t₀ - a) (b - t₀)) (η / (8 * (c + 1)))) hc
        have h2 : η / (8 * (c + 1)) * c ≤ η / 8 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith⟩
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc a b :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨δ, hδ, hsub, ?_⟩
  filter_upwards [hE, hQ] with n hEn hQn
  have hwn : Continuous fun t => ∫ x, velocityDensity (P.gradientDeriv π (A n t) (v n t)) x ∂ν := by
    simpa using continuous_setIntegral_slices e
      (F := fun t x => velocityDensity (P.gradientDeriv π (A n t) (v n t)) x)
      (continuous_finsetSum _ fun i _ => (hwc n i).norm.pow 2) isCompact_univ
  have h1 : Continuous fun t => ∫ x, u n t x ∂ν := by
    simpa using continuous_setIntegral_slices e (huc n) isCompact_univ
  have h2 : Continuous fun t => ∫ x in Wᶜ, u n t x ^ 2 ∂ν :=
    continuous_setIntegral_slices e ((huc n).pow 2) hWc
  have i1 : IntegrableOn (fun t => 2 * ε * ∫ x, u n t x ∂ν) (Icc (t₀ - δ) (t₀ + δ)) :=
    (continuous_const.mul h1).continuousOn.integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun t => 2 * κ * (r * ∫ x in Wᶜ, u n t x ^ 2 ∂ν))
      (Icc (t₀ - δ) (t₀ + δ)) :=
    (continuous_const.mul (continuous_const.mul h2)).continuousOn.integrableOn_compact isCompact_Icc
  refine (setIntegral_mono_on (g := fun t => 2 * ε * (∫ x, u n t x ∂ν) +
      2 * κ * (r * ∫ x in Wᶜ, u n t x ^ 2 ∂ν) + c)
    (hwn.continuousOn.integrableOn_compact isCompact_Icc)
    ((i1.add i2).add continuous_const.continuousOn.integrableOn_Icc) measurableSet_Icc
    fun t _ => (hslice r hr n t).trans_eq (by ring)).trans ?_
  rw [integral_add, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  rotate_left
  · exact i1.add i2
  · exact continuous_const.continuousOn.integrableOn_Icc
  have hmono : ∀ {f : ℝ → ℝ}, Continuous f → (∀ t, 0 ≤ f t) →
      ∫ t in Icc (t₀ - δ) (t₀ + δ), f t ≤ ∫ t in Icc a b, f t := fun hf h0 =>
    setIntegral_mono_set (hf.continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ h0)
      hsub.eventuallyLE
  have e1 : 2 * ε * (∫ t in Icc (t₀ - δ) (t₀ + δ), ∫ x, u n t x ∂ν) ≤ η / 2 :=
    calc _ ≤ 2 * ε * (|E| + 1) := mul_le_mul_of_nonneg_left (((hmono h1 fun t =>
          integral_nonneg (hden0 _)).trans hEn).trans (by linarith [le_abs_self E])) (by positivity)
      _ = η / 2 := by simp only [ε]; field_simp; ring
  have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (((hmono h2 fun t => integral_nonneg fun x => sq_nonneg _).trans hQn).trans (le_abs_self Q))
    hr.le) (mul_nonneg zero_le_two hκ)
  calc _ ≤ η / 2 + η / 4 + η / 4 := add_le_add (add_le_add e1 (e2.trans hrQ))
        ((le_of_eq (by ring)).trans hδc)
    _ = η := by ring

end FarTopology.InstantonClosed
