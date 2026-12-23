/-
The part of a field in a tube along the zero modes of a vortex.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.SeibergWitten.PlaneVortex.ZeroModes
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff

/-!
# The projection to the zero modes

From a field in a linear tube we subtract a cut-off field of zero modes of a vortex, such that the
difference is orthogonal to the zero modes in every disc.

## Main result

* `SeibergWitten.VortexLine.LinearTube.exists_orthogonal`: the field of zero modes exists.
-/

open Complex MeasureTheory Metric SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {q α : ℂ → ℂ} {n : ℕ} (m : Module.Basis (Fin n) ℂ (zeroModes κ q α))

/-- Independent functions are independent on large discs. -/
private theorem exists_forall_sum_eq_zero : ∃ R : ℕ, ∀ s : Fin n → ℂ,
    (∀ z : ℂ, ‖z‖ ≤ R → ∑ k, s k • (m k).1 z = 0) → s = 0 := by
  let K : ℕ →o (Submodule ℂ (Fin n → ℂ))ᵒᵈ :=
    { toFun := fun R => OrderDual.toDual
        { carrier := {s | ∀ z : ℂ, ‖z‖ ≤ R → ∑ k, s k • (m k).1 z = 0}
          zero_mem' := fun z _ => by simp
          add_mem' := fun {s s'} hs hs' z hz => by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hs z hz, hs' z hz, add_zero]
          smul_mem' := fun c s hs z hz => by
            simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hs z hz, smul_zero] }
      monotone' := fun R R' h s hs z hz => hs z (hz.trans (by exact_mod_cast h)) }
  obtain ⟨R, hR⟩ := IsArtinian.monotone_stabilizes K
  refine ⟨R, fun s hs => ?_⟩
  have h1 (z : ℂ) : ∑ k, s k • (m k).1 z = 0 := by
    obtain ⟨R', h2⟩ := exists_nat_ge (max ‖z‖ R)
    have h3 : s ∈ OrderDual.ofDual (K R) := hs
    rw [hR R' (by exact_mod_cast (le_max_right _ _).trans h2)] at h3
    exact h3 z ((le_max_left _ _).trans h2)
  have h4 : ∑ k, s k • m k = 0 := Subtype.ext (funext fun z => by simpa using h1 z)
  exact funext (Fintype.linearIndependent_iff.1 m.linearIndependent s h4)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-- The zero modes in the tube are independent in square mean. -/
private theorem LinearTube.exists_gram_injective : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∀ s : Fin n → ℂ, (∀ j, ∫ z in closedBall 0 (2 * T.radius / 3), inner ℂ ((m j).1 (ρ * z))
      (T.cutoff (2 * z) • ∑ k, s k • (m k).1 (ρ * z)) = 0) → s = 0 := by
  have hr := T.radius_pos
  obtain ⟨R, hR⟩ := exists_forall_sum_eq_zero m
  refine ⟨(R + 1) / (T.radius / 6), by positivity, fun ρ hρ s hs => hR s fun z hz => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hm (k : Fin n) : Continuous fun z : ℂ => (m k).1 (ρ * z) :=
    (m k).2.1.continuous.comp (by fun_prop)
  set w : ℂ → EuclideanSpace ℂ (Fin 2) := fun z => ∑ k, s k • (m k).1 (ρ * z) with hw
  have hwc : Continuous w := continuous_finsetSum _ fun k _ => (hm k).const_smul (s k)
  have hcc : Continuous fun z : ℂ => T.cutoff (2 * z) :=
    T.contDiff_cutoff.continuous.comp (by fun_prop)
  have hc0 (z : ℂ) (hz : T.radius / 3 ≤ ‖z‖) : T.cutoff (2 * z) = 0 := T.cutoff_eq_zero (by
    rw [norm_mul, Complex.norm_ofNat]
    linarith)
  have h1 : ∫ z in closedBall 0 (2 * T.radius / 3),
      (inner ℂ (w z) (T.cutoff (2 * z) • w z) : ℂ) = 0 := by
    have h2 (z : ℂ) : (inner ℂ (w z) (T.cutoff (2 * z) • w z) : ℂ) = ∑ j, conj (s j) *
        inner ℂ ((m j).1 (ρ * z)) (T.cutoff (2 * z) • w z) := by
      simp only [← inner_smul_left, ← sum_inner, hw]
    have hs' : ∀ j, ∫ z in closedBall 0 (2 * T.radius / 3),
        inner ℂ ((m j).1 (ρ * z)) (T.cutoff (2 * z) • w z) = 0 := hs
    simp only [h2]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, hs', mul_zero, Finset.sum_const_zero]
    · exact fun j _ => (continuous_const.mul ((hm j).inner
        (hcc.smul hwc))).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  by_contra h
  have h3 : 0 < ∫ z : ℂ, T.cutoff (2 * z) * ‖w z‖ ^ 2 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (by fun_prop)
      (.intro (isCompact_closedBall 0 (T.radius / 3)) fun z hz => ?_)
      (fun z => mul_nonneg (T.cutoff_mem_Icc _).1 (sq_nonneg _)) (x := z / ρ) ?_
    · rw [hc0 z (by simpa using (not_le.1 fun h => hz (by simpa using h)).le), zero_mul]
    · have h4 : ‖(2 : ℂ) * (z / ρ)‖ ≤ T.radius / 3 := by
        rw [norm_mul, Complex.norm_ofNat, norm_div, norm_real, Real.norm_of_nonneg hρ0.le]
        rw [div_le_iff₀ (by positivity)] at hρ
        have h5 : ‖z‖ / ρ ≤ T.radius / 6 := by
          rw [div_le_iff₀ hρ0]
          linarith
        linarith
      have h5 : w (z / ρ) = ∑ k, s k • (m k).1 z := by
        simp only [hw, mul_div_cancel₀ _ (ofReal_ne_zero.2 hρ0.ne')]
      rw [T.cutoff_eq_one h4, one_mul, h5]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 (2 * T.radius / 3))
    fun z hz => by
      have h6 : 2 * T.radius / 3 < ‖z‖ := by simpa using hz
      rw [hc0 z (by linarith), zero_mul]] at h3
  have h6 (z : ℂ) : (inner ℂ (w z) (T.cutoff (2 * z) • w z) : ℂ) =
      (T.cutoff (2 * z) * ‖w z‖ ^ 2 : ℝ) := by
    rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [h6] at h1
  rw [integral_complex_ofReal] at h1
  exact h3.ne' (by exact_mod_cast h1)

/-- **The part of a field along the zero modes** in a tube. -/
theorem LinearTube.exists_orthogonal : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∀ f : ℝ × ℂ → EuclideanSpace ℂ (Fin 2), ContDiffOn ℝ ∞ f {p | ‖p.2‖ < T.radius} →
      (∀ t z, ‖z‖ < T.radius → f (t + T.period, z) = f (t, z)) →
      ∃ s : ℝ → Fin n → ℂ, ContDiff ℝ ∞ s ∧ (∀ t, s (t + T.period) = s t) ∧
        ∀ t j, ∫ z in ball 0 T.radius, inner ℂ ((m j).1 (ρ * z)) (T.cutoff z • (f (t, z) -
          (ρ * T.cutoff (2 * z)) • ∑ k, s t k • (m k).1 (ρ * z))) = 0 := by
  have hr := T.radius_pos
  obtain ⟨ρ₀, hρ₀, h⟩ := T.exists_gram_injective m
  refine ⟨ρ₀, hρ₀, fun ρ hρ f hf hfl => ?_⟩
  have hρ0 : 0 < ρ := hρ₀.trans_le hρ
  have hm (k : Fin n) : ContDiff ℝ ∞ fun z : ℂ => (m k).1 (ρ * z) :=
    (m k).2.1.comp (contDiff_const.mul contDiff_id)
  have hc : ContDiff ℝ ∞ fun z : ℂ => T.cutoff (2 * z) :=
    T.contDiff_cutoff.comp (contDiff_const.mul contDiff_id)
  set K : Set ℂ := closedBall 0 (2 * T.radius / 3)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKr : K ⊆ ball 0 T.radius := closedBall_subset_ball (by linarith)
  let G : Matrix (Fin n) (Fin n) ℂ := fun j k => ∫ z in K,
    inner ℂ ((m j).1 (ρ * z)) (T.cutoff (2 * z) • (m k).1 (ρ * z))
  have hG (s : Fin n → ℂ) (j : Fin n) : (G.mulVec s) j = ∫ z in K,
      inner ℂ ((m j).1 (ρ * z)) (T.cutoff (2 * z) • ∑ k, s k • (m k).1 (ρ * z)) := by
    have h1 (z : ℂ) :
        inner ℂ ((m j).1 (ρ * z)) (T.cutoff (2 * z) • ∑ k, s k • (m k).1 (ρ * z)) =
          ∑ k, inner ℂ ((m j).1 (ρ * z)) (T.cutoff (2 * z) • (m k).1 (ρ * z)) * s k := by
      rw [Finset.smul_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm, inner_smul_right, mul_comm]
    simp only [h1]
    rw [integral_finsetSum]
    · simp only [integral_mul_const]
      rfl
    · exact fun k _ => (((hm j).continuous.inner (hc.continuous.smul
        (hm k).continuous)).mul continuous_const).continuousOn.integrableOn_compact hK
  have hinj : Function.Injective G.mulVecLin := (injective_iff_map_eq_zero _).2 fun s hs =>
    h ρ hρ s fun j => (hG s j).symm.trans (congrFun hs j)
  let Φ : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  let b : ℝ → Fin n → ℂ := fun t j => ∫ z in K, T.cutoff z • inner ℂ ((m j).1 (ρ * z)) (f (t, z))
  have hb : ContDiff ℝ ∞ b := by
    refine contDiff_pi.2 fun j => contDiffOn_univ.1 ?_
    refine ParametricSetIntegral.contDiffOn_setIntegral (S := ball 0 T.radius) isOpen_univ
      isOpen_ball.uniqueDiffOn hK hKr T.contDiff_cutoff.continuous.continuousOn
      (f := fun p => inner ℂ ((m j).1 (ρ * p.2)) (f p)) ?_
    exact ((hm j).comp contDiff_snd).contDiffOn.inner ℂ (hf.mono fun p hp => by simpa using hp.2)
  refine ⟨fun t => (ρ : ℂ)⁻¹ • Φ.symm (b t), ?_, fun t => ?_, fun t j => ?_⟩
  · exact (((ρ : ℂ)⁻¹ • (Φ.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))).restrictScalars
      ℝ).contDiff.comp hb
  · have h1 : b (t + T.period) = b t := funext fun j =>
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz => by
        simp only [hfl t z (by simpa using hKr hz)]
    simp only [h1]
  · beta_reduce
    set s : Fin n → ℂ := (ρ : ℂ)⁻¹ • Φ.symm (b t) with hs
    have h1 : (ρ : ℂ) * (G.mulVec s) j = b t j := by
      have h2 : G.mulVec (Φ.symm (b t)) = b t := Φ.apply_symm_apply (b t)
      rw [hs, Matrix.mulVec_smul, h2, Pi.smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ (ofReal_ne_zero.2 hρ0.ne')]
    have h2 (z : ℂ) : T.cutoff z * T.cutoff (2 * z) = T.cutoff (2 * z) := by
      by_cases hz : ‖z‖ ≤ T.radius / 3
      · rw [T.cutoff_eq_one hz, one_mul]
      · rw [T.cutoff_eq_zero (z := 2 * z) (by rw [norm_mul, Complex.norm_ofNat]; linarith),
          mul_zero]
    have h3 (z : ℂ) : inner ℂ ((m j).1 (ρ * z)) (T.cutoff z • (f (t, z) -
        (ρ * T.cutoff (2 * z)) • ∑ k, s k • (m k).1 (ρ * z))) =
        T.cutoff z • inner ℂ ((m j).1 (ρ * z)) (f (t, z)) -
          (ρ : ℂ) * inner ℂ ((m j).1 (ρ * z)) (T.cutoff (2 * z) • ∑ k, s k • (m k).1 (ρ * z)) := by
      rw [smul_sub, smul_smul, mul_left_comm, h2, inner_sub_right, mul_smul]
      simp only [← Complex.coe_smul, inner_smul_right, smul_eq_mul]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hKr fun z hz => ?_]
    · simp only [h3]
      rw [integral_sub, integral_const_mul, ← hG, h1]
      · exact sub_self _
      · exact (T.contDiff_cutoff.continuous.continuousOn.smul
          ((hm j).continuous.continuousOn.inner (hf.continuousOn.comp (by fun_prop)
            fun z hz => by simpa using hKr hz))).integrableOn_compact hK
      · exact (continuous_const.mul ((hm j).continuous.inner (hc.continuous.smul
          (continuous_finsetSum _ fun k _ =>
            (hm k).continuous.const_smul (s k))))).continuousOn.integrableOn_compact hK
    · rw [T.cutoff_eq_zero, zero_smul, inner_zero_right]
      simpa using (not_le.1 fun h => hz.2 (by simpa [K] using h)).le

end SeibergWitten.VortexLine
