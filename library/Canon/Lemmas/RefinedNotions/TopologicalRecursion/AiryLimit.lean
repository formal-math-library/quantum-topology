/-
The first correction of the series J^np near its base point.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.CubicLimit
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.InvolutionFixed
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.RootCoefficient
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.ShortPath
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.ThetaLimit

/-!
# The first correction near a simple ramification point

Near a simple ramification point `o` every spectral curve looks like that of the Airy function,
whose asymptotic series is a multiple of `exp (S₀ / ħ) (1 + 5 / 72 ħ / S₀ + …)`.  The series `J^np`
with the base point `o` has this first correction on every spectral curve, with `S₀` the integral of
`(v - v(o)) du`.

## Main result

* `RefinedNotions.TopologicalRecursion.tendsto_coeff_one_of_isRamifiedRoot`: the first coefficient of
  `J^np`, times this integral, tends to `5 / 72`.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin FurtherTheory MeasureTheory PowerSeries
open Supplements.RamifiedRoot
open scoped Topology Manifold ContDiff Real

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {x ℓ : X → ℂ} {S : SpectralCurve x ℓ A B}
  {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {σ : X → X} {γ : ℝ → X} {v z : ℝ → ℂ}

/-- Along the image of a path under the involution the form `du` changes its sign. -/
theorem formAlong_du_involution (S : SpectralCurve x ℓ A B) (hσ : IsInversion x ℓ σ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    formAlong S.du (σ ∘ γ) t = -formAlong S.du γ t := by
  have h3 : ∀ δ : ℝ → X, formAlong S.du δ t = formAlong (dlog x) δ t / (2 : ℕ) := fun δ =>
    div_mul_eq_mul_div _ _ _
  rw [h3, h3, formAlong_dlog_involution hσ hγ.continuous.continuousAt
    ((FurtherTheory.RiemannRelations.contDiffAt_chart hγ t).differentiableAt one_ne_zero), neg_div]

/-- **The integrals of `ω^0_3` and `ω^1_1`** over a short path and its image.  The first coefficient
of the series of integrals, times the integral of `(v - v(o)) du`, tends to `-5 / 36`, whatever the
weights of the cycles are, and it does not grow faster in them than an exponential function. -/
theorem tendsto_coeff_one_finitePartSeries (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0)
    (hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B i t ∉ S.ramification) (hσ : IsInversion x ℓ σ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hlog : IsLogBranch ℓ γ v)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    let P (s : ℝ) : ℂ := ∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t
    let F (s : ℝ) (q : Fin g → ℂ) : ℂ := P s * coeff 1 (finitePartSeries S (fun t => z (s * t))
      (Sum.elim (fun _ => 1) q) (Sum.elim ![fun t => γ (s * t), σ ∘ fun t => γ (s * t)] B))
    Tendsto P (𝓝[>] 0) (𝓝 0) ∧ (∀ q, Tendsto (fun s => F s q) (𝓝[>] 0) (𝓝 (-(5 / 36)))) ∧
      ∃ C : ℝ, ∀ᶠ s in 𝓝[>] 0, ∀ q, ‖F s q‖ ≤ C * Real.exp (2 * π * ∑ i, ‖q i‖) := by
  classical
  intro P F
  have hz1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t := by
    simpa only [one_mul] using hz2
  have hz3 : ∀ s ∈ Icc (0 : ℝ) 1, -1 * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du (σ ∘ γ) t := by
    intro s hs
    simp only [formAlong_du_involution S hσ hγ]
    rw [hz2 s hs, neg_one_mul, intervalIntegral.integral_neg]
  have hσγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ γ) :=
    ((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ
  have h0' : (σ ∘ γ) 0 ∈ S.ramification := (involution_mem_ramification hσ).2 h0
  have h1' : ∀ s ∈ Ioc (0 : ℝ) 1, (σ ∘ γ) s ∉ S.ramification := fun s hs h =>
    h1 s hs ((involution_mem_ramification hσ).1 h)
  have hne : (σ ∘ γ) 0 ≠ γ 0 := involution_ne_of_mem_ramification hσ h0
  choose! c hc using fun φ hφ =>
    exists_hasFinitePart_polarForm (S := S) (φ := φ) hφ hγ h0 h1 hz one_ne_zero hz1
  choose! c' hc' using fun φ hφ =>
    exists_hasFinitePart_polarForm (S := S) (φ := φ) hφ hσγ h0' h1' hz
      (neg_ne_zero.2 one_ne_zero) hz3
  obtain ⟨κ, hκ, hκ1⟩ := exists_form_one_one_eq hv
  have hq : ∀ a ∈ S.ramification, slopeProduct S a ≠ 0 := fun a ha =>
    mul_ne_zero (S.isDeckInvolution_conj a ha).2.2.2.2.2.2 (hv a ha)
  have hP' : ∀ s, ∫ t in (0 : ℝ)..s, ((-v) t - (-v) 0) * formAlong S.du (σ ∘ γ) t = P s := fun s =>
    intervalIntegral.integral_congr fun t _ => by
      simp only [formAlong_du_involution S hσ hγ, Pi.neg_apply]
      ring
  set J : (X → ℂ) → ℝ → ℂ := fun φ s => c φ - ∫ t in s..1, formAlong φ γ t with hJ
  set J' : (X → ℂ) → ℝ → ℂ := fun φ s => c' φ - ∫ t in s..1, formAlong φ (σ ∘ γ) t with hJ'
  obtain ⟨hP, h2, -, -, h3⟩ := tendsto_action_mul hγ h0 h1 hlog hc
  obtain ⟨-, h2', -, -, h3'⟩ := tendsto_action_mul hσγ h0' h1' (hlog.neg hσ) hc'
  have h4 := tendsto_action_mul_oneOne hγ h0 h1 hlog hc (hκ _ h0) (hq _ h0)
  have h4' := tendsto_action_mul_oneOne hσγ h0' h1' (hlog.neg hσ) hc' (hκ _ h0') (hq _ h0')
  simp only [hP'] at h2' h4'
  have hX : ∀ a ∈ S.ramification, Tendsto (fun s => P s * (J (polarForm S.bergman a 0) s +
      J' (polarForm S.bergman a 0) s) ^ 3) (𝓝[>] 0) (𝓝 ((if a = γ 0 then -(slopeProduct S a / 3)
        else 0) + if a = (σ ∘ γ) 0 then -(slopeProduct S a / 3) else 0)) := fun a ha => by
    have h5 : ∀ {f : ℝ → ℂ}, Tendsto f (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun s => P s * f s ^ 3) (𝓝[>] 0) (𝓝 0) := fun hf => by
      have := hP.mul (hf.pow 3)
      rwa [zero_mul] at this
    by_cases ha1 : a = γ 0
    · subst ha1
      rw [if_pos rfl, if_neg hne.symm, add_zero]
      exact tendsto_mul_add_pow_three h2 (h5 (h3' _ ha hne.symm 0))
    · rw [if_neg ha1, zero_add]
      simp only [add_comm (J _ _)]
      refine tendsto_mul_add_pow_three ?_ (h5 (h3 _ ha ha1 0))
      by_cases ha2 : a = (σ ∘ γ) 0
      · subst ha2
        rw [if_pos rfl]
        exact h2'
      · rw [if_neg ha2]
        exact h5 (h3' _ ha ha2 0)
  have hI := (h4.add h4').congr fun s => (mul_add (P s) _ _).symm
  have hL : (∑ a ∈ S.ramification, (slopeProduct S a)⁻¹ * ((if a = γ 0 then -(slopeProduct S a / 3)
      else 0) + if a = (σ ∘ γ) 0 then -(slopeProduct S a / 3) else 0)) / 6 +
        (-(1 / 72) + -(1 / 72)) = -(5 / 36) := by
    have h5 : ∀ b ∈ S.ramification, ∑ a ∈ S.ramification, (slopeProduct S a)⁻¹ *
        (if a = b then -(slopeProduct S a / 3) else 0) = -(1 / 3) := fun b hb => by
      rw [Finset.sum_eq_single b (fun a _ h => by simp [h]) fun h => (h hb).elim, if_pos rfl]
      have := hq b hb
      field_simp
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h5 _ h0, h5 _ h0']
    norm_num
  have hBc : ∀ i, ∀ φ ∈ polarForms S, IntervalIntegrable (formAlong φ (B i)) volume 0 1 := by
    rintro i _ ⟨b, hb, k, rfl⟩
    refine ContinuousOn.intervalIntegrable
      (continuousOn_formAlong (S.isMarking.contMDiff i).2 fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    exact analyticAt_polarForm S.isNormalised (ne_of_mem_of_not_mem hb (hB i t ht)).symm k
  have hF : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q, F s q = P s * ((∑ a ∈ S.ramification, (slopeProduct S a)⁻¹ *
      ((J (polarForm S.bergman a 0) s + J' (polarForm S.bergman a 0) s) +
        ∑ i, q i * integralAlong (polarForm S.bergman a 0) (B i)) ^ 3) / 6 +
      ((∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3, κ a k * J (polarForm S.bergman a k) s +
        ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3, κ a k * J' (polarForm S.bergman a k) s) +
        ∑ i, q i * ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3,
          κ a k * integralAlong (polarForm S.bergman a k) (B i))) := fun s hs q => by
    have hs0 : Tendsto (fun t => z (s * t)) (𝓝[>] 0) (𝓝[≠] 0) :=
      (hasFinitePart_comp_mul (hc _ ⟨_, h0, 0, rfl⟩) hs).1
    have h6 : ∀ t ∈ Ioc (0 : ℝ) 1, s * t ∈ Ioc (0 : ℝ) 1 := fun t ht =>
      ⟨mul_pos hs.1 ht.1, mul_le_one₀ hs.2 ht.1.le ht.2⟩
    have h7 := coeff_one_finitePartSeries_eq (S := S) hv hκ1 hs0 (Sum.elim (fun _ : Fin 2 => 1) q)
      (γ := Sum.elim ![fun t => γ (s * t), σ ∘ fun t => γ (s * t)] B)
      (J := Sum.elim ![fun φ => J φ s, fun φ => J' φ s] fun i φ => integralAlong φ (B i)) ?_ ?_
    · show P s * _ = _
      rw [h7]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, one_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · rintro (i | i) t ht
      · fin_cases i
        · exact h1 _ (h6 t ht)
        · exact h1' _ (h6 t ht)
      · exact hB i t ⟨ht.1.le, ht.2⟩
    · rintro (i | i) φ hφ
      · fin_cases i
        · have h8 := hasFinitePart_comp_mul (hc φ hφ) hs
          simp only [← formAlong_comp_mul] at h8
          exact h8
        · have h8 := hasFinitePart_comp_mul (hc' φ hφ) hs
          simp only [← formAlong_comp_mul] at h8
          exact h8
      · exact hasFinitePart_of_intervalIntegrable hs0 (hBc i φ hφ)
  have h5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  refine ⟨hP, fun q => ?_, ?_⟩
  · have h6 := tendsto_cubic S.ramification (k := fun a => (slopeProduct S a)⁻¹)
      (fun a i => integralAlong (polarForm S.bergman a 0) (B i))
      (fun i => ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3,
        κ a k * integralAlong (polarForm S.bergman a k) (B i)) hP hX hI q
    rw [hL] at h6
    refine h6.congr' ?_
    filter_upwards [h5] with s hs
    exact (hF s hs q).symm
  · obtain ⟨C, hC⟩ := exists_cubic_le S.ramification (fun a => (slopeProduct S a)⁻¹)
      (fun a i => integralAlong (polarForm S.bergman a 0) (B i))
      (fun i => ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3,
        κ a k * integralAlong (polarForm S.bergman a k) (B i)) hP hX hI
    refine ⟨C, ?_⟩
    filter_upwards [hC, h5] with s h6 hs q
    rw [hF s hs q]
    exact h6 q

variable {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
  {μ ν : Fin g → ℂ} {ħ : ℂ} {r : ℝ → ℂ} {T : ℝ → ℂ⟦X⟧}

/-- The first correction, for a path that is known to be smooth. -/
theorem tendsto_coeff_one_of_contMDiff (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0)
    (hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B i t ∉ S.ramification)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hlog : IsLogBranch ℓ γ v)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsRamifiedRoot S hη hσ vA vB μ ν (fun t => γ (s * t))
      (fun t => v (s * t)) (fun t => z (s * t)) ħ (r s) (T s)) :
    Tendsto (fun s => coeff 1 (T s) * ∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t) (𝓝[>] 0)
      (𝓝 (5 / 72)) := by
  obtain ⟨hP, hF, C, hC⟩ := tendsto_coeff_one_finitePartSeries hv hB hσ hγ h0 h1 hlog hz hz2
  set P : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t with hPdef
  set ζ := thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
    (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ
  set a : ℝ → Fin g → ℂ := fun s i => integralAlong (η i) (fun t => γ (s * t)) +
    integralAlong (η i) (σ ∘ fun t => γ (s * t)) with ha
  have hσγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ γ) :=
    ((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ
  have hI : ∀ {δ : ℝ → X}, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ → ∀ i,
      IntervalIntegrable (formAlong (η i) δ) volume 0 1 := fun hδ i =>
    (continuousOn_formAlong hδ fun t _ => hη.holomorphic i _).intervalIntegrable
  have ha0 : Tendsto (fun s => ζ + a s) (𝓝[>] 0) (𝓝 ζ) := by
    have h2 : Tendsto a (𝓝[>] 0) (𝓝 0) := tendsto_pi_nhds.2 fun i => by
      have h3 := (tendsto_integralAlong_comp_mul (hI hγ i)).add
        (tendsto_integralAlong_comp_mul (hI hσγ i))
      rwa [add_zero] at h3
    simpa using h2.const_add ζ
  have h2 := h.mono fun s hs => coeff_one_of_isRamifiedRoot hs (by rwa [mul_zero])
  obtain ⟨s₀, hs₀⟩ := h2.exists
  have h3 := tendsto_mean_thetaTerm (FurtherTheory.Marking.isSymm_and_posDef hη).2 μ ν ha0 hs₀.1 C
    hF hC
  have h4 := ((hP.mul_const ((∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν ζ p *
    coeff 1 (chainSeries S (fun i => p i + μ i) B)) /
      RiemannSurface.thetaWithCharacteristic τ μ ν ζ)).sub h3).div_const 2
  rw [zero_mul, show (0 - -(5 / 36)) / 2 = (5 / 72 : ℂ) by norm_num] at h4
  refine h4.congr' ?_
  filter_upwards [h2] with s hs
  have h5 : ∀ (θ f : (Fin g → ℤ) → ℂ), ∑' p, θ p * (P s * f p) = P s * ∑' p, θ p * f p :=
    fun θ f => by
      rw [← tsum_mul_left]
      exact tsum_congr fun p => by ring
  rw [h5, mul_div_assoc, ← mul_sub, ← hs.2.2]
  ring

/-- **The first correction near a simple ramification point.**  Let `γ` be a path from a
ramification point `o` and `T s` the series of `J^np` for its part up to the time `s`.  As `s` tends
to `0`, the coefficient of `ħ` in `T s`, times the integral of `(v - v(o)) du` over this part, tends
to `5 / 72`, as for the Airy function. -/
theorem tendsto_coeff_one_of_isRamifiedRoot (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0)
    (hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B i t ∉ S.ramification) (h0 : γ 0 ∈ S.ramification)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsRamifiedRoot S hη hσ vA vB μ ν (fun t => γ (s * t))
      (fun t => v (s * t)) (fun t => z (s * t)) ħ (r s) (T s)) :
    Tendsto (fun s => coeff 1 (T s) * ∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t) (𝓝[>] 0)
      (𝓝 (5 / 72)) := by
  obtain ⟨s₀, hs₀ : 0 < s₀, h'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  obtain ⟨_, hlog, _, hγ, h1, hz, hz2, _⟩ := h' (right_mem_Ioc.2 hs₀)
  have h2 := tendsto_coeff_one_of_contMDiff (γ := fun t => γ (s₀ * t)) (v := fun t => v (s₀ * t))
    (z := fun t => z (s₀ * t)) (hη := hη) (hσ := hσ) (vA := vA) (vB := vB) (μ := μ) (ν := ν)
    (ħ := ħ) (r := fun s => r (s₀ * s)) (T := fun s => T (s₀ * s)) hv hB (hγ.of_le (by simp))
    (by rwa [mul_zero]) h1 hlog hz hz2 (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have h3 := h' (show s₀ * s ∈ Ioc 0 s₀ from
        ⟨mul_pos hs₀ hs.1, mul_le_of_le_one_right hs₀.le hs.2⟩)
      simpa only [mem_ofPred_eq, mul_assoc] using h3)
  have h3 : Tendsto (fun s => s₀⁻¹ * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _
      (mul_zero s₀⁻¹)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos (inv_pos.2 hs₀) hs
  refine (h2.comp h3).congr fun s => ?_
  have h4 := intervalIntegral.smul_integral_comp_mul_left
    (f := fun t => (v t - v 0) * formAlong S.du γ t) (a := 0) (b := s₀⁻¹ * s) s₀
  rw [mul_zero, mul_inv_cancel_left₀ hs₀.ne', Complex.real_smul,
    ← intervalIntegral.integral_const_mul] at h4
  rw [Function.comp_apply, mul_inv_cancel_left₀ hs₀.ne', ← h4]
  refine congrArg (coeff 1 (T s) * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [formAlong_comp_mul, mul_zero]
  ring

end RefinedNotions.TopologicalRecursion

end
