/-
Gauge transformations of partition functions that are damped limits.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Damping

/-!
# Gauge invariance of damped limits

An imaginary translation of the face variables takes the damped integral of one shape to that of a
gauge equivalent one and displaces the damping.  In the limit the damping does not matter.

## Main results

* `StatementNotions.IsPartitionDistribution.smul_eq_smul`: `exp (πiℓ/(4ħ)) Z` is unchanged by based
  gauge transformations
-/

noncomputable section

open Complex Filter Finset MeasureTheory Topology
open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real SchwartzMap

namespace StatementNotions

/-- If a measure is invariant under the translations along `v`, the integral of a function that is
holomorphic along `v` in a strip does not change under the imaginary translation. -/
private theorem integral_eq_integral_of_strip {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    [SFinite μ] (v : ι → ℝ) (hv : ∀ r : ℝ, MeasurePreserving (fun x => x + r • v) μ μ)
    {F : ℂ → (ι → ℝ) → ℂ} {G : (ι → ℝ) → ℝ} (hG : Integrable G μ)
    (hF : ∀ (z : ℂ) (r : ℝ) (x : ι → ℝ), F (z + r) x = F z (x + r • v))
    (hc : ∀ p : ℂ × (ι → ℝ), 0 ≤ p.1.im → p.1.im ≤ 1 →
      ContinuousAt (fun p : ℂ × (ι → ℝ) => F p.1 p.2) p)
    (hd : ∀ (x : ι → ℝ) (z : ℂ), 0 < z.im → z.im < 1 → DifferentiableAt ℂ (fun z => F z x) z)
    (hb : ∀ᵐ x ∂μ, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖F (τ * I) x‖ ≤ G x) :
    ∫ x, F 0 x ∂μ = ∫ x, F I x ∂μ := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  -- translations
  have tr : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : (ι → ℝ) → Y) (r : ℝ),
      Integrable f μ → ∫ x, f (x + r • v) ∂μ = ∫ x, f x ∂μ := by
    intro Y _ _ f r hf
    have h : ∫ y, f y ∂(Measure.map (fun x => x + r • v) μ) = ∫ x, f (x + r • v) ∂μ :=
      integral_map (hv r).measurable.aemeasurable
        (by rw [(hv r).map_eq]; exact hf.aestronglyMeasurable)
    rw [← h, (hv r).map_eq]
  have tri : ∀ (f : (ι → ℝ) → ℂ) (r : ℝ), Integrable f μ →
      Integrable (fun x => f (x + r • v)) μ := by
    intro f r hf
    have h : Integrable f (Measure.map (fun x => x + r • v) μ) := by rwa [(hv r).map_eq]
    exact (integrable_map_measure h.aestronglyMeasurable (hv r).measurable.aemeasurable).1 h
  -- the function on the segment from `0` to `I`, continued by constants
  obtain ⟨c, cc, c0, c1, ce⟩ : ∃ c : ℝ → ℝ, Continuous c ∧ (∀ τ, 0 ≤ c τ) ∧ (∀ τ, c τ ≤ 1) ∧
      ∀ τ, 0 ≤ τ → τ ≤ 1 → c τ = τ :=
    ⟨fun τ => max 0 (min 1 τ), continuous_const.max (continuous_const.min continuous_id),
      fun _ => le_max_left _ _, fun _ => max_le h01 (min_le_left _ _),
      fun τ h0 h1 => (congrArg (max (0 : ℝ)) (min_eq_right h1)).trans (max_eq_right h0)⟩
  have hK : Continuous fun p : (ι → ℝ) × ℝ => F ((c p.2 : ℂ) * I) p.1 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hf : Continuous fun p : (ι → ℝ) × ℝ => ((c p.2 : ℂ) * I, p.1) := by fun_prop
    exact (hc ((c p.2 : ℂ) * I, p.1) (by simpa using c0 p.2)
      (by simpa using c1 p.2)).comp_of_eq hf.continuousAt rfl
  have b0 : ∀ τ : ℝ, Continuous fun x => F ((c τ : ℂ) * I) x := fun τ =>
    hK.comp (by fun_prop : Continuous fun x : ι → ℝ => (x, τ))
  have bb : ∀ τ : ℝ, ∀ᵐ x ∂μ, ‖F ((c τ : ℂ) * I) x‖ ≤ G x := fun τ =>
    hb.mono fun x hx => hx _ (c0 τ) (c1 τ)
  have b1 : ∀ τ : ℝ, Integrable (fun x => F ((c τ : ℂ) * I) x) μ := fun τ =>
    hG.mono' (b0 τ).aestronglyMeasurable (bb τ)
  have b2 : Continuous fun τ : ℝ => ∫ x, ‖F ((c τ : ℂ) * I) x‖ ∂μ :=
    continuous_of_dominated (fun τ => (b0 τ).norm.aestronglyMeasurable)
      (fun τ => (bb τ).mono fun x hx => (norm_norm _).trans_le hx) hG
      (Eventually.of_forall fun x =>
        (hK.comp (by fun_prop : Continuous fun τ : ℝ => (x, τ))).norm)
  have hB : Integrable (fun p : (ι → ℝ) × ℝ => F ((c p.2 : ℂ) * I) p.1)
      (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (integrable_prod_iff' hK.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun τ => b1 τ, b2.integrableOn_Ioc⟩
  obtain ⟨H, hH'⟩ : ∃ H : (ι → ℝ) → ℂ, ∀ x, H x = ∫ τ in Set.Ioc (0 : ℝ) 1, F ((c τ : ℂ) * I) x :=
    ⟨fun x => ∫ τ in Set.Ioc (0 : ℝ) 1, F ((c τ : ℂ) * I) x, fun _ => rfl⟩
  have hHi : Integrable H μ :=
    hB.integral_prod_left.congr (Eventually.of_forall fun x => (hH' x).symm)
  have hH : ∀ x, ∫ τ in (0 : ℝ)..1, F ((τ : ℂ) * I) x = H x := fun x => by
    rw [hH' x, intervalIntegral.integral_of_le h01]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
      simp only [ce τ hτ.1.le hτ.2]
  -- the difference of the functions on the two sides of the strip
  have h0c : Continuous fun x => F 0 x := by
    have h := b0 0
    simpa only [ce 0 le_rfl h01, ofReal_zero, zero_mul] using h
  have h1c : Continuous fun x => F I x := by
    have h := b0 1
    simpa only [ce 1 h01 le_rfl, ofReal_one, one_mul] using h
  have hi0 : Integrable (fun x => F 0 x) μ := by
    have h := b1 0
    simpa only [ce 0 le_rfl h01, ofReal_zero, zero_mul] using h
  have hi1 : Integrable (fun x => F I x) μ := by
    have h := b1 1
    simpa only [ce 1 h01 le_rfl, ofReal_one, one_mul] using h
  obtain ⟨D, hD⟩ : ∃ D : (ι → ℝ) → ℂ, ∀ x, D x = F 0 x - F I x :=
    ⟨fun x => F 0 x - F I x, fun _ => rfl⟩
  have hDc : Continuous D := (h0c.sub h1c).congr fun x => (hD x).symm
  have hDi : Integrable D μ := (hi0.sub hi1).congr (Eventually.of_forall fun x => (hD x).symm)
  have e0 : ∀ (s : ℝ) (x : ι → ℝ), F (s : ℂ) x = F 0 (x + s • v) := fun s x => by
    have h := hF 0 s x
    rwa [zero_add] at h
  have e1 : ∀ (s : ℝ) (x : ι → ℝ), F ((s : ℂ) + I) x = F I (x + s • v) := fun s x => by
    have h := hF I s x
    rwa [add_comm I] at h
  have e2 : ∀ (τ : ℝ) (x : ι → ℝ),
      F (1 + (τ : ℂ) * I) x = F ((τ : ℂ) * I) (x + (1 : ℝ) • v) := fun τ x => by
    have h := hF ((τ : ℂ) * I) 1 x
    rwa [ofReal_one, add_comm _ (1 : ℂ)] at h
  -- Cauchy's theorem for a square
  have key : ∀ x, ∫ s in Set.Ioc (0 : ℝ) 1, D (x + s • v) =
      I * H x - I * H (x + (1 : ℝ) • v) := by
    intro x
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (fun z => F z x) 0 (1 + I)
      (fun z hz => by
        have h2 := (mem_reProdIm.1 hz).2
        simp only [zero_im, add_im, one_im, I_im, zero_add, Set.uIcc_of_le h01] at h2
        have hf : Continuous fun w : ℂ => (w, x) := by fun_prop
        have h3 : ContinuousAt (fun z => F z x) z :=
          (hc (z, x) h2.1 h2.2).comp_of_eq hf.continuousAt rfl
        exact h3.continuousWithinAt)
      (fun z hz => by
        have h2 := (mem_reProdIm.1 hz).2
        simp only [zero_im, add_im, one_im, I_im, zero_add, min_eq_left h01,
          max_eq_right h01] at h2
        exact (hd x z h2.1 h2.2).differentiableWithinAt)
    simp only [zero_re, zero_im, add_re, add_im, one_re, one_im, I_re, I_im, add_zero, zero_add,
      ofReal_zero, ofReal_one, zero_mul, one_mul, smul_eq_mul] at h
    simp only [e0, e1, e2, hH] at h
    have hl : Continuous fun s : ℝ => x + s • v := by fun_prop
    have i0 : IntervalIntegrable (fun s : ℝ => F 0 (x + s • v)) volume 0 1 :=
      Continuous.intervalIntegrable (h0c.comp hl) 0 1
    have i1 : IntervalIntegrable (fun s : ℝ => F I (x + s • v)) volume 0 1 :=
      Continuous.intervalIntegrable (h1c.comp hl) 0 1
    have hs : ∫ s in Set.Ioc (0 : ℝ) 1, D (x + s • v) =
        (∫ s in (0 : ℝ)..1, F 0 (x + s • v)) - ∫ s in (0 : ℝ)..1, F I (x + s • v) := by
      simp only [hD]
      rw [← intervalIntegral.integral_of_le h01]
      exact intervalIntegral.integral_sub i0 i1
    linear_combination hs + h
  have h1 : ∫ x, (∫ s in Set.Ioc (0 : ℝ) 1, D (x + s • v)) ∂μ = 0 := by
    simp only [key]
    rw [integral_sub (hHi.const_mul I) ((tri H 1 hHi).const_mul I), integral_const_mul,
      integral_const_mul, tr H 1 hHi, sub_self]
  have a1 : ∀ s : ℝ, Integrable (fun x => D (x + s • v)) μ := fun s => tri D s hDi
  have a2 : ∀ s : ℝ, ∫ x, ‖D (x + s • v)‖ ∂μ = ∫ x, ‖D x‖ ∂μ := fun s =>
    tr (fun x => ‖D x‖) s hDi.norm
  have hAc : Continuous (Function.uncurry fun (x : ι → ℝ) (s : ℝ) => D (x + s • v)) :=
    hDc.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hA : Integrable (Function.uncurry fun (x : ι → ℝ) (s : ℝ) => D (x + s • v))
      (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (integrable_prod_iff' hAc.aestronglyMeasurable).2 ⟨Eventually.of_forall fun s => a1 s,
      (integrable_const (∫ x, ‖D x‖ ∂μ)).congr (Eventually.of_forall fun s => (a2 s).symm)⟩
  have hone : ∀ k : ℂ, ∫ _s in Set.Ioc (0 : ℝ) 1, k = k := fun k => by
    rw [← intervalIntegral.integral_of_le h01, intervalIntegral.integral_const, sub_zero, one_smul]
  have a3 : ∀ s : ℝ, ∫ x, D (x + s • v) ∂μ = ∫ x, D x ∂μ := fun s => tr D s hDi
  have h2 : ∫ x, (∫ s in Set.Ioc (0 : ℝ) 1, D (x + s • v)) ∂μ = ∫ x, D x ∂μ := by
    rw [integral_integral_swap hA]
    simp only [a3]
    exact hone _
  have h3 : ∫ x, D x ∂μ = (∫ x, F 0 x ∂μ) - ∫ x, F I x ∂μ := by
    simp only [hD]
    exact integral_sub hi0 hi1
  exact sub_eq_zero.1 (h3.symm.trans (h2.symm.trans h1))

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- The modulus of a Gaussian at a complex point. -/
theorem norm_exp_neg_mul_sum_sq {ι : Type*} [Fintype ι] (ε τ : ℝ) (x δ : ι → ℝ) :
    ‖exp (-(ε : ℂ) * ∑ f, ((x f : ℂ) + τ * I * δ f) ^ 2)‖ =
      Real.exp (-ε * ∑ f, x f ^ 2) * Real.exp (ε * (τ ^ 2 * ∑ f, δ f ^ 2)) := by
  rw [norm_exp, ← Real.exp_add]
  congr 1
  have h : (∑ f, ((x f : ℂ) + τ * I * δ f) ^ 2).re = ∑ f, x f ^ 2 - τ ^ 2 * ∑ f, δ f ^ 2 := by
    rw [re_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun f _ => ?_
    simp only [pow_two, mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [← ofReal_neg, re_ofReal_mul, h]
  ring

/-- An imaginary translation of the face variables takes the damped integral of one shape to that
of a gauge equivalent one. -/
theorem integral_mul_gaussianDamping_eq {α β : X.Shape} {g : X.Edge → ℝ}
    (hang : ∀ t j, β.angle t j = α.angle t j + π * X.cyclicDiff t (X.pairSum g t) j)
    (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0)
    (hX : Function.Surjective X.faceForms) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hα : Integrable (fun x => α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x)
      X.constraintMeasure)
    (hβ : Integrable (fun x => β.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x)
      X.constraintMeasure) :
    ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure =
      exp (((π * Q ^ 2 / 4 * ∑ x : X.Tet × TuraevViro.TetEdge,
          g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π) : ℝ) : ℂ) * I) *
        ∫ x, β.integrand b x * φ (X.boundaryValues x) *
          exp (-(ε : ℂ) * ∑ f, ((x f : ℂ) + gaugeShift Q g f * I) ^ 2) ∂X.constraintMeasure := by
  obtain ⟨μ', hμ'⟩ := exists_isSliceMeasure hX
  have hμ := hμ'.eq_constraintMeasure hX
  have hsf : SFinite X.constraintMeasure := hμ.symm ▸ hμ'.sfinite
  have hae : ∀ᵐ x ∂X.constraintMeasure, X.faceForms x = 0 := hμ.symm ▸ hμ'.ae_eq_zero
  obtain ⟨C, hC⟩ := exists_norm_interWeight_le hQ hb α β
  set δ := gaugeShift Q g with hδ
  set K : ℝ := Real.exp (ε * ∑ f, δ f ^ 2)
  have h := integral_eq_integral_of_strip (μ := X.constraintMeasure) δ
    (fun r => measurePreserving_add_right_constraintMeasure hX
      (by rw [map_smul, hδ, faceForms_gaugeShift, smul_zero]))
    (F := fun z x => α.extIntegrand b Q δ z x * φ (X.boundaryValues x) *
      exp (-(ε : ℂ) * ∑ f, ((x f : ℂ) + z * δ f) ^ 2))
    (G := fun x => C * K * (‖α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x‖ +
      ‖β.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x‖))
    ((hα.norm.add hβ.norm).const_mul (C * K)) ?_ ?_ ?_ ?_
  · have h0 : ∀ x, α.extIntegrand b Q δ 0 x = α.integrand b x := fun x => by
      rw [← ofReal_zero, α.extIntegrand_ofReal hQ hb, zero_smul, add_zero]
    simp only [h0, zero_mul, add_zero] at h
    have e : ∀ x : X.Face → ℝ, ((gaussianDamping ε x : ℝ) : ℂ) =
        exp (-(ε : ℂ) * ∑ f, (x f : ℂ) ^ 2) := fun x => by
      simp [gaussianDamping]
    simp only [e]
    rw [h, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hδ, Shape.extIntegrand_I hang hQ hb hg hx]
    simp only [mul_comm I, mul_assoc]
  · intro z r x
    simp only [α.extIntegrand_add, hδ, boundaryValues_add_gaugeShift hg]
    congr 3
    refine sum_congr rfl fun f _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · intro p h0 h1
    refine ((continuousAt_extIntegrand hang hQ hb h0 h1).mul
      ((φ.continuous.comp (continuous_pi fun s =>
        (continuous_apply _).comp continuous_snd)).continuousAt)).mul ?_
    fun_prop
  · intro x z h0 h1
    first
      | exact ((differentiableAt_extIntegrand hang hQ hb x h0.le h1.le).mul
          (differentiableAt_const _)).mul (by fun_prop)
      | exact ((differentiableAt_extIntegrand hang hQ hb x h0 h1).mul
          (differentiableAt_const _)).mul (by fun_prop)
  · filter_upwards [hae] with x hx τ h0 h1
    have hK : Real.exp (ε * (τ ^ 2 * ∑ f, δ f ^ 2)) ≤ K := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hε)
      exact mul_le_of_le_one_left (sum_nonneg fun f _ => sq_nonneg _) (pow_le_one₀ h0 h1)
    have hd : ‖((gaussianDamping ε x : ℝ) : ℂ)‖ = Real.exp (-ε * ∑ f, x f ^ 2) := by
      rw [norm_real, gaussianDamping, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [norm_mul, hδ, Shape.extIntegrand_mul_I hang hQ hg τ hx, norm_exp_ofReal_mul_I,
      one_mul, hd]
    rw [norm_exp_neg_mul_sum_sq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hC τ h0 h1 x) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le) (by positivity)
      (mul_nonneg ((norm_nonneg _).trans (hC τ h0 h1 x)) (norm_nonneg _))).trans (le_of_eq ?_)
    ring

/-- **Gauge invariance**: `exp (πiℓ/(4ħ)) Z` is unchanged, `1/ħ` being `Q²`. -/
theorem IsPartitionDistribution.smul_eq_smul (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) {α β : X.Shape} {ℓ ℓ' : ℝ}
    {Z W : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} (hZ : IsPartitionDistribution b α Z)
    (hW : IsPartitionDistribution b β W) (h : α.IsBasedGaugeEquivalent β ℓ ℓ') :
    exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) • Z = exp (((π * Q ^ 2 / 4 * ℓ' : ℝ) : ℂ) * I) • W := by
  obtain ⟨g, hg, hang, hlev⟩ := h
  ext φ
  have key : Z φ = exp (((π * Q ^ 2 / 4 * ∑ x : X.Tet × TuraevViro.TetEdge,
      g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π) : ℝ) : ℂ) * I) * W φ := by
    have hP : ∀ ε > 0, ∀ k ∈ flatDirections X,
        (√(ε / π) • LinearMap.id : (X.Face → ℝ) →ₗ[ℝ] _) k = 0 → k = 0 := fun ε hε k _ hk =>
      (smul_eq_zero.1 hk).resolve_left (Real.sqrt_pos.2 (div_pos hε Real.pi_pos)).ne'
    have hs : Tendsto (fun ε : ℝ => √(ε / π)) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun ε : ℝ => √(ε / π) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hC := hW.tendsto hQ hb hX φ (l := 𝓝[>] 0) (eventually_mem_nhdsWithin.mono hP)
      (fun x => by simpa using hs.smul_const x) (d := fun ε => √(ε / π) • gaugeShift Q g)
      (by simpa using hs.smul_const (gaugeShift Q g))
    refine tendsto_nhds_unique (hZ.2 φ) ((hC.const_mul _).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint : ∀ γ : X.Shape, Integrable (fun x => γ.integrand b x * φ (X.boundaryValues x) *
        gaussianDamping ε x) X.constraintMeasure := fun γ => by
      simpa only [complexGaussian_smul_id (le_of_lt hε)] using
        integrable_mul_complexGaussian hQ hb hX γ φ (hP ε hε) 0
    rw [integral_mul_gaussianDamping_eq hang hQ hb hg hZ.1 φ (le_of_lt hε) (hint α) (hint β)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h : ((√(ε / π) : ℝ) : ℂ) ^ 2 = (ε / π : ℝ) := by
      rw [← ofReal_pow, Real.sq_sqrt (div_nonneg (le_of_lt hε) Real.pi_pos.le)]
    simp only [complexGaussian, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 2
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    trans -(π : ℂ) * ((√(ε / π) : ℝ) : ℂ) ^ 2 * ((x f : ℂ) + gaugeShift Q g f * I) ^ 2
    · push_cast
      ring
    · rw [h]
      push_cast
      field_simp
  simp only [smul_apply, smul_eq_mul]
  rw [key, ← mul_assoc, ← exp_add, hlev]
  congr 2
  push_cast
  ring

end StatementNotions
