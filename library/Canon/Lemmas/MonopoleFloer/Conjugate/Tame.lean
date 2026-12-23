/-
Tame perturbations for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Norms

/-!
# Conjugate perturbations are tame

A perturbation of the Chern-Simons-Dirac functional that is conjugate to a tame one by a map to the
unit quaternions is tame.

## Main result

* `MonopoleFloer.AreConjugate.isTame`
-/

open Filter Manifold MeasureTheory Quaternion SeibergWitten Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace MonopoleFloer.AreConjugate

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : Y → ℍ[ℝ]}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y}
  (h : AreConjugate he g u u' q q')

include h

/-- The conjugate pairs of a Cauchy sequence are a Cauchy sequence. -/
private theorem tendsto_fieldNorm_sub {x : ℕ → Field Y} (hx : ∀ i, IsSmoothField (x i))
    (hc : Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x p.1 - x p.2)) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (conjugateField he u' (fun y => star (g y)) (x p.1) -
      conjugateField he u' (fun y => star (g y)) (x p.2))) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := exists_fieldNorm_conjugateVariation_le he h.symm.contMDiff 1
  have h2 := hc.const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero (fun p => Real.sqrt_nonneg _) (fun p => ?_) h2
  rw [conjugateField_sub]
  exact h1 _ (isSmoothField_sub (hx p.1) (hx p.2))

variable [T2Space Y]

/-- The covariant norms of the conjugate perturbation. -/
private theorem exists_covariantNormSq_le (hq : IsTame he u q) {c₀ : ℝ → Y → ℝ}
    {a₀ : ℝ → Y → Fin 3 → ℝ}
    (hc₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c₀ p.1 p.2)
    (ha₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a₀ p.1 p.2) :
    ∃ μ : ℝ → ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
      IsSmoothFamily z →
      √(MonopoleFloer.covariantNormSq he u' c (fun t => (z t).1) fun t => q' (z t)) ≤
        μ √(MonopoleFloer.covariantNormSq he u' c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) +
          functionNormSq e (c - c₀)) := by
  have hg' := h.symm.contMDiff
  have hθ : conjugationForm he u' (fun y => star (g y)) = -conjugationForm he u g :=
    funext (conjugationForm_star h.contMDiff h.normSq_eq_one h.imQ_direction)
  have ha := ha₀.add ((contMDiff_conjugationForm h.symm.contMDiff_direction hg').comp contMDiff_snd)
  obtain ⟨μ, hμ⟩ := hq.covariant_bound c₀
    (fun t => a₀ t + conjugationForm he u' fun y => star (g y)) hc₀ ha
  refine ⟨μ, fun c z hc hz => ?_⟩
  have hz' := hz.conjugateField h.symm.contMDiff_direction hg'
  have h1 := hμ c _ hc hz'
  rw [← h.covariantNormSq _ _ (IsSmoothMap.isSmoothFamily hq.smooth hz'),
    ← h.covariantNormSq _ _ (w := fun t => (_, _)) ⟨hz'.1.sub ha, hz'.2⟩] at h1
  have e1 (t : ℝ) : (conjugateField he u' (fun y => star (g y)) (z t)).1 +
      conjugationForm he u g = (z t).1 := by
    rw [conjugateField, hθ, neg_add_cancel_right]
  have e2 (t : ℝ) : a₀ t + conjugationForm he u' (fun y => star (g y)) + conjugationForm he u g =
      a₀ t := by
    rw [hθ, neg_add_cancel_right]
  have e3 (t : ℝ) : conjugateVariation g ((conjugateField he u' (fun y => star (g y)) (z t)).1 -
      (a₀ t + conjugationForm he u' fun y => star (g y)),
        (conjugateField he u' (fun y => star (g y)) (z t)).2) = ((z t).1 - a₀ t, (z t).2) := by
    refine Prod.ext (add_sub_add_right_eq_sub _ _ _) (funext fun y => ?_)
    simp only [conjugateVariation, conjugateField, mul_assoc, star_mul_self, h.normSq_eq_one,
      coe_one, mul_one]
  simp only [e1, e2, e3, ← h.apply_eq] at h1
  exact h1

/-- **Conjugate perturbations are tame.** -/
theorem isTame (hq : IsTame he u q) : IsTame he u' q' := by
  have hg := h.contMDiff
  have hg' := h.symm.contMDiff
  have hx' {x : Field Y} (hx : IsSmoothField x) :=
    hx.conjugateField h.symm.contMDiff_direction hg'
  have hN (k : ℕ) := exists_pathNormNat_conjugateVariation_le he hg k
  have hN' (k : ℕ) := exists_pathNormNat_conjugateVariation_le he hg' k
  have hp (k : ℕ) (z : ℝ → Field Y) : 0 ≤ pathNormNat e k z := Real.sqrt_nonneg _
  obtain ⟨C₀, hC₀, h0⟩ := exists_fieldNorm_conjugateVariation_le he hg 0
  obtain ⟨C₁, hC₁, h1⟩ := exists_fieldNorm_conjugateVariation_le he hg' 1
  refine ⟨?_, fun n z hz => ?_, fun k hk m => h.extendsContinuously (fun _ => hp k) (fun _ => hN' k)
    (hN k) hq.smooth (hq.smooth_sobolev k hk m), fun k hk => h.extendsContinuously (fun _ => hp k)
      (fun _ => hN' k) (hN k) hq.smooth (hq.continuous_sobolev k hk), fun k hk j hj m => ?_,
    fun k hk j hj m => ?_, ?_, fun c₀ a₀ hc₀ ha₀ => h.exists_covariantNormSq_le hq hc₀ ha₀,
    fun x hx hc => ?_, fun x hx => ?_, fun x hx hc ε hε => ?_⟩
  · obtain ⟨f, hf, hfd⟩ := hq.exists_gradient
    refine ⟨fun x => f (conjugateField he u' (fun y => star (g y)) x), fun γ hγ x hx => ?_,
      fun x w hx hw => ?_⟩
    · beta_reduce
      rw [conjugateField_gaugeField h.symm.normSq_eq_one h.symm.imQ_direction]
      exact hf γ hγ _ (hx' hx)
    · have h2 := fieldInner_conjugateVariation (e := e) h.symm.normSq_eq_one (q' x) w
      rw [h.apply_eq, conjugateVariation_star h.normSq_eq_one] at h2
      simp only [conjugateField_add_smul]
      rw [h.apply_eq, ← h2]
      exact hfd _ _ (hx' hx) (isSmoothField_conjugateVariation hg' hw)
  · simp only [h.apply_eq]
    exact (hq.smooth n _ (hz.conjugateField h.symm.contMDiff_direction hg')).conjugateVariation hg
  · refine h.extendsContinuously (fun i => ?_) (fun i => ?_) (hN j) hq.smooth
      (hq.derivative_sobolev k hk j hj m)
    · exact Fin.cases (hp j) (fun _ => hp k) i
    · exact Fin.cases (hN' j) (fun _ => hN' k) i
  · refine h.extendsContinuously (fun i => ?_) (fun i => ?_)
      (exists_dualPathNorm_conjugateVariation_le he hg h.normSq_eq_one j) hq.smooth
        (hq.derivative_sobolev_dual k hk j hj m)
    · exact Fin.cases (dualPathNorm_nonneg j) (fun _ => hp k) i
    · exact Fin.cases (exists_dualPathNorm_conjugateVariation_le he hg' h.symm.normSq_eq_one j)
        (fun _ => hN' k) i
  · obtain ⟨C, hC⟩ := hq.linear_bound
    refine ⟨C₀ * C, fun x hx => ?_⟩
    have h2 := hC _ (hx' hx)
    simp only [conjugateField, norm_mul, norm_eq_one_of_normSq (h.symm.normSq_eq_one _), mul_one]
      at h2
    rw [h.apply_eq, mul_assoc]
    exact (h0 _ (isSmoothField_apply hq.smooth (hx' hx))).trans (mul_le_mul_of_nonneg_left h2 hC₀)
  · have h2 := (hq.continuous_slice _ (fun i => hx' (hx i))
      (h.tendsto_fieldNorm_sub hx hc)).const_mul C₀
    rw [mul_zero] at h2
    refine squeeze_zero (fun p => Real.sqrt_nonneg _) (fun p => ?_) h2
    rw [h.apply_eq, h.apply_eq, ← conjugateVariation_sub]
    exact h0 _ (isSmoothField_sub (isSmoothField_apply hq.smooth (hx' (hx _)))
      (isSmoothField_apply hq.smooth (hx' (hx _))))
  · obtain ⟨C, hC⟩ := hq.derivative_slice _ (hx' hx)
    refine ⟨C₀ * (|C| * C₁), fun w hw => ?_⟩
    have hw' := isSmoothField_conjugateVariation hg' hw
    rw [h.fieldDerivative_one, mul_assoc, mul_assoc]
    exact (h0 _ (isSmoothField_fieldDerivative hq.smooth (hx' hx) hw')).trans
      (mul_le_mul_of_nonneg_left ((hC _ hw').trans (mul_le_mul (le_abs_self C) (h1 w hw)
        (Real.sqrt_nonneg _) (abs_nonneg C))) hC₀)
  · filter_upwards [hq.derivative_slice_continuous _ (fun i => hx' (hx i))
      (h.tendsto_fieldNorm_sub hx hc) (ε / (C₀ * C₁ + 1)) (by positivity)] with p hp w hw
    have hw' := isSmoothField_conjugateVariation hg' hw
    rw [h.fieldDerivative_one, h.fieldDerivative_one, ← conjugateVariation_sub]
    refine (h0 _ (isSmoothField_sub (isSmoothField_fieldDerivative hq.smooth (hx' (hx _)) hw')
      (isSmoothField_fieldDerivative hq.smooth (hx' (hx _)) hw'))).trans
        ((mul_le_mul_of_nonneg_left ((hp _ hw').trans (mul_le_mul_of_nonneg_left (h1 w hw)
          (by positivity))) hC₀).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC₀ hC₁]

end MonopoleFloer.AreConjugate
