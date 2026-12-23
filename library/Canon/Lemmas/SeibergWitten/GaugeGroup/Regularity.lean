/-
Gauge transformations with smooth logarithmic derivative are smooth.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.GaugeGroup.Group

/-!
# Regularity of gauge transformations

A map `γ` to the circle with weak derivatives `i h γ`, for smooth real functions `h`, solves a
system of Dirac type with smooth coefficients, once `ℂ` is read in the quaternions as the span of
`1` and one unit acting on the right.  So it is smooth up to a null set.

## Main results

* `SeibergWitten.isGaugeTransformation_of_smooth`: smooth maps to the circle are gauge
  transformations.
* `SeibergWitten.exists_smooth_gauge_representative`: the regularity.
-/

open MeasureTheory Set Quaternion Manifold Filter Manifold.FrameHodge
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- Smooth maps to the circle are gauge transformations. -/
theorem isGaugeTransformation_of_smooth (he : IsLocalFrameOn I E ∞ e univ) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (h1 : ∀ x, ‖γ x‖ = 1) : IsGaugeTransformation he γ :=
  ⟨memFrameL2Sobolev_of_contMDiff he 2 hγ, ae_of_all _ h1⟩

/-- The complex numbers as the span of `1` and the last unit. -/
def complexUnitSpan : ℂ →L[ℝ] ℍ[ℝ] :=
  Complex.reCLM.smulRight (1 : ℍ[ℝ]) + Complex.imCLM.smulRight (unit 2)

/-- The coordinates on `1` and the last unit, as a complex number. -/
def complexUnitCoord : ℍ[ℝ] →L[ℝ] ℂ :=
  reCoord.smulRight (1 : ℂ) + (imCoord 2).smulRight Complex.I

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A smooth function times a fixed operator is smooth. -/
theorem contMDiff_clm_smul_const {f : M → ℝ} (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) : ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun x => f x • L :=
  ((contDiff_clm_apply_iff.2 fun v =>
    (contDiff_id (𝕜 := ℝ) (E := ℝ)).smul_const (L v) : ContDiff ℝ ∞ fun t : ℝ => t • L)
    ).comp_contMDiff hf

theorem complexUnitCoord_span (z : ℂ) : complexUnitCoord (complexUnitSpan z) = z := by
  refine Complex.ext ?_ ?_ <;>
    simp [complexUnitCoord, complexUnitSpan, reCoord_apply, imCoord_apply, unit, imQ_re, imQ_imK]

theorem complexUnitSpan_mul (t : ℝ) (z : ℂ) :
    complexUnitSpan (Complex.I * t * z) = t • (complexUnitSpan z * unit 2) := by
  have hJ : unit 2 * unit 2 = -1 := by
    ext <;> simp [unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp [complexUnitSpan, add_mul, hJ]
  module

/-- **Smoothness.**  A gauge transformation with weak derivatives `i h γ`, `h` smooth, agrees
almost everywhere with a smooth map to the circle with those derivatives. -/
theorem exists_smooth_gauge_representative {γ : M → ℂ} (hγ : IsGaugeTransformation he γ)
    {h : Fin 3 → M → ℝ} (hh : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (h i))
    (hd : ∀ i, IsWeakFrameDeriv he i γ (fun x => Complex.I * h i x * γ x)) :
    ∃ γ₀ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ₀ ∧ (∀ x, ‖γ₀ x‖ = 1) ∧ γ =ᵐ[frameVolume e] γ₀ ∧
      ∀ i x, frameDeriv e i γ₀ x = Complex.I * h i x * γ₀ x := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hmem : MemLp γ 2 (frameVolume e) := hγ.1.memLp
  set f : M → ℍ[ℝ] := fun x => complexUnitSpan (γ x) with hf
  have hfm : MemLp f 2 (frameVolume e) := complexUnitSpan.comp_memLp' hmem
  have hfd : ∀ i, IsWeakFrameDeriv he i f (fun x => h i x • (f x * unit 2)) := fun i =>
    ((hd i).clm_comp complexUnitSpan).congr (ae_eq_refl _)
      (ae_of_all _ fun x => complexUnitSpan_mul (h i x) (γ x))
  set R : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (unit 2) with hR
  set Z : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun x => -∑ i, (h i x • (unitMul i).comp R +
    frameDivergence he i x • unitMul i) with hZdef
  have hZ : ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ Z :=
    (ContMDiff.sum fun i _ => (contMDiff_clm_smul_const ((unitMul i).comp R) (hh i)).add
      (contMDiff_clm_smul_const (unitMul i)
        (ContMDiff.sum fun j _ => contMDiff_structureFunction he j i j))).neg
  obtain ⟨q, hq, hfq⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he inner_unitMul
    unitMul_comp hZ hfm contMDiff_const (k := fun _ => (0 : ℍ[ℝ])) fun φ hφ _ => by
    set B : Fin 3 → ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ := fun i =>
      (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (unitMul i) with hB
    have hw : ∀ i, IsWeakFrameDeriv he i (fun x => B i (φ x) (f x))
        (fun x => B i (φ x) (h i x • (f x * unit 2)) + B i (frameDeriv e i φ x) (f x)) := fun i =>
      (hfd i).bilin_left (B i) hφ (hfm.locallyIntegrable one_le_two)
    have h1 : ∀ i, Integrable (fun x => B i (φ x) (h i x • (f x * unit 2)) +
          B i (frameDeriv e i φ x) (f x)) (frameVolume e) ∧
        Integrable (fun x => frameDivergence he i x * B i (φ x) (f x)) (frameVolume e) ∧
        ∫ x, (B i (φ x) (h i x • (f x * unit 2)) + B i (frameDeriv e i φ x) (f x))
          ∂frameVolume e = -∫ x, frameDivergence he i x * B i (φ x) (f x) ∂frameVolume e :=
      fun i => by
      have := hw i (fun _ => 1) contMDiff_const (HasCompactSupport.of_compactSpace _)
      have h0 : ∀ x, frameDeriv e i (fun _ : M => (1 : ℝ)) x = 0 := fun x => by
        simp [frameDeriv, mfderiv_const]
        rfl
      simpa [h0] using this
    have hsum : (fun x => ⟪f x, ∑ i, unitMul i (frameDeriv e i φ x)⟫ + ⟪Z x (f x), φ x⟫) =
        fun x => -∑ i, (B i (φ x) (h i x • (f x * unit 2)) + B i (frameDeriv e i φ x) (f x) +
          frameDivergence he i x * B i (φ x) (f x)) := by
      funext x
      simp only [hZdef, hB, hR, inner_sum, sum_inner, _root_.neg_apply, _root_.sum_apply,
        inner_neg_left, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
        ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left, map_smul,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := inner_unitMul i (f x) (frameDeriv e i φ x)
      have h3 := real_inner_comm (unitMul i (f x)) (frameDeriv e i φ x)
      rw [smul_eq_mul, real_inner_comm (φ x) (unitMul i (f x * unit 2)),
        real_inner_comm (φ x) (unitMul i (f x))]
      linarith
    simp only [inner_zero_left, integral_zero]
    rw [hsum, integral_neg, neg_eq_zero,
      integral_finsetSum _ fun i _ => (h1 i).1.fun_add (h1 i).2.1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_add (h1 i).1 (h1 i).2.1, (h1 i).2.2, neg_add_cancel]
  have hγ0 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => complexUnitCoord (q x) :=
    complexUnitCoord.contMDiff.comp hq
  have hae : γ =ᵐ[frameVolume e] fun x => complexUnitCoord (q x) :=
    hfq.mono fun x hx => by simp only [← hx, hf, complexUnitCoord_span]
  refine ⟨_, hγ0, ?_, hae, fun i => ?_⟩
  · refine congrFun ((hγ0.continuous.norm.ae_eq_iff_eq (frameVolume e) continuous_const).1 ?_)
    filter_upwards [hae, hγ.2] with x hx h1
    rw [← hx, h1]
  · refine congrFun (((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
      hγ0).continuous.ae_eq_iff_eq (frameVolume e) ?_).1 ?_)
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp (hh i).continuous)).mul
        hγ0.continuous
    · exact (isWeakFrameDeriv_frameDeriv he i (hγ0.of_le (by simp))).ae_eq
        ((hd i).congr hae (hae.mono fun x hx => by simp only [hx]))

end SeibergWitten
