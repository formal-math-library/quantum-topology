/-
Exponentials of real functions of class `L²_2` as gauge transformations.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.SeibergWitten.GaugeGroup.Action

/-!
# Exponential gauge transformations

On a closed manifold with a frame the chain rule holds for `exp (i f)` with `f` of class `L²_1`:
the smooth case passes to the limit in mean, the exponential and its derivative being Lipschitz
and bounded.  In dimension three `exp (i f)` is then a gauge transformation of class `L²_2` for
`f` of that class, and it moves a gauge field by `2 df`.

## Main results

* `SeibergWitten.isWeakFrameDeriv_exp_mul_I`: the chain rule.
* `SeibergWitten.isGaugeTransformation_exp_mul_I`: the gauge transformation.
* `SeibergWitten.exists_gaugeEquivalent_exp_mul_I`: the configuration that it gives.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

/-- `exp (i t)` has norm one. -/
theorem norm_expI (t : ℝ) : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- `exp (i t)` is Lipschitz in `t`. -/
theorem norm_expI_sub_le (s t : ℝ) :
    ‖Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)‖ ≤ |s - t| := by
  have h : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I) =
      Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_expI, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)).trans_eq (Real.norm_eq_abs _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] in
/-- The derivative of `exp (i f)` for a smooth `f`. -/
theorem frameDeriv_expI {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (i : Fin 3) :
    frameDeriv e i (fun y => Complex.exp (f y * Complex.I)) x =
      frameDeriv e i f x • (Complex.I * Complex.exp (f x * Complex.I)) := by
  have hG : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.I * Complex.exp (f x * Complex.I)) (f x) := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := f x)).mul_const Complex.I).cexp
    simpa [mul_comm] using h
  have h := hG.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
  simp only [frameDeriv]
  show mfderiv I 𝓘(ℝ, ℂ) ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ f) x (e i x) = _
  rw [h.mfderiv]
  rfl

/-- **The chain rule for `exp (i f)`**, `f` with square integrable weak derivatives. -/
theorem isWeakFrameDeriv_exp_mul_I {f : M → ℝ} {g : Fin 3 → M → ℝ}
    (hf : MemLp f 2 (frameVolume e)) (hg : ∀ i, MemLp (g i) 2 (frameVolume e))
    (hfg : ∀ i, IsWeakFrameDeriv he i f (g i)) (i : Fin 3) :
    IsWeakFrameDeriv he i (fun x => Complex.exp (f x * Complex.I))
      (fun x => g i x • (Complex.I * Complex.exp (f x * Complex.I))) := by
  obtain ⟨w, hw, hw2, hdw⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto he hf hg hfg
  have := isLocallyFiniteMeasure_frameVolume he
  have hfin : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  set ν := frameVolume e
  have hc : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
  have hexp : ∀ n, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (w n x * Complex.I) := fun n =>
    (show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) from
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff (hw n)
  have hdwm : ∀ n, AEStronglyMeasurable (frameDeriv e i (w n)) ν := fun n =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw n)
      (by simp)).aestronglyMeasurable
  set F : ℕ → M → ℂ := fun n x => Complex.exp (w n x * Complex.I)
  set F' : M → ℂ := fun x => Complex.exp (f x * Complex.I)
  have hFm : ∀ n, AEStronglyMeasurable (F n) ν := fun n => (hexp n).continuous.aestronglyMeasurable
  have hF'm : AEStronglyMeasurable F' ν := hc.comp_aestronglyMeasurable hf.1
  have hF'i : Integrable F' ν :=
    Integrable.of_bound hF'm 1 (ae_of_all _ fun x => (norm_expI (f x)).le)
  have hw1 : Tendsto (fun n => eLpNorm (w n - f) 1 ν) atTop (𝓝 0) := by
    have hb : ∀ n, eLpNorm (w n - f) 1 ν ≤ eLpNorm (w n - f) 2 ν *
        ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := fun n =>
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        ((hw n).continuous.aestronglyMeasurable.sub hf.1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
    have hne : ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
    simpa using ENNReal.Tendsto.mul_const hw2 (Or.inr hne)
  have ht0 : Tendsto (fun n => eLpNorm (F n - F') 1 ν) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw1 (fun _ => zero_le)
      fun n => eLpNorm_mono fun x => ?_
    simpa [F, F'] using norm_expI_sub_le (w n x) (f x)
  set D : ℕ → M → ℂ := fun n x =>
    frameDeriv e i (w n) x • (Complex.I * Complex.exp (w n x * Complex.I))
  set D' : M → ℂ := fun x => g i x • (Complex.I * Complex.exp (f x * Complex.I))
  have hDm : ∀ n, AEStronglyMeasurable (D n) ν := fun n =>
    (hdwm n).smul ((hFm n).const_mul Complex.I)
  have hD'm : AEStronglyMeasurable D' ν := (hg i).1.smul (hF'm.const_mul Complex.I)
  have hD'i : Integrable D' ν :=
    ((hg i).integrable one_le_two).mono hD'm
      (ae_of_all _ fun x => by simp [D'])
  have ht1 : Tendsto (fun n => eLpNorm (D n - D') 1 ν) atTop (𝓝 0) := by
    set A : ℕ → M → ℝ := fun n x => ‖frameDeriv e i (w n) x - g i x‖
    set B : ℕ → M → ℝ := fun n x => |w n x - f x| * ‖g i x‖
    have hA : ∀ n, eLpNorm (A n) 1 ν ≤ eLpNorm (frameDeriv e i (w n) - g i) 2 ν *
        ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := fun n => by
      refine le_of_eq_of_le (eLpNorm_norm (frameDeriv e i (w n) - g i)) ?_
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two ((hdwm n).sub (hg i).1)
    have hB : ∀ n, eLpNorm (B n) 1 ν ≤ eLpNorm (w n - f) 2 ν * eLpNorm (g i) 2 ν := fun n => by
      have h : eLpNorm (fun x => (w n - f) x * g i x) 1 ν ≤
          1 * eLpNorm (w n - f) 2 ν * eLpNorm (g i) 2 ν :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
          ((hw n).continuous.aestronglyMeasurable.sub hf.1) (hg i).1 (fun a b => a * b) 1
          (ae_of_all _ fun x => by simp [nnnorm_mul])
      rw [one_mul] at h
      refine le_of_eq_of_le ?_ h
      refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
      simp [B]
    have hb : ∀ n, eLpNorm (D n - D') 1 ν ≤ eLpNorm (frameDeriv e i (w n) - g i) 2 ν *
          ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) +
        eLpNorm (w n - f) 2 ν * eLpNorm (g i) 2 ν := fun n => by
      refine le_trans ?_ (add_le_add (hA n) (hB n))
      refine le_trans ?_ (eLpNorm_add_le ((hdwm n).sub (hg i).1).norm
        (((hw n).continuous.aestronglyMeasurable.sub hf.1).norm.mul (hg i).1.norm) le_rfl)
      refine eLpNorm_mono fun x => ?_
      have e1 : D n x - D' x =
          (frameDeriv e i (w n) x - g i x) • (Complex.I * Complex.exp (w n x * Complex.I)) +
            g i x • (Complex.I * (Complex.exp (w n x * Complex.I) -
              Complex.exp (f x * Complex.I))) := by
        simp only [D, D', sub_smul, mul_sub, smul_sub]
        abel
      rw [Pi.sub_apply, e1]
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (le_abs_self _))
      · rw [norm_smul, norm_mul, norm_expI, Complex.norm_I, mul_one, mul_one]
      · rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
        exact (mul_le_mul_of_nonneg_left (norm_expI_sub_le _ _) (norm_nonneg _)).trans_eq
          (mul_comm _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
    have hne : ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
    simpa using (ENNReal.Tendsto.mul_const (hdw i) (Or.inr hne)).add
      (ENNReal.Tendsto.mul_const hw2 (Or.inr (hg i).eLpNorm_ne_top))
  intro φ hφ hφc
  have hDφ : Continuous fun x => frameDeriv e i φ x + frameDivergence he i x * φ x :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hφ
      (by simp)).add ((continuous_frameDivergence he i).mul hφ.continuous)
  obtain ⟨hI0, hL0⟩ := SobolevEmbedding.tendsto_integral_smul hDφ hFm hF'm hF'i ht0
  obtain ⟨hI1, hL1⟩ := SobolevEmbedding.tendsto_integral_smul hφ.continuous hDm hD'm hD'i ht1
  refine ⟨hI1, hI0, tendsto_nhds_unique hL1 (hL0.neg.congr fun n => ?_)⟩
  have h : frameDeriv e i (fun x => Complex.exp (w n x * Complex.I)) = D n :=
    funext fun x => frameDeriv_expI ((hw n).mdifferentiableAt (by simp)) i
  have h3 := (isWeakFrameDeriv_frameDeriv he i ((hexp n).of_le (by simp))).congr (ae_eq_refl _)
    (ae_of_all _ (congrFun h)) φ hφ hφc
  exact h3.2.2.symm

/-- **`exp (i f)` is a gauge transformation** for `f` of class `L²_2`. -/
theorem isGaugeTransformation_exp_mul_I (hE : finrank ℝ E = 3) {f : M → ℝ}
    (hf : MemFrameL2Sobolev he 2 f) :
    IsGaugeTransformation he fun x => Complex.exp (f x * Complex.I) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hfin : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨hf0, g, hg⟩ := hf
  choose hg0 g₂ hg₂ using fun i => (hg i).2
  set G : M → ℂ := fun x => Complex.I * Complex.exp (f x * Complex.I)
  have hGm : AEStronglyMeasurable G (frameVolume e) :=
    ((by fun_prop : Continuous fun t : ℝ => Complex.exp (t * Complex.I)).comp_aestronglyMeasurable
      hf0.1).const_mul _
  have hG1 : ∀ᵐ x ∂frameVolume e, ‖G x‖ ≤ 1 := ae_of_all _ fun x => by simp [G]
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hd : ∀ i, IsWeakFrameDeriv he i (fun x => Complex.exp (f x * Complex.I))
      (fun x => L (g i x) (G x)) :=
    isWeakFrameDeriv_exp_mul_I hf0 hg0 fun i => (hg i).1
  have hG2 : MemLp G 2 (frameVolume e) := MemLp.of_bound hGm 1 hG1
  have hdG : ∀ j, IsWeakFrameDeriv he j G (fun x => Complex.I * L (g j x) (G x)) := fun j =>
    (hd j).clm_comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)
  have hLG : ∀ {p : M → ℝ}, MemLp p 2 (frameVolume e) →
      MemLp (fun x => L (p x) (G x)) 2 (frameVolume e) := fun hp =>
    memLp_bilin_of_ae_norm_le L.flip hGm hG1 hp
  refine ⟨⟨MemLp.of_bound (((by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (t * Complex.I))).comp_aestronglyMeasurable hf0.1) 1
        (ae_of_all _ fun x => (norm_expI (f x)).le), fun i x => L (g i x) (G x),
      fun i => ⟨hd i, hLG (hg0 i), fun j x => L (g₂ i j x) (G x)
        + L (g i x) (Complex.I * L (g j x) (G x)), fun j => ⟨?_, ?_⟩⟩⟩,
    ae_of_all _ fun x => norm_expI (f x)⟩
  · exact SobolevEmbedding.isWeakFrameDeriv_bilin he L (hg0 i) (fun k => (hg₂ i k).2)
      (fun k => (hg₂ i k).1) hG2
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp_memLp' (hLG (hg0 j))) (hdG j)
  · have h4 : ∀ k, MemLp (g k) 4 (frameVolume e) := fun k =>
      memLp_four_of_memFrameL2Sobolev hE ⟨hg0 k, g₂ k, hg₂ k⟩
    exact (hLG (hg₂ i j).2).add (memLp_two_bilin_of_memLp_four L (h4 i)
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp_memLp'
        (memLp_bilin_of_ae_norm_le L.flip hGm hG1 (h4 j))))

/-- **The configuration given by `exp (i f)`**: the spinor is rotated by `exp (-i f)` and the
gauge field moves by `2 df`. -/
theorem exists_gaugeEquivalent_exp_mul_I (hE : finrank ℝ E = 3) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {f : M → ℝ} {g : Fin 3 → M → ℝ} (hf : MemFrameL2Sobolev he 2 f)
    (hg : ∀ i, IsWeakFrameDeriv he i f (g i) ∧ MemLp (g i) 2 (frameVolume e))
    (c : Configuration he) :
    ∃ c' : Configuration he, GaugeEquivalent he u c c' ∧
      ∀ᵐ x ∂frameVolume e,
        (c'.1 x).1.1 = spinorSMul (direction he u x) (Complex.exp (-(f x * Complex.I))) (c.1 x).1.1 ∧
        (c'.1 x).1.2 = (c.1 x).1.2 + (2 : ℝ) • fun i => g i x := by
  have hγ := isGaugeTransformation_exp_mul_I hE hf
  obtain ⟨c', hc'⟩ := exists_isGaugeImage hE hu hγ c
  refine ⟨c', ⟨_, hγ, hu, hc'⟩, ?_⟩
  obtain ⟨dγ, hdγ, h⟩ := hc'
  have hW : ∀ᵐ x ∂frameVolume e, ∀ i,
      dγ i x = g i x • (Complex.I * Complex.exp (f x * Complex.I)) :=
    ae_all_iff.2 fun i => (hdγ i).ae_eq
      (isWeakFrameDeriv_exp_mul_I hf.memLp (fun i => (hg i).2) (fun i => (hg i).1) i)
  filter_upwards [h, hW] with x hx hw
  refine ⟨?_, funext fun i => ?_⟩
  · rw [hx.1, Complex.exp_neg]
  · rw [hx.2 i, hw i, mul_smul_comm, ← mul_assoc, mul_comm _ Complex.I, mul_assoc,
      inv_mul_cancel₀ (Complex.exp_ne_zero _)]
    simp

end SeibergWitten
