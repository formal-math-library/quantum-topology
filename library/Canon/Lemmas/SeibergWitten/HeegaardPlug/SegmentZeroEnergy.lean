/-
The energy of the connection zero for a path of exact fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentMass
import Canon.Lemmas.SeibergWitten.LargeField.CurveTests
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueFamily

/-!
# The energy of the connection zero along a path

The curvature of the vacua of an exact field is singular at the zeros of the field. These move along
a path of fields, but the curvature is at most of the order of the inverse square of the field,
and the zeros are mild. So the energy of the connection zero is continuous.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildPath.exists_isZeroEnergy`: the energies.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_continuous_isZeroEnergy`: families of fields.
-/

open Manifold MeasureTheory Set
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.IsMildPath

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {G : ℝ → ExactField o} (hG : IsMildPath G)

include hG

omit [T2Space M] in
/-- The volumes of the frames have continuous positive densities. -/
theorem exists_density [MeasurableSpace M] [BorelSpace M] :
    ∃ (ρ : ℝ → M → ℝ) (κ R : ℝ), 0 < κ ∧ (Continuous fun p : ℝ × M => ρ p.1 p.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, |ρ s x| ≤ R) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ENNReal.ofReal κ • frameVolume (G 0).frame ≤ frameVolume (G s).frame) ∧
      ∀ (s : ℝ) (f : M → ℝ), ∫ x, f x ∂frameVolume (G s).frame =
        ∫ x, ρ s x * f x ∂frameVolume (G 0).frame := by
  have h1 : Continuous fun p : ℝ × M => frameRatio (G 0).isFrame (G p.1).frame p.2 :=
    (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (hG.isFrameFamily.frameMatrix (G 0).isFrame i j).continuous)).abs.inv₀ fun p =>
        abs_ne_zero.2 (isUnit_det_frameMatrix (G 0).isFrame (G p.1).isFrame p.2).ne_zero
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨κ, hκ, h2⟩ : ∃ κ > 0, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set M),
      κ ≤ frameRatio (G 0).isFrame (G p.1).frame p.2 := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (h1.inv₀ fun p =>
      (frameRatio_pos (G 0).isFrame (G p.1).isFrame p.2).ne').continuousOn
    refine ⟨(|C| + 1)⁻¹, by positivity, fun p hp => ?_⟩
    have h3 := frameRatio_pos (G 0).isFrame (G p.1).isFrame p.2
    refine inv_le_of_inv_le₀ h3 (((Real.le_norm_self _).trans (hC p hp)).trans ?_)
    linarith [le_abs_self C]
  refine ⟨fun s => frameRatio (G 0).isFrame (G s).frame, κ, R, hκ, h1,
    fun s hs x => hR (s, x) ⟨hs, trivial⟩, fun s hs => ?_, fun s f =>
      integral_frameVolume_eq_integral_frameRatio_smul (G 0).isFrame (G s).isFrame f⟩
  rw [frameVolume_eq_withDensity_frameRatio (G 0).isFrame (G s).isFrame, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (h2 (s, x) ⟨hs, trivial⟩))

/-- **The energy of the connection zero** is continuous along a path of fields. -/
theorem exists_isZeroEnergy {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) :
    ∃ b : ℝ → ℝ, ContinuousOn b (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsZeroEnergy n (b s) := by
  borelize M
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  have hE := hG.isFrameFamily
  have hd : IsSmoothFunctionFamily fun s =>
      direction (G s).isFrame fun y => (G s).vector (n y) y := by
    simpa only [hdir] using isSmoothFunctionFamily_const hn
  have hd1 (s : ℝ) (y : M) : direction (G s).isFrame (fun y => (G s).vector (n y) y) y ⬝ᵥ
      direction (G s).isFrame (fun y => (G s).vector (n y) y) y = 1 := by rw [hdir, hn1]
  have hv := hG.isSmoothFunctionFamily_field
  have hv0 (s : ℝ) := (G s).codifferential_eq_zero
  obtain ⟨W, τ, hW, h⟩ := exists_isVacuumData hE hd hd1 hv hv0
  obtain ⟨B, hB⟩ := hG.exists_integral_norm_le hn hn1 hW
  obtain ⟨C, p, hp, hC⟩ := hG.exists_volume_le
  obtain ⟨K, hK⟩ := exists_norm_mul_dotProduct_self_le hE hd hd1 hv hv0
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hl := hG.isSmoothFunctionFamily_form
  have hF := hE.starCurvature hd (a := 0) (isSmoothFunctionFamily_const contMDiff_const)
  refine ⟨fun s => VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
    (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) 0, continuousOn_const.mul ?_,
    fun s hs => ⟨W s, τ s, hW s, (hB s hs).1, rfl⟩⟩
  obtain ⟨ρ, κ, R, hκ, hρ, hR, hκ', hint⟩ := hG.exists_density
  have : IsFiniteMeasure (frameVolume (G 0).frame) := isFiniteMeasure_frameVolume (G 0).isFrame
  have hC' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) : (frameVolume (G 0).frame).real
      {x | √((G s).field x ⬝ᵥ (G s).field x) ≤ ε} ≤ κ⁻¹ * C * ε ^ p := by
    have := isFiniteMeasure_frameVolume (G s).isFrame
    have h1 := ENNReal.toReal_mono (by finiteness)
      (hκ' s hs {x | √((G s).field x ⬝ᵥ (G s).field x) ≤ ε})
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le] at h1
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hκ]
    exact h1.trans (hC s hs ε hε)
  have hdot : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 ⬝ᵥ p.2 :=
    continuous_fst.dotProduct continuous_snd
  have hvc := hv.continuous.dotProduct hv.continuous
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) hl.continuous.continuousOn
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (hF.continuous.norm.mul hvc).continuousOn
  refine (continuousOn_integral_of_rpow hp (w := fun s y => √((G s).field y ⬝ᵥ (G s).field y))
    (fun s => (hvc.comp (Continuous.prodMk_right s)).sqrt.measurable)
    (fun s y => Real.sqrt_nonneg _) hC' (K := R * (3 * |L| * (K + S))) (fun s hs => ?_)
    (fun s hs y => ?_) fun s hs => ?_).congr fun s _ => hint s _
  · refine (hρ.comp (Continuous.prodMk_right s)).aestronglyMeasurable.mul
      (hdot.comp_aestronglyMeasurable ((hl.contMDiff s).continuous.aestronglyMeasurable.prodMk
        (((hB s hs).1.aestronglyMeasurable.mono_ac
          (frameVolume_absolutelyContinuous_of_frames (G s).isFrame (G 0).isFrame)).sub
            (hF.contMDiff s).continuous.aestronglyMeasurable)))
  · have h0 : 0 ≤ (G s).field y ⬝ᵥ (G s).field y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1 := hK s hs _ _ (hW s) y
    have h2 := (le_abs_self _).trans (hS (s, y) ⟨hs, trivial⟩)
    have h3 := (hL (s, y) ⟨hs, trivial⟩).trans (le_abs_self L)
    rw [Real.sq_sqrt h0, abs_mul, mul_assoc]
    refine mul_le_mul (hR s hs y) ?_ (by positivity) ((abs_nonneg _).trans (hR s hs y))
    refine (mul_le_mul_of_nonneg_right (abs_dotProduct_le _ _) h0).trans ?_
    rw [← mul_assoc, mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_three)
      ((mul_le_mul_of_nonneg_right (norm_sub_le _ _) h0).trans ((add_mul _ _ _).trans_le
        (add_le_add h1 h2))) (mul_nonneg (norm_nonneg _) h0) (by positivity)
  · filter_upwards [ae_pos_of_rpow (by linarith) (hC' s hs)] with y hy
    have h1 := (h s y fun h0 => hy.ne' (by simp [h0])).2.1.continuousAt
    have h2 : ContinuousAt (fun t => (t, y)) s := by fun_prop
    exact ((hρ.continuousAt.comp h2).mul (hdot.continuousAt.comp₂
      (hl.continuous.continuousAt.comp h2) ((h1.comp (f := fun t => (t, y)) h2).sub
        (hF.continuous.continuousAt.comp h2)))).continuousWithinAt

omit hG

/-- **The energies of the connection zero** are continuous for families of fields. -/
theorem exists_continuous_isZeroEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : V → ExactField o} (hK : ∀ {γ : ℝ → V}, ContDiff ℝ ∞ γ → IsMildPath (K ∘ γ))
    {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) :
    ∃ b : V → ℝ, Continuous b ∧ ∀ p, (K p).IsZeroEnergy n (b p) := by
  have h (p : V) : ∃ b, (K p).IsZeroEnergy n b := by
    obtain ⟨b, -, hb⟩ := (hK (contDiff_const (c := p))).exists_isZeroEnergy hn hn1
    exact ⟨b 0, hb 0 ⟨le_rfl, zero_le_one⟩⟩
  choose b hb using h
  refine ⟨b, continuous_of_forall_contDiff fun γ hγ => ?_, hb⟩
  obtain ⟨β, hβ, hβ0⟩ := (hK hγ).exists_isZeroEnergy hn hn1
  exact hβ.congr fun t ht => (hb (γ t)).eq ((hK hγ).hasMildZeros t ht) hn
    (fun y h => by simpa [h] using hn1 y) (hβ0 t ht)

end SeibergWitten.HeegaardPlug.IsMildPath
