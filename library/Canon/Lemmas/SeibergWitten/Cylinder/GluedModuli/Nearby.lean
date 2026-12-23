/-
Invertible linearisations near a configuration with a bounded inverse.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow

/-!
# Near a configuration with a bounded inverse

If the linearised operator at a configuration is bounded below and the value of a jet in `L⁴` is
bounded by its norm, then the operator stays without kernel in a ball of a radius which only
depends on the two constants, and the sign is constant there.  On long necks the constants do not
depend on the neck, so the monopoles near glued configurations have their signs.

## Main results

* `SeibergWitten.Cylinder.exists_injective_and_monopoleSign_eq_of_near`: the ball.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The multiplication by the value of a configuration, bounded by the embeddings in `L⁴`. -/
theorem norm_jetFieldMul_potentialField_le (hE : finrank ℝ E = 3)
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {S : ℝ} (hS0 : 0 ≤ S) {h : Configuration he} {J : ↥(frameSobolevJets V₈ he)}
    (hh : eLpNorm (fun y => (h.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖h‖))
    (hJ : eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖)) :
    ‖jetFieldMul hE he (potentialField he hu) (configurationFour hE he h) J‖ ≤
      exists_norm_potentialAt_le.choose * S ^ 2 * ‖h‖ * ‖J‖ := by
  obtain ⟨hK0, hK⟩ := exists_norm_potentialAt_le.choose_spec
  set K := exists_norm_potentialAt_le.choose
  set f : M → C₇ := fun y => (h.1 y).1
  set g : M → V₈ := fun y => (J.1 y).1
  have hfm : AEStronglyMeasurable f (frameVolume e) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h.1)
  have hgm : AEStronglyMeasurable g (frameVolume e) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J.1)
  set v := jetFieldMul hE he (potentialField he hu) (configurationFour hE he h) J
  have hpt : ∀ᵐ y ∂frameVolume e, ‖v y‖ ≤ K * ‖‖f y‖ * ‖g y‖‖ := by
    filter_upwards [coeFn_jetFieldMul hE he (potentialField he hu) (configurationFour hE he h) J,
      coeFn_jetValueFour hE he h] with y hy hhy
    rw [hy, show configurationFour hE he h y = (h.1 y).1 from hhy, norm_mul, norm_norm, norm_norm,
      ← mul_assoc]
    exact hK _ (norm_direction_le_one he u y) _ _
  have h4 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four
  have hfg : eLpNorm (fun y => ‖f y‖ * ‖g y‖) 2 (frameVolume e) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 4 (frameVolume e) * eLpNorm g 4 (frameVolume e) :=
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hfm hgm (fun a b => ‖a‖ * ‖b‖) 1
      (ae_of_all _ fun y => by simp)
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt 2).trans ?_
  refine (mul_le_mul' le_rfl (hfg.trans (mul_le_mul' (mul_le_mul' le_rfl hh) hJ))).trans
    (le_of_eq ?_)
  rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
  congr 1
  ring

/-- Near a configuration with an operator bounded below the operator has no kernel. -/
theorem injective_linearization_add (hE : finrank ℝ E = 3)
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c₀ S : ℝ} (hc₀ : 0 ≤ c₀) (hS0 : 0 ≤ S)
    (h4 : ∀ h : Configuration he,
      eLpNorm (fun y => (h.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖h‖))
    (h4' : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    {c h : Configuration he}
    (hb : ∀ J, ‖J‖ ≤ c₀ * ‖linearizationL hE he hu (configurationFour hE he c) J‖)
    (hsmall : c₀ * (exists_norm_potentialAt_le.choose * S ^ 2 * ‖h‖) ≤ 1 / 2) :
    Function.Injective (linearization he u (fun x => ((c + h : Configuration he).1 x).1.1)
      (fun x => ((c + h : Configuration he).1 x).1.2)) := by
  have hd : (configurationFour hE he (c + h) : M → C₇) =ᵐ[frameVolume e]
      fun x => (((c + h : Configuration he).1 x).1.1, ((c + h : Configuration he).1 x).1.2) :=
    coeFn_jetValueFour hE he (c + h)
  refine (injective_iff_map_eq_zero _).2 fun J hJ => ?_
  rw [← tripleGerm_linearizationL hE he hu _ hd J] at hJ
  have h0 := injective_tripleGerm _ (hJ.trans (map_zero _).symm)
  rw [map_add, linearizationL_eq_add hE he hu, map_add, ← add_assoc,
    ← linearizationL_eq_add hE he hu, _root_.add_apply] at h0
  have hle := hb J
  rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hle
  have h2 : c₀ * ‖jetFieldMul hE he (potentialField he hu) (configurationFour hE he h) J‖ ≤
      1 / 2 * ‖J‖ := by
    refine (mul_le_mul_of_nonneg_left
      (norm_jetFieldMul_potentialField_le hE hu hS0 (h4 h) (h4' J)) hc₀).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  exact norm_le_zero_iff.1 (by linarith)

/-- **The ball without kernel**: its radius depends only on the bound of the inverse and on that
of the embedding in `L⁴`, and the sign is constant on it. -/
theorem exists_injective_and_monopoleSign_eq_of_near (hE : finrank ℝ E = 3) {c₀ S : ℝ}
    (hc₀ : 0 ≤ c₀) (hS0 : 0 ≤ S) :
    ∃ δ > 0, ∀ (e : Fin 3 → (x : M) → TangentSpace I x) (he : IsLocalFrameOn I E ∞ e univ)
      (u : (x : M) → TangentSpace I x),
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) →
      (∀ h : Configuration he,
        eLpNorm (fun y => (h.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖h‖)) →
      (∀ J : ↥(frameSobolevJets V₈ he),
        eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖)) →
      ∀ c z : Configuration he,
        (∀ T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
          (∀ J, T J =ᵐ[frameVolume e] fun y => tripleEquiv
            (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (J.1 y))) →
          Function.Bijective T ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T J‖) →
        ‖z - c‖ ≤ δ →
        Function.Injective (linearization he u (fun x => (z.1 x).1.1) (fun x => (z.1 x).1.2)) ∧
          monopoleSign he u z = monopoleSign he u c := by
  set A := c₀ * (exists_norm_potentialAt_le.choose * S ^ 2)
  have hA : 0 ≤ A := mul_nonneg hc₀
    (mul_nonneg exists_norm_potentialAt_le.choose_spec.1 (sq_nonneg S))
  refine ⟨1 / (2 * (A + 1)), by positivity, fun e he u hu h4 h4' c z hinv hzc => ?_⟩
  obtain ⟨-, hb⟩ := hinv (linearizationL hE he hu (configurationFour hE he c)) fun J => by
    filter_upwards [coeFn_linearizationL hE he hu (configurationFour hE he c) J,
      coeFn_jetValueFour hE he c] with y h1 h2
    rw [h1, show configurationFour hE he c y = (c.1 y).1 from h2]
  have hker : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (linearization he u
      (fun x => ((c + s • (z - c) : Configuration he).1 x).1.1)
      (fun x => ((c + s • (z - c) : Configuration he).1 x).1.2)) := fun s hs => by
    refine injective_linearization_add hE hu hc₀ hS0 h4 h4' hb ?_
    have hn : ‖s • (z - c)‖ ≤ ‖z - c‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    calc c₀ * (exists_norm_potentialAt_le.choose * S ^ 2 * ‖s • (z - c)‖)
        = A * ‖s • (z - c)‖ := by ring
      _ ≤ A * (1 / (2 * (A + 1))) := mul_le_mul_of_nonneg_left (hn.trans hzc) hA
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
  constructor
  · simpa using hker 1 (right_mem_Icc.2 zero_le_one)
  · have h := monopoleSign_eq_of_continuousOn hE he hu
      (c := fun s : ℝ => c + s • (z - c))
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hker
    simpa using h.symm

end SeibergWitten.Cylinder
