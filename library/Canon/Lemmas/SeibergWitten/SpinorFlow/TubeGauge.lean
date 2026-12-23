/-
Gauge transformations of sections of a line bundle of spinors.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.TubeDegree

/-!
# Degrees of gauge transforms

A gauge transformation changes the degrees of all spinors without zeros by the same number.

## Main results

* `SeibergWitten.SpinorFlow.exists_forall_hasDegree_gauge`: this number.
* `SeibergWitten.SpinorFlow.exists_forall_hasTubeDegree_gauge`: the same for sections with zeros in
  tubes.
-/

open Complex EmbeddedContact Manifold Set
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {n v : Y → Fin 3 → ℝ} {g : Y → ℂ}

/-- A gauge transformation is the right multiplication by a function to the unit quaternions. -/
theorem mem_gaugeGroup_of_mem (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hg : g ∈ MonopoleFloer.gaugeGroup Y) :
    (fun y => ((g y).re : ℍ[ℝ]) - (g y).im • imQ (n y)) ∈ InstantonFloer.Closed.gaugeGroup Y := by
  refine ⟨?_, fun y => ?_⟩
  · have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).re := reCLM.contMDiff.comp hg.1
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).im := imCLM.contMDiff.comp hg.1
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (n y) := imQCLM.contMDiff.comp hn
    have h4 (r : ℝ) : (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := by ext <;> simp
    simp only [h4]
    exact (h1.smul contMDiff_const).sub (h2.smul h3)
  · have h1 := hn1 y
    have h2 : ‖g y‖ ^ 2 = 1 := by rw [hg.2, one_pow]
    rw [← normSq_eq_norm_sq, normSq_apply] at h2
    rw [dotProduct, Fin.sum_univ_three] at h1
    have h3 := normSq_scalar_of_unit (n := n y) (by linarith) (z := g y) (by linarith)
    rwa [Quaternion.normSq_eq_norm_mul_self, ← sq, pow_eq_one_iff_of_nonneg (norm_nonneg _)
      two_ne_zero] at h3

/-- Right multiplications that keep the two line bundles. -/
theorem imQ_mul_spinorSMul {v n : Fin 3 → ℝ} {a : ℍ[ℝ]} (z : ℂ) :
    (imQ v * a = a * imQ n → imQ v * spinorSMul n z a = spinorSMul n z a * imQ n) ∧
      (imQ v * a = -(a * imQ n) → imQ v * spinorSMul n z a = -(spinorSMul n z a * imQ n)) := by
  have h1 : ((z.re : ℍ[ℝ]) - z.im • imQ n) * imQ n = imQ n * ((z.re : ℍ[ℝ]) - z.im • imQ n) := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul]
  constructor <;> intro h
  · rw [spinorSMul, ← mul_assoc, h, mul_assoc, mul_assoc, h1]
  · rw [spinorSMul, ← mul_assoc, h, neg_mul, mul_assoc, mul_assoc, h1]

variable [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {ι : Type*} {T : ι → LinearTube e.toFun}

/-- Gauge transforms of sections over the tubes. -/
theorem IsTubeSection.gauge {β : Y → ℍ[ℝ]} (hβ : IsTubeSection e T v n β)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hg : g ∈ MonopoleFloer.gaugeGroup Y) :
    IsTubeSection e T v n fun y => spinorSMul (n y) (g y) (β y) := by
  have hq := mem_gaugeGroup_of_mem hn hn1 hg
  refine ⟨contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hβ.1 hq.1, fun i y hy =>
    ⟨mul_ne_zero (hβ.2 i y hy).1 fun h0 => ?_, (imQ_mul_spinorSMul _).2 (hβ.2 i y hy).2⟩⟩
  have h5 : ‖((g y).re : ℍ[ℝ]) - (g y).im • imQ (n y)‖ = 1 := hq.2 y
  rw [h0, norm_zero] at h5
  exact zero_ne_one h5

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Degrees of gauge transforms.** -/
theorem exists_forall_hasDegree_gauge (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hg : g ∈ MonopoleFloer.gaugeGroup Y) :
    ∃ c : ℝ, ∀ φ k, HasDegree e φ k →
      HasDegree e (fun y => spinorSMul (n y) (g y) (φ y)) (k + c) := by
  have hq := mem_gaugeGroup_of_mem hn hn1 hg
  refine ⟨InstantonFloer.Closed.gaugeDegree e fun y => ((g y).re : ℍ[ℝ]) - (g y).im • imQ (n y),
    fun φ k ⟨Φ, hΦ, h1, h2, h3, h4⟩ => ?_⟩
  refine ⟨fun t y => Φ t y * (((g y).re : ℍ[ℝ]) - (g y).im • imQ (n y)),
    hΦ.mul (hq.1.continuous.comp continuous_snd), fun y => congrArg (· * _) (h1 y),
    fun t ht y => mul_ne_zero (h2 t ht y) fun h0 => ?_, ?_, ?_⟩
  · have h5 : ‖((g y).re : ℍ[ℝ]) - (g y).im • imQ (n y)‖ = 1 := hq.2 y
    rw [h0, norm_zero] at h5
    exact zero_ne_one h5
  · exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h3 hq.1
  · rw [spinorDegree_mul e h3 (h2 0 (left_mem_Icc.2 zero_le_one)) hq, h4]

/-- **Degrees of gauge transforms** of sections with zeros in tubes. -/
theorem exists_forall_hasTubeDegree_gauge (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hg : g ∈ MonopoleFloer.gaugeGroup Y) :
    ∃ c : ℝ, (∀ φ k, HasDegree e φ k →
        HasDegree e (fun y => spinorSMul (n y) (g y) (φ y)) (k + c)) ∧
      ∀ (β A : Y → ℍ[ℝ]) (χ : ι → ℤ) k, HasTubeDegree e T v n β A χ k →
        HasTubeDegree e T v n (fun y => spinorSMul (n y) (g y) (β y))
          (fun y => spinorSMul (n y) (g y) (A y)) χ (k + c) := by
  have hq := mem_gaugeGroup_of_mem hn hn1 hg
  obtain ⟨c, hc⟩ := exists_forall_hasDegree_gauge (e := e) hn hn1 hg
  refine ⟨c, hc, fun β A χ k h => ⟨h.continuous.mul hq.1.continuous,
    fun y => (imQ_mul_spinorSMul _).1 (h.imQ_mul y), fun y hy => mul_ne_zero (h.ne_zero y hy)
      fun h0 => ?_, fun i => ?_, ?_⟩⟩
  · have h5 : ‖((g y).re : ℍ[ℝ]) - (g y).im • imQ (n y)‖ = 1 := hq.2 y
    rw [h0, norm_zero] at h5
    exact zero_ne_one h5
  · convert h.hasWinding i using 2 with t
    have h1 := hn1 (T i (t, ((T i).radius / 3 : ℝ)))
    have h2 : ‖g (T i (t, ((T i).radius / 3 : ℝ)))‖ ^ 2 = 1 := by rw [hg.2, one_pow]
    rw [← normSq_eq_norm_sq, normSq_apply] at h2
    rw [dotProduct, Fin.sum_univ_three] at h1
    have h3 : orbitSpinor 1 * spinorSMul (n (T i (t, ((T i).radius / 3 : ℝ))))
        (g (T i (t, ((T i).radius / 3 : ℝ)))) (β (T i (t, ((T i).radius / 3 : ℝ)))) =
          spinorSMul (n (T i (t, ((T i).radius / 3 : ℝ)))) (g (T i (t, ((T i).radius / 3 : ℝ))))
            (orbitSpinor 1 * β (T i (t, ((T i).radius / 3 : ℝ)))) := (mul_assoc _ _ _).symm
    rw [h3, spinorInner_spinorSMul_unit (by linarith) (by linarith)]
  · obtain ⟨E, hE, hEv, hET, hk⟩ := h.exists_hasDegree
    refine ⟨fun y => spinorSMul (n y) (g y) (E y), hE.mul hq.1.continuous,
      fun y => (imQ_mul_spinorSMul _).2 (hEv y), fun i p hp => congrArg (· * _) (hET i p hp), ?_⟩
    convert hc _ _ hk using 2 with y
    rw [SeibergWitten.spinorSMul_add]

end SeibergWitten.SpinorFlow
