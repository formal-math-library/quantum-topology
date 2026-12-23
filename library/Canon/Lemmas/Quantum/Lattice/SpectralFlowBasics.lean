/-
Propagators of continuous generators and the derivative of a gapped spectral projection.
-/
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.SpectralProjection
import Canon.Lemmas.Quantum.Lattice.Weights
import Canon.Lemmas.LatticeDynamics.SpectralFlow

/-!
# First properties of the spectral flow

* `Quantum.SpectralFlow.exists_isPropagator`: a continuous path of self-adjoint generators has a
  unitary propagator from every time, and only one on `[0, 1]`.
* `Quantum.SpectralFlow.exists_isWeight_filter`: an even weight with a first moment and an
  integrable tail function exists.
* `Quantum.SpectralFlow.hasDerivWithinAt_spectralProjection`: the projection below a gap has the
  derivative `i [D, P]` for the generator `D` of the tail function of an even weight.
-/

open MeasureTheory Set
open scoped NNReal CStarAlgebra

namespace Quantum.SpectralFlow

open LatticeDynamics Quantum.Lattice

/-- A continuous path of self-adjoint generators has a unitary propagator from every time of
`[0, 1]`, and propagators from the same time agree on `[0, 1]`. -/
theorem exists_isPropagator {A : Type*} [CStarAlgebra A] {D : ℝ → A}
    (hc : ContinuousOn D (Icc 0 1)) (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D t))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ U : ℝ → A, IsPropagator D s U ∧ (∀ t, U t ∈ unitary A) ∧
      ∀ V, IsPropagator D s V → EqOn V U (Icc 0 1) := by
  set E : ℝ → A := fun t => D (clamp t) with hE
  have hEc : Continuous E := hc.comp_continuous continuous_clamp clamp_mem
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK' : ∀ t, ‖E t‖ ≤ (K.toNNReal : ℝ) := fun t =>
    (hK _ (clamp_mem t)).trans (Real.le_coe_toNNReal K)
  obtain ⟨U, hU1, hUu, hU, hUm, -⟩ := exists_propagator hEc (fun t => hsa _ (clamp_mem t)) hK'
  have hfield : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (-Complex.I) • (D t * x) = generatorField E t x :=
    fun t ht x => by
      rw [neg_I_smul_mul_eq_generatorField, generatorField, generatorField, hE]
      simp only [clamp_of_mem ht]
  refine ⟨U s, ⟨hs, fun t _ => hUu s t, hU1 s, fun t ht => by rw [hfield t ht]; exact (hU s t).hasDerivWithinAt⟩,
    hUu s, fun V hV t ht => ?_⟩
  have hW : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => U 0 r * V 0)
      (generatorField E r (U 0 r * V 0)) (Icc 0 1) r := fun r _ =>
    ((hU 0 r).mul_const (V 0)).hasDerivWithinAt.congr_deriv (generatorField_mul _ _ _ _)
  have heq := propagator_unique hK'
    (fun r hr => (hV.hasDerivWithinAt r hr).congr_deriv (hfield r hr _)) hW
    (by rw [hU1, one_mul])
  have h0 : V 0 = U s 0 := by
    have h : U 0 s * V 0 = 1 := (heq hs).symm.trans hV.apply_self
    calc V 0 = U s 0 * U 0 s * V 0 := by rw [hUm, hU1, one_mul]
      _ = U s 0 := by rw [mul_assoc, h, mul_one]
  rw [heq ht]
  show U 0 t * V 0 = U s t
  rw [h0, hUm]

/-- An even weight with a finite first moment and an integrable tail function exists at every
gap. -/
theorem exists_isWeight_filter {γ : ℝ} (hγ : 0 < γ) :
    ∃ w, IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧ Integrable (fun u => |u| * |w u|) ∧
      Integrable (filter w) := by
  obtain ⟨w, hw, heven, K, hK, η, hη, hdec⟩ := exists_isWeight hγ
  obtain ⟨W, hWw, -, hWi, -⟩ := filter_decay hw heven hη hdec
  refine ⟨w, hw, heven, ?_, hWi.congr hWw.symm⟩
  simpa using integrable_pow_mul_of_abs_le_exp hη hw.integrable.aestronglyMeasurable
    (fun t => exp_neg_mul_div_log_sq η |t| ▸ hdec t) 1

/-- Along a path with a gap above `μ` the spectral projection below the gap has the derivative
`i [D, P]`, where `D` is the generator of the tail function of an even weight at that gap. -/
theorem hasDerivWithinAt_spectralProjection {ι : Type*} [Fintype ι]
    {H H' : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {μ : ℝ → ℝ} {S : Set ℝ} {s γ : ℝ}
    {w : ℝ → ℝ} (hγ : 0 < γ) (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t)
    (hmom : Integrable fun u => |u| * |w u|) (hWi : Integrable (filter w))
    (hs : s ∈ S) (hsa : ∀ t ∈ S, IsSelfAdjoint (H t)) (hsa' : IsSelfAdjoint (H' s))
    (hgap : ∀ t ∈ S, spectrum ℝ (H t) ∩ Ioo (μ t) (μ t + γ) = ∅)
    (hμ : ContinuousWithinAt μ S s) (hH : HasDerivWithinAt H (H' s) S s) :
    HasDerivWithinAt (fun t => spectralProjection (H t) (Iic (μ t)))
      (Complex.I • (generator (filter w) (H s) (H' s) * spectralProjection (H s) (Iic (μ s)) -
        spectralProjection (H s) (Iic (μ s)) * generator (filter w) (H s) (H' s))) S s := by
  have hF : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, ((-filter w t : ℝ) : ℂ) *
      Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω := fun ω hω => by
    have hω0 : ω ≠ 0 := fun h => by rw [h, abs_zero] at hω; linarith
    rw [neg_div, ← integral_weightPrimitive_mul_exp hw.integrable hmom heven hw.integral_eq_one
      hω0, ← integral_neg]
    · refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun t ht => ?_)
      simp only [filter_eq_sign_mul heven ht, Complex.ofReal_neg, neg_mul]
    · rw [← hw.fourier_eq_zero (-ω) (by rwa [abs_neg])]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only
      congr 2
      push_cast
      ring
  have key := LatticeDynamics.hasDerivWithinAt_gapProjection (W := fun t => -filter w t)
    hWi.neg hγ hF hs hsa hsa' (fun t _ => finite_spectrum_real _) hgap hμ hH
  have hneg : smearedEvolution (fun t => -filter w t) (H s) (H' s) =
      -generator (filter w) (H s) (H' s) := by
    rw [generator_eq_smearedEvolution, smearedEvolution, smearedEvolution, ← integral_neg]
    simp only [neg_smul]
  rw [hneg] at key
  refine (key.congr (fun t ht => spectralProjection_eq_gapProjection (hsa t ht) _)
    (spectralProjection_eq_gapProjection (hsa s hs) _)).congr_deriv ?_
  rw [spectralProjection_eq_gapProjection (hsa s hs)]
  have e : ∀ {R : Type _} [Ring R] (a b : R), a * -b - -b * a = b * a - a * b :=
    fun a b => by noncomm_ring
  exact congrArg (Complex.I • ·) (e _ _)

end Quantum.SpectralFlow
