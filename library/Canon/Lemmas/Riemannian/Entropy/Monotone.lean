/-
Monotonicity of Perelman's entropy.
-/
import Canon.Lemmas.Riemannian.Entropy.GlobalIdentity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Riemannian.Global.LapIntegral
import Canon.Lemmas.Riemannian.Global.Variation

/-!
# Monotonicity of the entropy along the conjugate heat equation

Along a Ricci flow `G` and a positive solution of `∂w = −Δw + R w` the total mass is constant and
the entropy at the scale `a − t` is non-decreasing in `t`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {w : ℝ → M → ℝ} {a : ℝ}

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The integral of Perelman's function is the entropy. -/
theorem integral_entropyV (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) (τ : ℝ) :
    ∫ x, entropyV g τ u x ∂(Riemannian.volumeMeasure g) = entropy g τ u := by
  have := isFiniteMeasure_volumeMeasure g
  have hi : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      Integrable f (Riemannian.volumeMeasure g) := fun hf =>
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [entropyV, entropy]
  rw [integral_sub (hi (contMDiff_entropyDensity g hu hpos)) ((hi (contMDiff_lap g hu)).const_mul _),
    integral_const_mul, integral_lap_eq_zero g hu, mul_zero, sub_zero]

/-- **The mass is constant and the entropy increases** along a positive solution of the conjugate
heat equation. -/
theorem entropy_le_of_conjugateHeat {t₀ : ℝ} (h0 : 0 ≤ t₀) (hG : IsRicciFlowOn G (Icc 0 t₀))
    (hw : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => w p.1 (e.symm p.2)) (Icc 0 t₀ ×ˢ e.target))
    (hpos : ∀ t ∈ Icc 0 t₀, ∀ x, 0 < w t x) (ha : t₀ < a)
    (heq : ∀ t ∈ Icc 0 t₀, ∀ x, HasDerivWithinAt (fun s => w s x)
      (-lap (G t) (w t) x + scal (G t) x * w t x) (Icc 0 t₀) t) :
    ∫ x, w 0 x ∂(Riemannian.volumeMeasure (G 0)) =
        ∫ x, w t₀ x ∂(Riemannian.volumeMeasure (G t₀)) ∧
      entropy (G 0) a (w 0) ≤ entropy (G t₀) (a - t₀) (w t₀) := by
  have haI : ∀ t ∈ Icc 0 t₀, t < a := fun t ht => ht.2.trans_lt ha
  have hsm := fun s (hs : s ∈ Icc 0 t₀) => contMDiff_of_jointly hw hs
  refine ⟨?_, ?_⟩
  · have hm : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt
        (fun s => ∫ x, w s x ∂(Riemannian.volumeMeasure (G s))) 0 (Icc 0 t₀) t := fun t ht => by
      refine (hasDerivWithinAt_integral hG hw ht (F' := fun s x =>
        -lap (G s) (w s) x + scal (G s) x * w s x) (heq t ht)).congr_deriv ?_
      simp [integral_neg, integral_lap_eq_zero (G t) (hsm t ht)]
    exact (constant_of_has_deriv_right_zero (fun t ht => (hm t ht).continuousWithinAt)
      (fun t ht => ((hm t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))) t₀ (right_mem_Icc.2 h0)).symm
  · choose! N hN hV using fun t (ht : t ∈ Icc 0 t₀) (x : M) =>
      exists_hasDerivWithinAt_entropyV (a := a) hG hw hpos haI heq ht x
    set V : ℝ → ℝ := fun s =>
      ∫ x, entropyV (G s) (a - s) (w s) x ∂(Riemannian.volumeMeasure (G s))
    have hd : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt V
        (∫ x, (N t x - lap (G t) (entropyV (G t) (a - t) (w t)) x)
          ∂(Riemannian.volumeMeasure (G t))) (Icc 0 t₀) t := fun t ht => by
      refine (hasDerivWithinAt_integral hG (fun e he => contDiffOn_entropyV_time hG hw hpos haI he)
        ht (F' := fun s x => N s x - lap (G s) (entropyV (G s) (a - s) (w s)) x +
          scal (G s) x * entropyV (G s) (a - s) (w s) x) (hV t ht)).congr_deriv ?_
      simp
    have hmon : MonotoneOn V (Icc 0 t₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => by
        have ht' := interior_subset ht
        have := isFiniteMeasure_volumeMeasure (G t)
        have hs := contMDiff_lap (G t) (contMDiff_entropyV (G t) (τ := a - t) (hsm t ht') (hpos t ht'))
        set μ := Riemannian.volumeMeasure (G t)
        set L := lap (G t) (entropyV (G t) (a - t) (w t))
        have hL : Integrable L μ :=
          hs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        by_cases hi : Integrable (fun x => N t x - L x) μ
        · have hle : ∫ x, -L x ∂μ ≤ ∫ x, (N t x - L x) ∂μ :=
            integral_mono hL.neg hi fun x => by linarith [hN t ht' x]
          rwa [integral_neg, integral_lap_eq_zero (G t)
            (contMDiff_entropyV (G t) (hsm t ht') (hpos t ht')), neg_zero] at hle
        · exact (integral_undef hi).ge
    have := hmon (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
    simp only [V, sub_zero] at this
    rwa [integral_entropyV _ (hsm 0 (left_mem_Icc.2 h0)) (hpos 0 (left_mem_Icc.2 h0)),
      integral_entropyV _ (hsm t₀ (right_mem_Icc.2 h0)) (hpos t₀ (right_mem_Icc.2 h0))] at this

end Riemannian.Global
