/-
Three-dimensional ancient flows that are kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.ScalarGrowth
import Canon.Lemmas.Riemannian.ThreeDim.Components

/-!
# Recognising a kappa solution

A limit of blow-ups comes as an ancient flow of complete metrics of nonnegative curvature whose
scalar curvature is bounded and is known to be positive at one point at the last time. In
dimension three this is all that a kappa solution asks besides non-collapsing: `|Rm| ≤ √3 R`, and
a slice on which `R` vanishes would make it vanish at all later times.

* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.curvatureNorm_le`: `|Rm| ≤ √3 R`.
* `Riemannian.KappaSolutions.exists_scal_pos`: a slice before a non-flat one is not flat.
* `Riemannian.KappaSolutions.IsKappaSolution.of_flow`: the recognition.
-/

open Bundle Set Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- With nonnegative curvature in dimension three, `|Rm| ≤ √3 R`. -/
theorem HasNonnegSectionalCurvature.curvatureNorm_le
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} (h : HasNonnegSectionalCurvature g) (x : M) :
    curvatureNorm g x ≤ √3 * Global.scal g x := by
  have hm := Global.isMetricOn_chartG g x
  have h1 : curvatureNormSq (Global.chartG g x) (Global.chartPt x) ≤ 3 * Global.scal g x ^ 2 :=
    ThreeDim.curvatureNormSq_le hm (Global.chartPt_mem x)
      (hm.ricci_nonneg_of_sectionalCurvature_nonneg (Global.chartPt_mem x) (h x))
  calc curvatureNorm g x = √(curvatureNormSq (Global.chartG g x) (Global.chartPt x)) := rfl
    _ ≤ √(3 * Global.scal g x ^ 2) := Real.sqrt_le_sqrt h1
    _ = √3 * Global.scal g x := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (h.scal_nonneg x)]

variable [T2Space M] [PreconnectedSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **No slice is flat.** Along a flow of complete metrics of nonnegative curvature with bounded
scalar curvature, if `R` is positive somewhere at the last time, it is so at every earlier one. -/
theorem exists_scal_pos {I : Set ℝ} (hg : IsRicciFlowOn g I)
    (hc : ∀ t ∈ I, IsComplete (g t)) (hnn : ∀ t ∈ I, HasNonnegSectionalCurvature (g t)) {B : ℝ}
    (hB : ∀ t ∈ I, ∀ x, Global.scal (g t) x ≤ B) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) {x₀ : M} (hx₀ : 0 < Global.scal (g b) x₀) :
    ∃ x, 0 < Global.scal (g a) x := by
  by_contra! h0
  rcases hab.eq_or_lt with rfl | hlt
  · exact (h0 x₀).not_gt hx₀
  have hI : Icc a b ⊆ I := hg.ordConnected.out ha hb
  have hgI := hg.mono hI ordConnected_Icc ⟨a, left_mem_Icc.2 hab, b, right_mem_Icc.2 hab, hlt.ne⟩
  refine (hgI.nonpos_of_isComplete (fun t ht => hc t (hI ht))
    (fun t ht => (hnn t (hI ht)).ricciTensor_nonneg) (K := (√3 * B) ^ 2)
    (fun t ht y => ?_) (v := fun t y => Global.scal (g t) y)
    (v' := fun t y => Global.lap (g t) (Global.scal (g t)) y + 2 * Global.ricNormSq (g t) y)
    (B := B) (L := B) hgI.continuousOn_scal
    (fun t _ => (Global.contMDiff_scal (g t)).of_le (WithTop.coe_le_coe.2 le_top))
    (fun t ht y => hB t (hI ht) y)
    (fun t ht y => (hgI.hasDerivWithinAt_scal (Ioc_subset_Icc_self ht) y).mono
      (Icc_subset_Icc le_rfl ht.2))
    (fun t ht y hpos => ?_) h0 (right_mem_Icc.2 hab) x₀).not_gt hx₀
  · have h1 : curvatureNorm (g t) y ≤ √3 * B := ((hnn t (hI ht)).curvatureNorm_le y).trans
      (mul_le_mul_of_nonneg_left (hB t (hI ht) y) (Real.sqrt_nonneg _))
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h1
    calc Global.derivSq (g t) 0 y = √(Global.derivSq (g t) 0 y) ^ 2 :=
          (Real.sq_sqrt (Global.derivSq_nonneg _ _ _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  · have htI := hI (Ioc_subset_Icc_self ht)
    have h1 := (hnn t htI).two_mul_ricNormSq_le y
    have h2 := mul_le_mul_of_nonneg_right (hB t htI y) hpos.le
    linarith [sq (Global.scal (g t) y)]

variable [MeasurableSpace M] [BorelSpace M]

/-- **An ancient flow that is a kappa solution**: complete slices of nonnegative curvature with
bounded scalar curvature, positive at a point at the time `0`, non-collapsed on all scales. -/
theorem IsKappaSolution.of_flow {κ : ℝ} (hκ : 0 < κ) (hg : IsRicciFlowOn g (Iic 0))
    (hc : ∀ t ≤ 0, IsComplete (g t)) (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t)) {B : ℝ}
    (hB : ∀ t ≤ 0, ∀ x, Global.scal (g t) x ≤ B) {x₀ : M} (hx₀ : 0 < Global.scal (g 0) x₀)
    (hnc : ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ ball (g t) x r, curvatureNorm (g t) y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r)) :
    IsKappaSolution κ g where
  flow := hg
  isComplete := hc
  bounded := ⟨√3 * B, fun t ht x => ((hnn t ht).curvatureNorm_le x).trans
    (mul_le_mul_of_nonneg_left (hB t ht x) (Real.sqrt_nonneg _))⟩
  nonneg := hnn
  scal_pos _ ht :=
    exists_scal_pos hg hc hnn hB (mem_Iic.2 ht) (mem_Iic.2 le_rfl) ht hx₀
  kappa_pos := hκ
  noncollapsed := hnc

end Riemannian.KappaSolutions
