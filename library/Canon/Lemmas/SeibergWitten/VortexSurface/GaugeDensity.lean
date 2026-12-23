/-
The gauge components of infinitesimal gauge transformations on the product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.FrameBundle
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Laplacian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearTransforms
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianParts
import Canon.Lemmas.SeibergWitten.VortexSurface.SupBound

/-!
# Gauge components of infinitesimal gauge transformations

A function `f` on the product of the line with a framed three-manifold acts as an infinitesimal
gauge transformation on a pair with the spinor `φ`. On the result the first component of the
linearised Seiberg-Witten equations has the real part `Δ f - |φ|² f`. If the pair tends to pairs
with nonzero spinors at both ends, then these functions are dense in square mean.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_orbit_fst_re`: the real part.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasPhaseGap_of_tendsToField`: the gap of spinors
  with nonzero limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_pathMean_sub_gaugeDirection_le`: the density.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff NNReal Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The gauge component** of the linearised equations on an infinitesimal gauge transformation. -/
theorem pathHessian_orbit_fst_re (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu0 : ∀ y, u y ≠ 0) {φ : ℝ → Y → ℍ[ℝ]} {f : ℝ → Y → ℝ}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (A : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    (pathHessian he u 1 A φ (fun t y => WithLp.toLp 2 (star (pathGradient e f t y),
      f t y • spinorSMul (direction he u y) Complex.I (φ t y))) t y).fst.re =
      deriv (fun s => deriv (fun s => f s y) s) t + ∑ i, (frameDeriv e i (frameDeriv e i (f t)) y +
        frameDivergence he i y * frameDeriv e i (f t) y) - ‖φ t y‖ ^ 2 * f t y := by
  have h0 (n : Fin 3 → ℝ) (q : ℍ[ℝ]) : spinorSMul n Complex.I q = -(q * imQ n) := by
    simp [spinorSMul]
  simp only [h0]
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
      WithLp.toLp 2 (star (pathGradient e f p.1 p.2),
        f p.1 p.2 • -(φ p.1 p.2 * imQ (direction he u p.2))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.comp
      ((contMDiff_star_quaternion (contMDiff_pathGradient he hf)).prodMk_space (hf.smul
        (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hφ).clm_apply
          ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)).neg))
  rw [pathHessian_fst_eq (hV.mdifferentiableAt (by simp)), Quaternion.re_sub, Quaternion.re_add]
  have h1 : (∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e f t y)) t y (unit k)).re =
      ∑ k, pathDeriv e (fun t y => pathDeriv e f t y (unit k)) t y (unit k) := by
    have h2 (t : ℝ) (y : Y) : star (pathGradient e f t y) = ∑ l,
        ContinuousLinearMap.toSpanSingleton ℝ (star (unit l)) (pathDeriv e f t y (unit l)) := by
      simp [pathGradient, star_sum]
    simp only [h2, pathDeriv_sum_clm (fun l => ContinuousLinearMap.toSpanSingleton ℝ
      (star (unit l))) (f := fun l t y => pathDeriv e f t y (unit l))
        fun l => contMDiff_pathDeriv he hf (unit l)]
    have h3 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
    simp only [Fin.sum_univ_four, h3]
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 : (sliceTerm u 0 he y (WithLp.toLp 2 (star (pathGradient e f t y),
      f t y • -(φ t y * imQ (direction he u y))))).fst.re =
        ∑ i, frameDivergence he i y * frameDeriv e i (f t) y := by
    have h3 (v : SpinorPair) : (sliceTerm u 0 he y v).fst.re =
        -∑ i, frameDivergence he i y * ![v.fst.imI, v.fst.imJ, v.fst.imK] i := by
      have h4 : sliceTerm u 0 he y v =
          tripleValue (linearizationSymbol he u y 0 0 (valueTriple v, 0)) := by
        simp [sliceTerm]
        rfl
      rw [h4, tripleValue_apply]
      simp [linearizationSymbol, linearizationFunction, valueTriple_apply, imQ_re, spinorInner,
        spinorSMul, Fin.sum_univ_three]
      ring
    rw [h3]
    simp [pathGradient_eq, Fin.sum_univ_three, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h3 : ((f t y • -(φ t y * imQ (direction he u y))) * imQ (direction he u y) *
      star (φ t y)).re = ‖φ t y‖ ^ 2 * f t y := by
    rw [smul_mul_assoc, neg_mul, mul_assoc,
      imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu0 y)), mul_neg_one, neg_neg,
      smul_mul_assoc, Quaternion.self_mul_star, Quaternion.re_smul, Quaternion.re_coe,
      Quaternion.normSq_eq_norm_mul_self, smul_eq_mul]
    ring
  refine congrArg₂ (· - ·) ((congrArg₂ (· + ·) h1 h2).trans ?_) h3
  simp only [Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero, pathDeriv_unit_succ,
    Finset.sum_add_distrib]
  rw [add_assoc]

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open Filter InstantonKnot InstantonKnot.MetricBundle SeibergWitten.VortexSurface
open SeibergWitten (contMDiff_direction direction imQ spinorSMul)

variable {D : SliceDatum} {x : ℝ → MonopoleFloer.Field D.Slice}
  {x₀ x₁ : MonopoleFloer.Field D.Slice}

/-- **Spinors with nonzero limits** at both ends of a cylinder have a gap. -/
theorem exists_hasPhaseGap_of_tendsToField (hx : IsSmoothFamily x)
    (hx₀ : TendsToField D.frame atBot x x₀) (hx₁ : TendsToField D.frame atTop x x₁)
    (h₀ : IsSmoothField x₀ ∧ x₀.2 ≠ 0) (h₁ : IsSmoothField x₁ ∧ x₁.2 ≠ 0) :
    ∃ K : ℝ≥0, HasPhaseGap (MetricFrame.ofFrame D.isLocalFrameOn).cylinder
      (fun p => (x p.1).2 p.2) K := by
  set T := MetricFrame.ofFrame D.isLocalFrameOn
  obtain ⟨σ, hσ⟩ := T.exists_isEndSystem_cylinder
  obtain ⟨K, hK⟩ := T.exists_isSobolevPiece_cylinder
  have hd {δ : ℝ} (hδ : 0 < δ) : ∃ R, ∀ t, (R < t → ∀ q, ‖(x t).2 q - x₁.2 q‖ < δ) ∧
      (t < -R → ∀ q, ‖(x t).2 q - x₀.2 q‖ < δ) := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hx₁.2 [] δ hδ)
    obtain ⟨b, hb⟩ := eventually_atBot.1 (hx₀.2 [] δ hδ)
    exact ⟨max a (-b), fun t => ⟨fun h => ha t ((le_max_left _ _).trans h.le), fun h => hb t (by
      linarith [le_max_right a (-b)])⟩⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ t q, ‖(x t).2 q‖ ≤ B := by
    obtain ⟨R, hR⟩ := hd one_pos
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
      isCompact_univ).exists_bound_of_continuousOn hx.2.continuous.continuousOn
    obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn h₀.1.2.continuous.continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn h₁.1.2.continuous.continuousOn
    refine ⟨max B (max (B₀ + 1) (B₁ + 1)), fun t q => ?_⟩
    by_cases h2 : R < t
    · have h3 := norm_le_norm_add_norm_sub (x₁.2 q) ((x t).2 q)
      rw [norm_sub_rev] at h3
      exact le_max_of_le_right (le_max_of_le_right (by
        linarith [(hR t).1 h2 q, hB₁ q (Set.mem_univ q)]))
    by_cases h4 : t < -R
    · have h3 := norm_le_norm_add_norm_sub (x₀.2 q) ((x t).2 q)
      rw [norm_sub_rev] at h3
      exact le_max_of_le_right (le_max_of_le_left (by
        linarith [(hR t).2 h4 q, hB₀ q (Set.mem_univ q)]))
    · exact le_max_of_le_left (hB (t, q) ⟨⟨not_lt.1 h4, not_lt.1 h2⟩, Set.mem_univ q⟩)
  have ht (t : ℝ) (U : Set (ℝ × D.Slice)) (hU : IsClopen U) (hU' : U.Nonempty) :
      ∃ p ∈ U, t < σ p := by
    rw [(isClopen_iff.1 hU).resolve_left hU'.ne_empty]
    by_contra! h
    exact (hσ.isCompact_le t).ne_univ (Set.eq_univ_of_forall fun p => h p (Set.mem_univ p))
  have hℓ (k : Bool) : Continuous fun q : D.Slice => ‖(bif k then x₁ else x₀).2 q‖ := by
    cases k
    exacts [h₀.1.2.continuous.norm, h₁.1.2.continuous.norm]
  have hℓ' (k : Bool) (U : Set D.Slice) (hU : IsClopen U) (hU' : U.Nonempty) :
      ∃ q ∈ U, ‖(bif k then x₁ else x₀).2 q‖ ≠ 0 := by
    rw [(isClopen_iff.1 hU).resolve_left hU'.ne_empty]
    obtain ⟨q, hq⟩ := Function.ne_iff.1 (by cases k; exacts [h₀.2, h₁.2] :
      (bif k then x₁ else x₀).2 ≠ 0)
    exact ⟨q, Set.mem_univ q, norm_ne_zero_iff.2 hq⟩
  obtain ⟨δ, hδ, h2⟩ := hσ.exists_hasPhaseGap (C := K + 1 + ⟨B ^ 2, sq_nonneg B⟩) ht
    (fun J => ((trivial T.cylinder ℝ).isEmbedded hK J).trans
      (mul_le_mul' (mod_cast le_self_add) le_rfl)) hℓ hℓ'
  obtain ⟨R, hR⟩ := hd hδ
  obtain ⟨K', hK'⟩ := h2 (max R 0)
  refine ⟨K', hK' _ hx.2.continuous.stronglyMeasurable (fun p =>
    (pow_le_pow_left₀ (norm_nonneg _) (hB p.1 p.2) 2).trans
      (NNReal.coe_le_coe.2 (le_add_self : (⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) ≤ _))) fun k s hs q =>
        (abs_norm_sub_norm_le _ _).trans ?_⟩
  have h3 := (le_max_left R 0).trans_lt hs
  cases k
  · exact ((hR (s + -1)).2 (by change R < -1 * s at h3; linarith) q).le
  · exact ((hR (s + 1)).1 (by change R < 1 * s at h3; linarith) q).le

/-- The divergence of the gradient of a function on the cylinder. -/
private theorem divergence_gradient_cylinder {f : ℝ × D.Slice → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) (p : ℝ × D.Slice) :
    (trivial (MetricFrame.ofFrame D.isLocalFrameOn).cylinder ℝ).divergence
      ((trivial (MetricFrame.ofFrame D.isLocalFrameOn).cylinder ℝ).gradient f) p =
        deriv (fun s => deriv (fun s => f (s, p.2)) s) p.1 + ∑ i, (frameDeriv D.frame i
          (frameDeriv D.frame i fun q => f (p.1, q)) p.2 + frameDivergence D.isLocalFrameOn i p.2 *
            frameDeriv D.frame i (fun q => f (p.1, q)) p.2) := by
  set T := MetricFrame.ofFrame D.isLocalFrameOn
  have h1 (p : ℝ × D.Slice) : (trivial T.cylinder ℝ).gradient f p 0 =
      deriv (fun s => f (s, p.2)) p.1 :=
    (deriv_trivial 0 f p).trans (frameDeriv_cylinderFrame_zero (hf.mdifferentiableAt (by simp)))
  have h2 (p : ℝ × D.Slice) (i : Fin 3) : (trivial T.cylinder ℝ).gradient f p i.succ =
      frameDeriv D.frame i (fun q => f (p.1, q)) p.2 :=
    (deriv_trivial i.succ f p).trans
      (frameDeriv_cylinderFrame_succ (hf.mdifferentiableAt (by simp)) i)
  have h3 := (isSmooth_gradient
    (isSmooth_trivial.2 hf : (trivial T.cylinder ℝ).IsSmooth f)).isDiffAt p
  rw [← cylinder_trivial] at h3
  have h4 := divergence_cylinder h3
  rw [cylinder_trivial] at h4
  simp only [h1, h2] at h4
  rw [h4, divergence_ofFrame _ ((isSmoothAt_forms_ofFrame _).2 fun i => (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn D.isLocalFrameOn i)
      (hf.comp (contMDiff_const.prodMk contMDiff_id))).contMDiffAt).isDiffAt]
  rfl

/-- **The gauge components of infinitesimal gauge transformations** are dense. -/
theorem exists_pathMean_sub_gaugeDirection_le (hx : IsSmoothFamily x)
    (hx₀ : TendsToField D.frame atBot x x₀) (hx₁ : TendsToField D.frame atTop x x₁)
    (h₀ : IsSmoothField x₀ ∧ x₀.2 ≠ 0) (h₁ : IsSmoothField x₁ ∧ x₁.2 ≠ 0) {h : ℝ → D.Slice → ℝ}
    (hh : IsTestField Set.univ h) {τ : ℝ} (hτ : 0 < τ) :
    ∃ f : ℝ → D.Slice → ℝ, IsTestField Set.univ f ∧ pathMean D.frame (fun t q => h t q -
      (pathHessian D.isLocalFrameOn D.field 1 (fun t q => imQ ((x t).1 q)) (fun t => (x t).2)
        (fun t q => WithLp.toLp 2 (star (pathGradient D.frame f t q), f t q • spinorSMul
          (direction D.isLocalFrameOn D.field q) Complex.I ((x t).2 q))) t q).fst.re) ≤ τ := by
  set T := MetricFrame.ofFrame D.isLocalFrameOn
  obtain ⟨σ, hσ⟩ := T.exists_isEndSystem_cylinder
  obtain ⟨N, hN, -⟩ := hσ.exists_isCurvatureBound_forms
  obtain ⟨K, hK⟩ := exists_hasPhaseGap_of_tendsToField hx hx₀ hx₁ h₀ h₁
  have h2 : MemLp (fun p : ℝ × D.Slice => h p.1 p.2) 2 T.cylinder.volume :=
    hh.1.continuous.memLp_of_hasCompactSupport hh.2.1
  have h3 := hK.mem_of_isClosed hσ.isSecondExhaustion hN (s := closure {g |
    ∃ f : ℝ × D.Slice → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      g =ᵐ[T.cylinder.volume] fun p => ‖(x p.1).2 p.2‖ ^ 2 * f p -
        (trivial T.cylinder ℝ).divergence ((trivial T.cylinder ℝ).gradient f) p})
    isClosed_closure (fun f hf hfc g hg => subset_closure ⟨f, hf, hfc, hg⟩) (-h2.toLp)
  obtain ⟨g, ⟨f, hf, hfc, hg⟩, hgh⟩ := Metric.mem_closure_iff.1 h3 τ hτ
  refine ⟨fun t q => f (t, q), ⟨hf, hfc, Set.subset_univ _⟩, ?_⟩
  rw [dist_eq_norm, ← neg_add', norm_neg] at hgh
  have h4 : h2.toLp + g =ᵐ[T.cylinder.volume] fun p => h p.1 p.2 - (pathHessian
      D.isLocalFrameOn D.field 1 (fun t q => imQ ((x t).1 q)) (fun t => (x t).2) (fun t q =>
        WithLp.toLp 2 (star (pathGradient D.frame (fun t q => f (t, q)) t q), f (t, q) • spinorSMul
          (direction D.isLocalFrameOn D.field q) Complex.I ((x t).2 q))) p.1 p.2).fst.re := by
    filter_upwards [Lp.coeFn_add h2.toLp g, h2.coeFn_toLp, hg] with p h5 h6 h7
    rw [h5, Pi.add_apply, h6, h7, divergence_gradient_cylinder hf, pathHessian_orbit_fst_re
      (f := fun t q => f (t, q)) (contMDiff_direction _ _ D.contMDiff_field D.field_ne_zero)
        D.field_ne_zero hx.2 hf]
    ring
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  refine le_of_eq_of_le ?_ hgh.le
  rw [pathMean, ← Real.sqrt_sq (norm_nonneg _), PropertyP.norm_sq_eq_integral h4,
    MetricFrame.volume_cylinder]
  rfl

end FurtherProofs.MonopoleKnot.SliceDatum
