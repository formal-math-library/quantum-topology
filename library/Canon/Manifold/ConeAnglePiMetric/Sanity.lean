import Canon.Manifold.ConeAnglePiMetric
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for orbifold metrics with cone angle `π`

The model is `ℝᵏ × ℂ` with `S = ℝᵏ × 0` and the metric `|dx|² + |dz|² / (4 |z|)`: its pull-back
along `(x, w) ↦ (x, w²)` is the flat metric, and a circle `|z| = r` has length `π` times its
radius `√r`.  The flat metric itself is not such a metric, as its pull-back degenerates over `S`.
With `S` empty the notion is a smooth Riemannian metric, and the zero form is none.
-/

noncomputable section

namespace Manifold.ConeAnglePiMetricSanity

open Bundle Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

variable (k : ℕ)

/-- The model space `ℝᵏ × ℂ`. -/
abbrev Model : Type := EuclideanSpace ℝ (Fin k) × ℂ

/-- The form `⟨a₁, b₁⟩` of the factor `ℝᵏ`. -/
def axisForm : Model k →L[ℝ] Model k →L[ℝ] ℝ :=
  (innerSL ℝ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) ℂ)
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) ℂ)

/-- The form `⟨a₂, b₂⟩` of the factor `ℂ`. -/
def normalForm : Model k →L[ℝ] Model k →L[ℝ] ℝ :=
  (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) ℂ)
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) ℂ)

theorem flat_apply (a b : Model k) :
    (axisForm k + normalForm k) a b = ⟪a.1, b.1⟫ + ⟪a.2, b.2⟫ := rfl

/-- The model cone metric `|dx|² + |dz|² / (4 |z|)`. -/
def coneModel (q : Model k) : Model k →L[ℝ] Model k →L[ℝ] ℝ :=
  axisForm k + (4 * ‖q.2‖)⁻¹ • normalForm k

theorem coneModel_apply (q a b : Model k) :
    coneModel k q a b = ⟪a.1, b.1⟫ + (4 * ‖q.2‖)⁻¹ * ⟪a.2, b.2⟫ := rfl

/-- The differential of `(x, w) ↦ (x, w²)` is `(a, u) ↦ (a, 2 w u)`. -/
theorem fderiv_branchedSquare (q v : Model k) :
    fderiv ℝ (branchedSquare k) q v = (v.1, 2 * q.2 * v.2) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2)
  rw [show fderiv ℝ (branchedSquare k) q = _ from h.fderiv]
  simp [two_mul, add_mul]

/-- The pull-back of the model cone metric along the branched double cover is the flat metric:
the double cover is smooth across `S`, which is what cone angle `π` means. -/
theorem coneModel_pullback (q a b : Model k) (hq : q.2 ≠ 0) :
    coneModel k (branchedSquare k q) (fderiv ℝ (branchedSquare k) q a)
      (fderiv ℝ (branchedSquare k) q b) = ⟪a.1, b.1⟫ + ⟪a.2, b.2⟫ := by
  rw [fderiv_branchedSquare, fderiv_branchedSquare, coneModel_apply]
  have hn : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hi : ⟪2 * q.2 * a.2, 2 * q.2 * b.2⟫ = 4 * ‖q.2‖ ^ 2 * ⟪a.2, b.2⟫ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  simp only [branchedSquare, hi, norm_pow]
  field_simp

/-- The deck involution `w ↦ -w` of the branched double cover. -/
theorem branchedSquare_neg (x : EuclideanSpace ℝ (Fin k)) (w : ℂ) :
    branchedSquare k (x, -w) = branchedSquare k (x, w) := by
  simp [branchedSquare]

/-- The radius `√r` of the circle `|z| = r` of the model cone metric. -/
theorem coneModel_circumference {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin k)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (coneModel k (x, r * Complex.exp (θ * Complex.I))
      (0, r * Complex.I * Complex.exp (θ * Complex.I))
      (0, r * Complex.I * Complex.exp (θ * Complex.I))) = Real.pi * Real.sqrt r := by
  have h : ∀ θ : ℝ, Real.sqrt (coneModel k (x, r * Complex.exp (θ * Complex.I))
      (0, r * Complex.I * Complex.exp (θ * Complex.I))
      (0, r * Complex.I * Complex.exp (θ * Complex.I))) = Real.sqrt r / 2 := fun θ => by
    rw [coneModel_apply, inner_zero_left, zero_add, real_inner_self_eq_norm_sq]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
    rw [show (4 * r)⁻¹ * r ^ 2 = r / 2 ^ 2 by field_simp; ring, Real.sqrt_div hr.le,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- The model cone metric is an orbifold metric with cone angle `π` along `ℝᵏ × 0`. -/
theorem isConeAnglePiMetric_coneModel :
    IsConeAnglePiMetric k 𝓘(ℝ, Model k) {q : Model k | q.2 = 0}
      (fun q => (coneModel k q : Model k →L[ℝ] Model k →L[ℝ] ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q ⟨-, hq⟩
    have hc : ContDiffAt ℝ ∞ (coneModel k) q := by
      have : IsBoundedSMul ℝ (Model k →L[ℝ] Model k →L[ℝ] ℝ) :=
        @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
          ContinuousLinearMap.toNormedSpace
      have hn : ContDiffAt ℝ ∞ (fun p : Model k => (4 * ‖p.2‖)⁻¹) q :=
        (contDiffAt_const.mul ((contDiffAt_norm ℝ (show q.2 ≠ 0 from hq)).comp q contDiffAt_snd)).inv
          (by simpa using hq)
      exact contDiffAt_const.add (hn.smul contDiffAt_const)
    exact (contMDiffAt_bilinearSection_of_pullback (T := id)
      ((Diffeomorph.refl 𝓘(ℝ, Model k) (Model k) ∞).isLocalDiffeomorph q) hc
      (Eventually.of_forall fun p u u' => by
        simp only [mfderiv_id]; rfl)).contMDiffWithinAt
  · intro q _ (v : Model k) (w : Model k)
    change coneModel k q v w = coneModel k q w v
    simp only [coneModel_apply, real_inner_comm]
  · rintro q ⟨-, hq⟩ (v : Model k) hv
    change 0 < coneModel k q v v
    rw [coneModel_apply]
    have hc : 0 < (4 * ‖q.2‖)⁻¹ := by
      have : 0 < ‖q.2‖ := norm_pos_iff.2 hq
      positivity
    rcases eq_or_ne v.1 0 with h1 | h1
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos real_inner_self_nonneg
        (mul_pos hc (real_inner_self_pos.2 h2))
    · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 h1)
        (mul_nonneg hc.le real_inner_self_nonneg)
  · rintro p ⟨-, hp⟩
    refine ⟨Set.univ, fun q => q + p, fun _ => axisForm k + normalForm k, isOpen_univ, trivial,
      zero_add p, fun q _ => BoundarylessManifold.isInteriorPoint, ?_,
      fun a _ b _ h => add_right_cancel h,
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn, fun q _ => ?_, fun q _ => ?_,
      contDiffOn_const, fun q _ => ⟨fun v w => ?_, fun v hv => ?_⟩, fun q _ hq v w => ?_⟩
    · rw [Set.image_univ, show Set.range (fun q : Model k => q + p) = Set.univ from
        (Equiv.addRight p).surjective.range_eq]; exact isOpen_univ
    · rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      exact Function.bijective_id
    · show q.2 + p.2 = 0 ↔ q.2 = 0
      rw [show p.2 = 0 from hp, add_zero]
    · simp only [flat_apply, real_inner_comm]
    · rw [flat_apply]
      rcases eq_or_ne v.1 0 with h1 | h1
      · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
        exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.2 h2)
      · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 h1) real_inner_self_nonneg
    · rw [mfderiv_eq_fderiv, fderiv_add_const, flat_apply, ← coneModel_pullback k q v w hq]
      have e : (branchedSquare k q + p).2 = (branchedSquare k q).2 := by
        rw [Prod.snd_add, show p.2 = 0 from hp, add_zero]
      exact (congrArg (fun t : ℂ =>
        ⟪(fderiv ℝ (branchedSquare k) q v).1, (fderiv ℝ (branchedSquare k) q w).1⟫ +
          (4 * ‖t‖)⁻¹ *
            ⟪(fderiv ℝ (branchedSquare k) q v).2, (fderiv ℝ (branchedSquare k) q w).2⟫) e.symm)

/-- The flat metric of `ℝᵏ × ℂ` is no orbifold metric along `ℝᵏ × 0`: its pull-back to the double
cover degenerates there. -/
theorem not_isConeAnglePiMetric_flat :
    ¬ IsConeAnglePiMetric k 𝓘(ℝ, Model k) {q : Model k | q.2 = 0}
      (fun _ => (axisForm k + normalForm k : Model k →L[ℝ] Model k →L[ℝ] ℝ)) := by
  intro h
  obtain ⟨V, ψ, Q, hV, h0, -, -, -, -, hψ, -, -, hQ, hQp, hpull⟩ :=
    h.exists_chart 0 ⟨BoundarylessManifold.isInteriorPoint, rfl⟩
  have hs : ContDiff ℝ ∞ (branchedSquare k) := contDiff_fst.prodMk (contDiff_snd.pow 2)
  have hs0 : branchedSquare k 0 = 0 := by simp [branchedSquare]
  have hψs : ContDiffAt ℝ ∞ (ψ ∘ branchedSquare k) 0 :=
    ((contMDiffOn_iff_contDiffOn.1 hψ).contDiffAt (by rw [hs0]; exact hV.mem_nhds h0)).comp 0
      hs.contDiffAt
  set u : Model k := (0, 1)
  have hd : ContinuousAt (fun q => fderiv ℝ (ψ ∘ branchedSquare k) q u) 0 :=
    ((hψs.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  have hd0 : fderiv ℝ (ψ ∘ branchedSquare k) 0 u = 0 := by
    rw [fderiv_comp _ (((contMDiffOn_iff_contDiffOn.1 hψ).contDiffAt
        (by rw [hs0]; exact hV.mem_nhds h0)).differentiableAt (by simp))
      (hs.differentiable (by simp) 0)]
    simp only [ContinuousLinearMap.comp_apply, fderiv_branchedSquare, u, Prod.snd_zero,
      mul_zero, zero_mul]
    exact map_zero _
  have hpre : IsOpen (branchedSquare k ⁻¹' V) := hV.preimage hs.continuous
  have h0' : (0 : Model k) ∈ branchedSquare k ⁻¹' V := by simpa [hs0] using h0
  have hQc : ContinuousAt (fun q => Q q u u) 0 :=
    ((hQ.continuousOn.continuousAt (hpre.mem_nhds h0')).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have hgc : ContinuousAt (fun q => (axisForm k + normalForm k)
      (fderiv ℝ (ψ ∘ branchedSquare k) q u) (fderiv ℝ (ψ ∘ branchedSquare k) q u)) 0 :=
    (((axisForm k + normalForm k).continuous.continuousAt.comp hd).clm_apply hd)
  have hcl : ∃ᶠ q in 𝓝 (0 : Model k), q.2 ≠ 0 := by
    have ht : Tendsto (fun t : ℝ => ((0, (t : ℂ)) : Model k)) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => ((0, (t : ℂ)) : Model k) := by fun_prop
      exact ((this.tendsto' 0 0 (by simp))).mono_left nhdsWithin_le_nhds
    exact ht.frequently (Eventually.frequently
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => Complex.ofReal_ne_zero.2 ht))
  have heq : Q 0 u u = 0 := by
    by_contra hne
    have hne' : ∀ᶠ q in 𝓝 (0 : Model k), Q q u u ≠ (axisForm k + normalForm k)
        (fderiv ℝ (ψ ∘ branchedSquare k) q u) (fderiv ℝ (ψ ∘ branchedSquare k) q u) :=
      (hQc.prodMk hgc).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
        (by simpa [hd0] using hne))
    obtain ⟨q, hq, hq2, hqV⟩ :=
      (hcl.and_eventually (hne'.and (hpre.mem_nhds h0'))).exists
    refine hq2 ?_
    rw [hpull q hqV hq u u, mfderiv_eq_fderiv]
    rfl
  exact ((hQp 0 h0').2 u (by simp [u])).ne' heq

/-- With no singular set, the metrics of the model space are its smooth Riemannian metrics. -/
theorem isConeAnglePiMetric_empty_iff (G : Model k → Model k →L[ℝ] Model k →L[ℝ] ℝ) :
    IsConeAnglePiMetric k 𝓘(ℝ, Model k) (∅ : Set (Model k))
        (fun q => (G q : Model k →L[ℝ] Model k →L[ℝ] ℝ)) ↔
      ContDiff ℝ ∞ G ∧ (∀ q v w, G q v w = G q w v) ∧ ∀ q v, v ≠ 0 → 0 < G q v v := by
  have hi : 𝓘(ℝ, Model k).interior (Model k) \ ∅ = Set.univ := by
    rw [Set.sdiff_empty, ModelWithCorners.interior_eq_univ]
  refine ⟨fun h => ⟨(contMDiff_bilinearFormSection_iff G).1
      (contMDiffOn_univ.1 (hi ▸ h.contMDiffOn)), fun q v w => h.symm q (hi ▸ trivial) v w,
      fun q v hv => h.pos q (hi ▸ trivial) v hv⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨((contMDiff_bilinearFormSection_iff G).2 h1).contMDiffOn, fun q _ => h2 q,
      fun q _ => h3 q, fun p hp => hp.2.elim⟩⟩

/-- The zero form is no metric, even with no singular set. -/
theorem not_isConeAnglePiMetric_zero :
    ¬ IsConeAnglePiMetric 1 𝓘(ℝ, Model 1) (∅ : Set (Model 1))
      (fun _ => (0 : Model 1 →L[ℝ] Model 1 →L[ℝ] ℝ)) := fun h => by
  simpa using ((isConeAnglePiMetric_empty_iff 1 fun _ => 0).1 h).2.2 0 (0, 1) (by simp)

end Manifold.ConeAnglePiMetricSanity

end
