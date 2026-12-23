/-
Derivatives in the flat coordinates of a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# Derivatives in a tube

A linear tube about an elliptic orbit turns with a constant speed, so the product of the line with
the tube has flat coordinates. We write the derivatives along the frame in these coordinates, for
both ends of the line.

## Main definitions

* `SeibergWitten.VortexEnd.endPoint`, `SeibergWitten.VortexEnd.endVector`: the coordinates of points
  and of tangent vectors.

## Main results

* `SeibergWitten.VortexEnd.pathDeriv_tube_eq`: the derivatives in the coordinates.
* `SeibergWitten.VortexEnd.norm_pathDerivs_tube_le`: the second derivatives.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The flat coordinates of a point of the tube, at the end `ς` of the line. -/
def endPoint (ν ς s : ℝ) (p : ℝ × ℂ) : ℂ × ℂ := (ς * ⟨s, p.1⟩, exp (-(ν * p.1 * I)) * p.2)

/-- The components of a tangent vector in the flat coordinates, at the time `t` of the orbit. -/
def endVector (ν ς t : ℝ) (h : ℍ[ℝ]) : ℂ × ℂ :=
  (ς * ⟨h.re, h.imI⟩, exp (-(ν * t * I)) * ⟨h.imJ, h.imK⟩)

variable {ν ς s t : ℝ} {p : ℝ × ℂ}

/-- The length of a tangent vector in the flat coordinates. -/
theorem norm_endVector_le (hς : |ς| = 1) (h : ℍ[ℝ]) :
    ‖(endVector ν ς t h).1‖ ≤ ‖h‖ ∧ ‖(endVector ν ς t h).2‖ ≤ ‖h‖ := by
  have h1 : ‖h‖ ^ 2 = h.re ^ 2 + h.imI ^ 2 + h.imJ ^ 2 + h.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 (x y : ℝ) (hxy : x ^ 2 + y ^ 2 ≤ ‖h‖ ^ 2) : ‖(⟨x, y⟩ : ℂ)‖ ≤ ‖h‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg h)
    rw [← normSq_eq_norm_sq, normSq_apply]
    linarith
  constructor
  · rw [endVector, norm_mul, norm_real, Real.norm_eq_abs, hς, one_mul]
    exact h2 _ _ (by nlinarith)
  · rw [endVector, norm_mul, ← neg_mul, ← neg_mul, ← ofReal_neg, ← ofReal_mul,
      norm_exp_ofReal_mul_I, one_mul]
    exact h2 _ _ (by nlinarith)

/-- The derivative of a function of the flat coordinates. -/
theorem fderiv_comp_endPoint {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℂ × ℂ → W}
    (hN : DifferentiableAt ℝ N (endPoint ν ς s p)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => N (endPoint ν ς q.1 q.2)) (s, p) ∧
      ∀ d : ℝ × ℝ × ℂ, fderiv ℝ (fun q : ℝ × ℝ × ℂ => N (endPoint ν ς q.1 q.2)) (s, p) d =
        fderiv ℝ N (endPoint ν ς s p)
          (ς * ⟨d.1, d.2.1⟩, exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2)) := by
  have h1 (q : ℝ × ℝ × ℂ) : endPoint ν ς q.1 q.2 =
      (ς * (flatPoint ν 1 q.1 q.2).1, (flatPoint ν 1 q.1 q.2).2) := by
    rw [endPoint, flatPoint, ofReal_one, one_mul]
  have h2 : HasFDerivAt (fun c : ℂ × ℂ => ((ς * c.1, c.2) : ℂ × ℂ))
      (((ς : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ))
      (flatPoint ν 1 s p) := (hasFDerivAt_fst.const_mul (ς : ℂ)).prodMk hasFDerivAt_snd
  have h3 := HasFDerivAt.comp (flatPoint ν 1 s p) (f := fun c : ℂ × ℂ => ((ς * c.1, c.2) : ℂ × ℂ))
    (h1 (s, p) ▸ hN.hasFDerivAt) h2
  obtain ⟨h4, h5⟩ := fderiv_comp_flatPoint h3.differentiableAt
  simp only [h1]
  refine ⟨h4, fun d => (h5 d).trans ?_⟩
  rw [h3.fderiv, h1 (s, p)]
  simp

/-- The derivative of a derivative in a direction that turns with the tube. -/
theorem norm_fderiv_endVector_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℂ × ℂ → W} {c : ℂ × ℂ} (hς : |ς| = 1) (hN : ContDiffAt ℝ 2 N c) (h : ℍ[ℝ]) :
    DifferentiableAt ℝ (fun c => fderiv ℝ N c (endVector ν ς (ς * c.1.im) h)) c ∧ ∀ x,
      ‖fderiv ℝ (fun c => fderiv ℝ N c (endVector ν ς (ς * c.1.im) h)) c x -
        fderiv ℝ (fderiv ℝ N) c x (endVector ν ς (ς * c.1.im) h)‖ ≤
          |ν| * ‖fderiv ℝ N c‖ * ‖h‖ * ‖x‖ := by
  set L : ℂ × ℂ →L[ℝ] ℂ := ofRealCLM ∘L (ς • (imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ))
  have h1 : HasFDerivAt (fun c : ℂ × ℂ => endVector ν ς (ς * c.1.im) h) _ c :=
    (hasFDerivAt_const _ c).prodMk
      ((((L.hasFDerivAt.const_mul (ν : ℂ)).mul_const I).fun_neg.cexp).mul_const _)
  have h2 := ((hN.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply h1
  refine ⟨h2.differentiableAt, fun x => ?_⟩
  have h3 : ‖(⟨h.imJ, h.imK⟩ : ℂ)‖ ≤ ‖h‖ := by
    simpa [endVector] using (norm_endVector_le (ν := ν) (t := 0) hς h).2
  have h4 : ‖exp (-(ν * L c * I))‖ = 1 := by
    rw [← neg_mul, ← norm_exp_ofReal_mul_I (-(ν * (ς * c.1.im)))]
    congr 3
    simp [L]
  have h5 : ‖L x‖ ≤ ‖x‖ := by
    have h6 : L x = ((ς * x.1.im : ℝ) : ℂ) := rfl
    rw [h6, norm_real, Real.norm_eq_abs, abs_mul, hς, one_mul]
    exact (abs_im_le_norm _).trans (norm_fst_le x)
  rw [h2.fderiv, add_apply, ContinuousLinearMap.flip_apply, add_sub_cancel_right,
    ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simp only [ContinuousLinearMap.prod_apply, zero_apply, smul_apply, neg_apply, Prod.norm_mk,
    norm_zero, norm_smul, norm_neg, h4, norm_I, one_mul]
  rw [max_eq_right (by positivity), norm_real, Real.norm_eq_abs]
  have h6 := mul_le_mul h3 (mul_le_mul_of_nonneg_left h5 (abs_nonneg ν)) (by positivity)
    (norm_nonneg h)
  exact (mul_le_mul_of_nonneg_left h6 (norm_nonneg (fderiv ℝ N c))).trans_eq (by ring)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → Y → W} {N : ℂ × ℂ → W}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius)

include he hν hp

/-- **The derivatives in a tube** in the flat coordinates. -/
theorem pathDeriv_tube_eq (hF : ∀ᶠ q in 𝓝 (s, p), F q.1 (T q.2) = N (endPoint ν ς q.1 q.2))
    (hN : DifferentiableAt ℝ N (endPoint ν ς s p)) (h : ℍ[ℝ]) :
    VortexSurface.pathDeriv e F s (T p) h =
      fderiv ℝ N (endPoint ν ς s p) (endVector ν ς p.1 h) := by
  obtain ⟨h1, h2⟩ := fderiv_comp_endPoint hN
  have hF' : (fun q : ℝ × ℝ × ℂ => F q.1 (T q.2)) =ᶠ[𝓝 (s, p)]
    fun q => N (endPoint ν ς q.1 q.2) := hF
  have h3 := h1.congr_of_eventuallyEq hF'
  rw [VortexSurface.pathDeriv, deriv_eq_fderiv h3]
  simp only [frameDeriv_eq_fderiv he hp h3, hF'.fderiv_eq, ← map_smul, ← map_add, h2,
    LinearTube.field, hν, flow]
  congr 1
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;> simp [endVector, mul_comm]
  · have h4 : (⟨h.imJ, h.imK⟩ : ℂ) = h.imJ + h.imK * I := by apply Complex.ext <;> simp
    simp [endVector, h4]
    ring

/-- **The second derivatives in a tube.** -/
theorem norm_pathDerivs_tube_le (hς : ς = 1 ∨ ς = -1)
    (hF : ∀ᶠ q in 𝓝 (s, p), F q.1 (T q.2) = N (endPoint ν ς q.1 q.2))
    (hN : ContDiffAt ℝ 2 N (endPoint ν ς s p)) (i j : Fin 4) :
    ‖pathDerivs e F [i, j] s (T p)‖ ≤ ‖fderiv ℝ (fderiv ℝ N) (endPoint ν ς s p)‖ +
      |ν| * ‖fderiv ℝ N (endPoint ν ς s p)‖ := by
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have h1 (q : ℝ × ℝ × ℂ) : ς * (endPoint ν ς q.1 q.2).1.im = q.2.1 := by
    rcases hς with rfl | rfl <;> simp [endPoint]
  have h2 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), VortexSurface.pathDeriv e F q.1 (T q.2) (unit j) =
      fderiv ℝ N (endPoint ν ς q.1 q.2)
        (endVector ν ς (ς * (endPoint ν ς q.1 q.2).1.im) (unit j)) := by
    have h3 : ∀ᶠ c in 𝓝 (endPoint ν ς s p), DifferentiableAt ℝ N c :=
      (hN.eventually (by simp)).mono fun c h => h.differentiableAt (by simp)
    have h4 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖q.2.2‖ < T.radius :=
      (continuous_snd.snd.norm.continuousAt (x := (s, p))).eventually_lt_const hp
    filter_upwards [hF.eventually_nhds, (fderiv_comp_endPoint (N := id)
      differentiableAt_id).1.continuousAt.eventually h3, h4] with q q1 q2 q3
    rw [h1, pathDeriv_tube_eq he hν q3 q1 q2]
  obtain ⟨h3, h4⟩ := norm_fderiv_endVector_sub_le (ν := ν) hς1 hN (unit j)
  have h5 := h4 (endVector ν ς p.1 (unit i))
  have h6 (t : ℝ) (k : Fin 4) := norm_endVector_le (ν := ν) (t := t) hς1 (unit k)
  simp only [norm_unit, mul_one] at h5 h6
  have h7 (t : ℝ) (k : Fin 4) : ‖endVector ν ς t (unit k)‖ ≤ 1 := max_le (h6 t k).1 (h6 t k).2
  refine (congrArg norm (pathDeriv_tube_eq he hν hp h2 h3 (unit i))).trans_le
    ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add ?_ (h5.trans ?_)))
  · refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (h7 _ i) (norm_nonneg _) (h7 _ j))
  · exact mul_le_of_le_one_right (by positivity) (h7 _ i)

end SeibergWitten.VortexEnd
