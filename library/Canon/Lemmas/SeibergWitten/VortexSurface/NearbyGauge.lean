/-
Paths near a solution of the Seiberg-Witten equations, in a given gauge on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Paths near a solution, in a given gauge

Let the path `z` of pairs on a closed three-manifold be a gauge transform of a pair `(A, φ)` on the
product with the line. A solution near `z`, up to gauge, is a gauge transform of a solution near
`(A, φ)`.

## Main result

* `SeibergWitten.VortexSurface.IsNearWithin.exists_pair`
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- A family of phases is the phase at the time zero times an exponential. -/
private theorem exists_eq_mul_exp {γ : ℝ → Y → ℂ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => γ p.1 p.2)
    (h1 : ∀ t y, ‖γ t y‖ = 1) : ∃ θ : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧ ∀ t y,
        γ t y = γ 0 y * exp (θ t y * I) ∧
          HasDerivAt (fun s => θ s y) ((γ t y)⁻¹ * deriv (fun s => γ s y) t).im t := by
  have h0 (t : ℝ) (y : Y) : γ t y ≠ 0 := norm_ne_zero_iff.1 ((h1 t y).trans_ne one_ne_zero)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => ((γ p.1 p.2)⁻¹ * deriv (fun s => γ s p.2) p.1).im := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => (γ p.1 p.2)⁻¹ :=
      (conjCLE.contDiff.comp_contMDiff hγ).congr fun p => inv_eq_conj (h1 _ _)
    exact (imCLM.contDiff.comp contDiff_mul).comp_contMDiff
      (h2.prodMk_space (contMDiff_deriv_family hγ))
  let θ (t : ℝ) (y : Y) : ℝ := t * ∫ s in (0 : ℝ)..1,
    ((γ (t * s) y)⁻¹ * deriv (fun s => γ s y) (t * s)).im
  have hθ (t : ℝ) (y : Y) :
      HasDerivAt (fun s => θ s y) ((γ t y)⁻¹ * deriv (fun s => γ s y) t).im t := by
    have h2 : Continuous fun s => ((γ s y)⁻¹ * deriv (fun s => γ s y) s).im :=
      hc.continuous.comp (continuous_id.prodMk continuous_const)
    refine (intervalIntegral.integral_hasDerivAt_right (h2.intervalIntegrable 0 t)
      (h2.stronglyMeasurableAtFilter _ _) h2.continuousAt).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
    simpa [θ] using intervalIntegral.smul_integral_comp_mul_left
      (f := fun s => ((γ s y)⁻¹ * deriv (fun s => γ s y) s).im) (a := 0) (b := 1) (c := t)
  refine ⟨θ, contMDiff_fst.mul (contMDiff_integral_scaled hc), fun t y => ⟨?_, hθ t y⟩⟩
  have h2 (t : ℝ) : HasDerivAt (fun s => γ s y) (deriv (fun s => γ s y) t) t :=
    ((hγ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t).hasDerivAt
  have h3 (t : ℝ) := (h2 t).fun_mul ((hθ t y).ofReal_comp.fun_neg.mul_const I).cexp
  have h4 := eq_of_im_inv_mul_deriv_eq_zero (s := Set.univ)
    (f := fun s => γ s y * exp (-(θ s y : ℂ) * I))
    (fun t _ => (h3 t).differentiableAt.differentiableWithinAt)
    (fun t => by rw [norm_mul, h1, one_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]) isOpen_univ
    isPreconnected_univ (fun t _ => by
      have h5 : exp (-(θ t y : ℂ) * I) ≠ 0 := exp_ne_zero _
      have h6 : (γ t y * exp (-(θ t y : ℂ) * I))⁻¹ *
          deriv (fun s => γ s y * exp (-(θ s y : ℂ) * I)) t =
            (γ t y)⁻¹ * deriv (fun s => γ s y) t -
              ((γ t y)⁻¹ * deriv (fun s => γ s y) t).im * I := by
        rw [(h3 t).deriv]
        field_simp [h0 t y, h5]
        ring
      rw [h6]
      simp) (Set.mem_univ t) (Set.mem_univ 0)
  have h5 : θ 0 y = 0 := zero_mul _
  simp only [h5, ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one] at h4
  rw [← h4, mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ}

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **A path near a solution** of the evolution equation is, in another gauge on the product with
the line, near this solution. -/
theorem IsNearWithin.exists_pair {s : ℝ → Y → ℝ} {z z' : ℝ → MonopoleFloer.Field Y}
    (h : IsNearWithin he u s z' z)
    (hz' : IsFlowOn he u (fun t _ => (w t, 0)) Set.univ z') {A φ : ℝ → Y → ℍ[ℝ]}
    {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hz : ∀ t, z t = gaugeField he u g (gaugeField he u (fun y => exp (θ t y * I))
      (fun y => imPart (A t y), φ t))) : ∃ A' φ' : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) ∧
      (∀ t y, pathError he u w A' φ' t y = 0 ∧ ‖A' t y - A t y‖ ≤ 4 * s t y ∧
        ‖φ' t y - φ t y‖ ≤ s t y) ∧
      ∀ t, ∃ G ∈ gaugeGroup Y, gaugeField he u G (z' t) = (fun y => imPart (A' t y), φ' t) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨γ, hγ, h⟩ := h
  have hexp {f : ℝ → Y → ℝ}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => exp (f p.1 p.2 * I) :=
    ((ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hf
  -- the gauge transformation from `z'` to a path near `(A, φ)`
  let k (t : ℝ) (y : Y) : ℂ := exp ((-θ t y : ℝ) * I) * (g y)⁻¹
  have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => k p.1 p.2 :=
    contDiff_mul.comp_contMDiff ((hexp (f := fun t y => -θ t y) hθ.neg).prodMk_space
      ((inv_mem_gaugeGroup hg).1.comp contMDiff_snd))
  have hk1 (t : ℝ) (y : Y) : ‖k t y‖ = 1 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_inv, hg.2, inv_one, one_mul]
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_eq_mul_exp (γ := fun t y => γ (t, y) * k t y)
    (contDiff_mul.comp_contMDiff (hγ.prodMk_space hk)) fun t y => by
      rw [norm_mul, (h t y).1, hk1, one_mul]
  have hk' (t : ℝ) : k t ∈ gaugeGroup Y := ⟨hk.comp (contMDiff_const.prodMk contMDiff_id), hk1 t⟩
  have hγ' (t : ℝ) : (fun y => γ (t, y)) ∈ gaugeGroup Y :=
    ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun y => (h t y).1⟩
  have hG (t : ℝ) := mul_mem_gaugeGroup (hγ' t) (hk' t)
  have hΨt (t : ℝ) : (fun y => exp (Ψ t y * I)) ∈ gaugeGroup Y :=
    ⟨(hexp hΨ).comp (contMDiff_const.prodMk contMDiff_id), fun y => norm_exp_ofReal_mul_I _⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ → MonopoleFloer.Field Y, z₀ = fun t =>
    gaugeField he u (fun y => γ (0, y) * k 0 y) (z' t) := ⟨_, rfl⟩
  have hz0 : IsFlowOn he u (fun t _ => (w t, 0)) Set.univ z₀ := by
    rw [hz₀]
    exact hz'.gaugeField hu hu0 (hG 0) fun t _ x _ =>
      Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  -- the transform of `z` is `(A, φ)`
  have hθt (t : ℝ) : (fun y => exp (θ t y * I)) ∈ gaugeGroup Y :=
    ⟨(hexp hθ).comp (contMDiff_const.prodMk contMDiff_id), fun y => norm_exp_ofReal_mul_I _⟩
  have hg0 (y : Y) : g y ≠ 0 := norm_ne_zero_iff.1 ((hg.2 y).trans_ne one_ne_zero)
  have h1 (t : ℝ) : gaugeField he u (k t) (z t) = (fun y => imPart (A t y), φ t) := by
    have h2 (y : Y) : exp (θ t y * I) * (g y * k t y) = 1 := by
      rw [mul_left_comm (g y), mul_inv_cancel₀ (hg0 y), mul_one, ← exp_add, ofReal_neg, neg_mul,
        add_neg_cancel, exp_zero]
    rw [hz, gaugeField_gaugeField hu0 (hk' t) hg,
      gaugeField_gaugeField hu0 (mul_mem_gaugeGroup hg (hk' t)) (hθt t)]
    simp only [h2, gaugeField_one]
  have h2 (t : ℝ) : gaugeField he u (fun y => exp (Ψ t y * I)) (z₀ t) =
      gaugeField he u (k t) (gaugeField he u (fun y => γ (t, y)) (z' t)) := by
    rw [hz₀, gaugeField_gaugeField hu0 (hΨt t) (hG 0), gaugeField_gaugeField hu0 (hk' t) (hγ' t)]
    simp only [← (hΨ' t _).1]
  have h3 (t : ℝ) (y : Y) (i : Fin 3) : imPart (imQ ((z₀ t).1 y) - 2 * pathGradient e Ψ t y) i =
      (gaugeField he u (fun y => exp (Ψ t y * I)) (z₀ t)).1 y i := by
    rw [gaugeField_exp_fst (IsSmoothFunctionFamily.contMDiff hΨ t), pathGradient_eq, two_mul]
    fin_cases i <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK, two_mul]
  refine ⟨fun t y => imQ ((z₀ t).1 y) - 2 * pathGradient e Ψ t y, fun t y =>
    spinorSMul (direction he u y) (exp (Ψ t y * I)) ((z₀ t).2 y), ?_, ?_, fun t y => ⟨?_, ?_, ?_⟩,
    fun t => ⟨_, hG t, ?_⟩⟩
  · exact (imQCLM.contMDiff.comp hz0.1.1).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ] 2).contMDiff.comp (contMDiff_pathGradient he hΨ))
  · exact (isSmoothFamily_gaugeField he hu hu0 hz0.1 (hexp hΨ) fun t y => norm_exp_ofReal_mul_I _).2
  · rw [pathError_gauge hu hu0 w (imQCLM.contMDiff.comp hz0.1.1) hz0.1.2 hΨ,
      pathError_eq_zero_of_flow hz0.1 (hz0.2 t (Set.mem_univ t))]
    simp [spinorSMul]
  · obtain ⟨-, h5, h6, -⟩ := h t y
    have hs : 0 ≤ s t y := (norm_nonneg _).trans h5
    obtain ⟨q, hq⟩ : ∃ q, q = imQ ((z₀ t).1 y) - 2 * pathGradient e Ψ t y - A t y := ⟨_, rfl⟩
    have h7 (i : Fin 3) : |imPart q i| ≤ s t y := by
      have h8 : imPart q i = (gaugeField he u (fun y => γ (t, y)) (z' t)).1 y i - (z t).1 y i := by
        have h9 := congrFun (congrFun (congrArg Prod.fst (h1 t)) y) i
        have h10 : imPart q i = imPart (imQ ((z₀ t).1 y) - 2 * pathGradient e Ψ t y) i -
            imPart (A t y) i := by
          rw [hq]
          fin_cases i <;> rfl
        rw [h10, h3, h2, ← show _ = imPart (A t y) i from h9]
        exact sub_sub_sub_cancel_right _ _ _
      rw [h8]
      exact (norm_le_pi_norm _ i).trans h6
    have h8 : |q.re| ≤ 2 * s t y := by
      have hγ0 : γ (t, y) ≠ 0 := norm_ne_zero_iff.1 ((h t y).1.trans_ne one_ne_zero)
      have hk0 : k t y ≠ 0 := norm_ne_zero_iff.1 ((hk1 t y).trans_ne one_ne_zero)
      have h9 : HasDerivAt (fun s => θ s y) ((A t y).re / 2) t := by
        rw [← hθA]
        exact ((hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
          t).hasDerivAt
      have h10 : HasDerivAt (fun s => k s y) (k t y * ((-((A t y).re / 2) : ℝ) * I)) t := by
        refine ((h9.fun_neg.ofReal_comp.mul_const I).cexp.mul_const (g y)⁻¹).congr_deriv ?_
        ring
      have h11 : HasDerivAt (fun s => γ (s, y)) (deriv (fun s => γ (s, y)) t) t :=
        ((hγ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
          t).hasDerivAt
      have h12 : (γ (t, y) * k t y)⁻¹ * deriv (fun s => γ (s, y) * k s y) t =
          (γ (t, y))⁻¹ * deriv (fun s => γ (s, y)) t + (-((A t y).re / 2) : ℝ) * I := by
        rw [(h11.fun_mul h10).deriv]
        field_simp
      have h13 : q.re = -2 * ((γ (t, y))⁻¹ * deriv (fun s => γ (s, y)) t).im := by
        rw [hq, pathGradient_eq, (hΨ' t y).2.deriv, h12, add_im, im_ofReal_mul, I_im, mul_one,
          two_mul, Quaternion.re_sub, Quaternion.re_sub, Quaternion.re_add, Quaternion.re_add,
          Quaternion.re_coe, imQ_re, imQ_re]
        ring
      rw [h13, abs_mul, abs_neg, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans ?_) zero_le_two
      rwa [norm_mul, norm_inv, (h t y).1, inv_one, one_mul]
    have h9 := sq_le_sq' (abs_le.1 h8).1 (abs_le.1 h8).2
    have h10 (i : Fin 3) := sq_le_sq' (abs_le.1 (h7 i)).1 (abs_le.1 (h7 i)).2
    have h11 : ‖q‖ ^ 2 = q.re ^ 2 + imPart q 0 ^ 2 + imPart q 1 ^ 2 + imPart q 2 ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      rfl
    rw [← hq]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [h10 0, h10 1, h10 2]
  · refine le_trans (le_of_eq ?_) (h t y).2.2.2
    have h5 := congrFun (congrArg Prod.snd (h2 t)) y
    have h6 : (gaugeField he u (k t) (z t)).2 y = φ t y := congrFun (congrArg Prod.snd (h1 t)) y
    change ‖(gaugeField he u (fun y => exp (Ψ t y * I)) (z₀ t)).2 y - φ t y‖ = _
    rw [h5, ← h6]
    refine (congrArg norm (sub_mul _ _ _).symm).trans
      (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hk1 t y) _)
  · rw [← gaugeField_gaugeField hu0 (hk' t) (hγ' t), ← h2]
    exact Prod.ext (funext fun y => funext fun i => (h3 t y i).symm) rfl

end SeibergWitten.VortexSurface
