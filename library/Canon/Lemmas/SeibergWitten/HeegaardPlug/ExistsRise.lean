/-
One function that increases along a handle, along a linear zero, and along all lines that leave it.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise

/-!
# Functions that increase along a handle exist

Near its zero the field of a handle has the two-form of a simple one-form, which is zero on the
field. The one-form of the handle differs from this one by a differential, which is cut off. All
other bounds hold since the sets in question are compact.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_isRise`: these functions exist.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- Near its zero the one-form of a handle is, up to a differential, one that is zero on the
field. -/
private theorem Handle.exists_gauge (H : Handle w d) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f (ball 0 1) ∧
      ∀ p ∈ ball 0 1, ∀ y : EuclideanSpace ℝ (Fin 3), H.form p (fun _ => y) - fderiv ℝ f p y =
        -(p 2 * (H.field p 0 * y 1 - H.field p 1 * y 0)) := by
  have hX (i : Fin 3) : ContDiff ℝ ∞ fun p => H.field p i := contDiff_pi.1 H.contMDiff.contDiff i
  let π (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨κ, hκ, hκ'⟩ := exists_oneForm
    (h := fun p => ![p 2 * H.field p 1, -(p 2 * H.field p 0), 0]) (contDiff_pi.2 fun i => by
      fin_cases i
      · exact (π 2).contDiff.mul (hX 1)
      · exact ((π 2).contDiff.mul (hX 0)).neg
      · exact contDiff_const)
  replace hκ' (p v : EuclideanSpace ℝ (Fin 3)) :
      κ p (fun _ => v) = -(p 2 * (H.field p 0 * v 1 - H.field p 1 * v 0)) := by
    refine (hκ' p v).trans ((Matrix.vec3_dotProduct _ _).trans ?_)
    simp
    ring
  have hκs := (isSmoothForm_self_iff κ).1 hκ
  -- both forms have the same derivative
  have h1 (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 1) : H.field p =
      ![H.speed (p 0), (H.rate (p 0) - deriv H.speed (p 0)) * p 1, -(H.rate (p 0) * p 2)] := by
    obtain ⟨q, hq, rfl⟩ := exists_spacePoint_eq hp H.tubeLength H.tubeWidth
    rw [H.isFlatRay.field_apply q hq, one_smul]
    rfl
  have h2 (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 1) (a v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun p => κ p ![v]) p a =
        -(a 2 * (H.field p 0 * v 1 - H.field p 1 * v 0) + p 2 * (deriv H.speed (p 0) * a 0 * v 1 -
          (deriv (fun t => H.rate t - deriv H.speed t) (p 0) * a 0 * p 1 +
            (H.rate (p 0) - deriv H.speed (p 0)) * a 1) * v 0)) := by
    have h3 : (fun p => κ p ![v]) =ᶠ[𝓝 p] fun p => -(p 2 * (H.speed (p 0) * v 1 -
        (H.rate (p 0) - deriv H.speed (p 0)) * p 1 * v 0)) := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq
      refine (congrArg (κ q) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)).trans
        ((hκ' q v).trans ?_)
      rw [h1 q hq]
      simp
    have hk := H.isRayProfile.contDiff_length
    have h4 := (hk.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p (π 0).hasFDerivAt
    have h5 : Differentiable ℝ fun t => H.rate t - deriv H.speed t :=
      (H.isRayProfile.contDiff_rate.differentiable (by simp)).sub
        ((contDiff_infty_iff_deriv.1 hk).2.differentiable (by simp))
    have h6 := (h5 (p 0)).hasDerivAt.comp_hasFDerivAt p (π 0).hasFDerivAt
    have h7 := ((π 2).hasFDerivAt.mul ((h4.mul_const (v 1)).sub
      ((h6.mul (π 1).hasFDerivAt).mul_const (v 0)))).neg
    rw [h3.fderiv_eq]
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L a) h7.fderiv).trans ?_
    rw [h1 p hp]
    simp [π]
    ring
  let f := OpenPartialHomeomorph.ofSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) isOpen_ball
  have hf (p a : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) (𝓡 3) f p a = a :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L a) mfderiv_id
  obtain ⟨ψ, hψ, hψ'⟩ := IsSmoothChart.exists_potential (f := f) ⟨contMDiffOn_id, contMDiffOn_id⟩
    (convex_ball 0 1) H.isSmoothForm hκs fun p hp a b => by
      have h3 (a : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) (𝓡 3) f p a = ∑ k, a k • H.frame k p :=
        (hf p a).trans ((Finset.sum_congr rfl fun k _ =>
          congrArg (a k • ·) (H.frame_eq_single hp k)).trans (sum_smul_single a)).symm
      refine (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => extDeriv (𝓡 3) H.form p ![x, y])
        (h3 a) (h3 b)).trans ((H.extDeriv_apply p a.ofLp b.ofLp).trans (Eq.trans ?_
          ((extDeriv_oneForm_apply (hκs.differentiable (by simp) p) a b).trans
            (congrArg₂ (· - ·) (h2 p hp a b) (h2 p hp b a))).symm))
      rw [h1 p hp, cross_apply, Matrix.vec3_dotProduct]
      simp
      ring
  refine ⟨ψ, hψ, fun p hp y => ?_⟩
  refine sub_eq_of_eq_add' ((congrArg (H.form p) (funext fun _ => hf p y)).symm.trans
    ((hψ' p hp y).trans (congrArg (_ + ·) (hκ' p y))))

/-- Functions that increase along a handle exist. -/
theorem Handle.exists_isRise (H : Handle w d) {l : ℝ} (hl : H.core < l) (C₀ : ℝ) :
    ∃ h e r C, 0 < r ∧ r < 1 ∧ H.IsRise l C₀ h e r C := by
  obtain ⟨h, hh, h0, h1, h2, c, hc, h3⟩ := H.exists_rise_shell hl C₀
  obtain ⟨f, hf, hf'⟩ := H.exists_gauge
  obtain ⟨ρ, hρ, hρ1, hρc⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ρ ≤ H.core :=
    ⟨min 1 H.core, lt_min one_pos H.core_pos, min_le_left _ _, min_le_right _ _⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  have hχ (p : EuclideanSpace ℝ (Fin 3)) (hp : ρ / 2 < ‖p‖) : (fun p => χ p * f p) =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
    simp [χ.zero_of_le_dist (x := q) (by simpa using (le_of_lt hq))]
  have he : ContDiff ℝ ∞ fun p => χ p * f p := contDiff_iff_contDiffAt.2 fun p => by
    rcases lt_or_ge ‖p‖ 1 with hp | hp
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds (by simpa using hp)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hχ p (by linarith))
  -- the bounds in the ball
  have key (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hV : Continuous V)
      (hV0 : ∀ p, p ≠ 0 → 0 < fderiv ℝ h p (V p)) :
      ∃ C, ∀ p, ρ / 4 ≤ ‖p‖ → ‖p‖ ≤ H.core →
        |H.form p (fun _ => V p) - fderiv ℝ (fun p => χ p * f p) p (V p)| +
          |p 2 * (p 0 * V p 1 - p 1 * V p 0)| ≤ C * fderiv ℝ h p (V p) := by
    have h4 : Continuous fun p => H.form p fun _ => V p :=
      ((isSmoothForm_self_iff H.form).1 H.isSmoothForm).continuous.eval (continuous_pi fun _ => hV)
    have h5 := (he.continuous_fderiv (by simp)).clm_apply hV
    have h6 (i : Fin 3) := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have h7 := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) H.core).diff
      (isOpen_ball (x := 0) (ε := ρ / 4))
    have h8 {p : EuclideanSpace ℝ (Fin 3)} (hp : ρ / 4 ≤ ‖p‖) : 0 < fderiv ℝ h p (V p) :=
      hV0 p (norm_pos_iff.1 (hp.trans_lt' (by positivity)))
    obtain ⟨C, hC⟩ := h7.exists_bound_of_continuousOn ((((h4.sub h5).abs.add
      ((h6 2).mul (((h6 0).mul ((h6 1).comp hV)).sub ((h6 1).mul ((h6 0).comp hV)))).abs
        ).continuousOn.div ((hh.continuous_fderiv (by simp)).clm_apply hV).continuousOn
          fun p hp => (h8 (by simpa using hp.2)).ne'))
    exact ⟨C, fun p hp hp' => (div_le_iff₀ (h8 hp)).1 ((le_abs_self _).trans
      (hC p ⟨by simpa using hp', by simpa using hp⟩))⟩
  have hV : Continuous fun p => (show EuclideanSpace ℝ (Fin 3) from H.vector (H.field p) p) :=
    continuous_finsetSum _ fun k _ => (contDiff_pi.1 H.contMDiff.contDiff k).continuous.smul
      (contDiffOn_univ.1 (contMDiffOn_vectorSpace_iff_contDiffOn.1
        (H.isFrame.contMDiffOn k))).continuous
  obtain ⟨C₁, hC₁⟩ := key _ hV fun p hp => (h2 p hp).1
  obtain ⟨C₂, hC₂⟩ := key (fun p => !₂[p 0, p 1, -2 * p 2]) (by fun_prop) fun p hp => (h2 p hp).2
  set C₃ := (C₀ ^ 2 + 2 * |C₀| ^ 3) / c
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨h, fun p => χ p * f p, ρ / 4, |C₁| + |C₂| + C₃, by positivity, by linarith, hh, he, h0,
    h1, h2, fun p hp => (hχ p (by linarith)).eq_of_nhds, fun p hp y => ?_, fun p hp hp' y hy => ?_,
      fun p hp y hy => ?_⟩
  · have h4 : (fun p => χ p * f p) =ᶠ[𝓝 p] f := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := p)
        (by simpa [χ] using (by linarith : ‖p‖ < ρ / 3))] with q hq
      simp [hq]
    rw [h4.fderiv_eq, hf' p (by simpa using (by linarith : ‖p‖ < 1))]
  · have h4 : p ≠ 0 := norm_pos_iff.1 (hp.trans_lt' (by positivity))
    rcases hy with rfl | rfl
    · refine (hC₁ p hp hp').trans (mul_le_mul_of_nonneg_right ?_ (h2 p h4).1.le)
      linarith [le_abs_self C₁, abs_nonneg C₂, hC₃0]
    · refine (hC₂ p hp hp').trans (mul_le_mul_of_nonneg_right ?_ (h2 p h4).2.le)
      linarith [le_abs_self C₂, abs_nonneg C₁, hC₃0]
  · have h4 := h3 p hp y hy
    refine ⟨hc.trans_le h4, ?_⟩
    have h5 (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |q i| ≤ ‖q‖ := PiLp.norm_apply_le q i
    have hC : 0 ≤ C₀ := (norm_nonneg p).trans hp.1
    have h6 {q q' : EuclideanSpace ℝ (Fin 3)} {i j : Fin 3} (hq : ‖q‖ ≤ C₀) (hq' : ‖q'‖ ≤ C₀) :
        |q i * q' j| ≤ C₀ * C₀ := by
      rw [abs_mul]
      exact mul_le_mul ((h5 q i).trans hq) ((h5 q' j).trans hq') (abs_nonneg _) hC
    have h7 : |p 2 * (p 0 * y 1 - p 1 * y 0)| ≤ C₀ * (C₀ * C₀ + C₀ * C₀) := by
      rw [abs_mul]
      exact mul_le_mul ((h5 p 2).trans hp.1) ((abs_sub _ _).trans (add_le_add (h6 hp.1 hy.norm_le)
        (h6 hp.1 hy.norm_le))) (abs_nonneg _) hC
    have h8 : C₃ * c = C₀ ^ 2 + 2 * |C₀| ^ 3 := div_mul_cancel₀ _ hc.ne'
    have h9 : C₀ ^ 2 + 2 * |C₀| ^ 3 ≤ (|C₁| + |C₂| + C₃) * fderiv ℝ h p y := by
      rw [← h8]
      exact mul_le_mul (by linarith [abs_nonneg C₁, abs_nonneg C₂]) h4 hc.le (by positivity)
    rw [abs_of_nonneg hC] at h9
    nlinarith [mul_le_mul_of_nonneg_left hy.norm_le hC]

end SeibergWitten.HeegaardPlug
