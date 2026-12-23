/-
A function on a handle that decreases along the field like the square of a coordinate.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise

/-!
# A square that decreases along the lines of a handle

The lines of a handle approach the plane `p 2 = 0`, which is invariant. So the square of the
distance from this plane decreases along the field, up to a factor. In the neck this factor is such
that the function is nearly the square of the number of the line.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.exists_abs_vector_le`: near the plane the field is nearly
  tangent to it.
* `SeibergWitten.HeegaardPlug.Handle.exists_square`: the function.
-/

open Metric Set
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The factor of the square, as a function of the square of the distance from the axis. -/
private theorem exists_profile {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ Θ ψ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ Monotone Θ ∧ (∀ s, Θ s ∈ Icc 0 1) ∧ (∀ s ≤ a, Θ s = 0) ∧
      (∀ s, b ≤ s → Θ s = 1 ∧ ψ s = s ^ 2 * (1 + 1 / (1 + s))) ∧ ContDiffOn ℝ ∞ ψ (Ioi (-1)) ∧
      (∀ s ∈ Icc 0 a, 1 ≤ ψ s) ∧ ∀ s, 0 ≤ s → 0 < ψ s ∧ 0 < 4 * ψ s - 2 * s * deriv ψ s := by
  set Θ : ℝ → ℝ := fun s => Real.smoothTransition ((s - a) / (b - a)) with hΘ
  have hba : 0 < b - a := sub_pos.2 hab
  have hΘs : ContDiff ℝ ∞ Θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hΘm : Monotone Θ := fun s t hst => Real.smoothTransition.monotone (by gcongr)
  have hΘ01 (s : ℝ) : Θ s ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hΘ0 (s : ℝ) (hs : s ≤ a) : Θ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
  have hΘ1 (s : ℝ) (hs : b ≤ s) : Θ s = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith))
  have h0 (s : ℝ) (hs : 0 ≤ s) : 0 < s ^ 2 + 1 - Θ s := by
    rcases hs.eq_or_lt with rfl | hs
    · rw [hΘ0 0 ha.le]
      norm_num
    · nlinarith [(hΘ01 s).2]
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun s => (s ^ 2 + 1 - Θ s) * (1 + 1 / (1 + s)))
      ((2 * s - deriv Θ s) * (1 + 1 / (1 + s)) - (s ^ 2 + 1 - Θ s) / (1 + s) ^ 2) s := by
    have h1 := (((hasDerivAt_id s).pow 2).add_const 1).sub
      (hΘs.differentiable (by simp) s).hasDerivAt
    have h2 := ((hasDerivAt_id s).const_add 1).inv (by simp only [id]; positivity)
    refine ((h1.mul (h2.const_add 1)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · simp
      ring
    · simp
  refine ⟨Θ, fun s => (s ^ 2 + 1 - Θ s) * (1 + 1 / (1 + s)), hΘs, hΘm, hΘ01, hΘ0, fun s hs =>
    ⟨hΘ1 s hs, ?_⟩, ?_, fun s hs => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · simp [hΘ1 s hs]
  · refine ContDiffOn.mul (by fun_prop) (contDiffOn_const.add (contDiffOn_const.div (by fun_prop)
      fun s hs => ?_))
    have := mem_Ioi.1 hs
    linarith
  · have h1 : 0 ≤ 1 / (1 + s) := by
      have := hs.1
      positivity
    simp only [hΘ0 s hs.2]
    nlinarith [sq_nonneg s]
  · exact mul_pos (h0 s hs) (by positivity)
  · have h1 := hΘm.deriv_nonneg (x := s)
    have h2 : 0 < 1 + 1 / (1 + s) := by positivity
    have h3 : 0 ≤ 2 * s * (s ^ 2 + 1 - Θ s) / (1 + s) ^ 2 := by
      have := h0 s hs
      positivity
    rw [(hd s hs).deriv]
    have h4 : 4 * ((s ^ 2 + 1 - Θ s) * (1 + 1 / (1 + s))) - 2 * s * ((2 * s - deriv Θ s) *
        (1 + 1 / (1 + s)) - (s ^ 2 + 1 - Θ s) / (1 + s) ^ 2) =
        (1 + 1 / (1 + s)) * (4 * (1 - Θ s) + 2 * s * deriv Θ s) +
          2 * s * (s ^ 2 + 1 - Θ s) / (1 + s) ^ 2 := by ring
    rw [h4]
    rcases hs.eq_or_lt with rfl | hs
    · rw [hΘ0 0 ha.le]
      norm_num
    · refine add_pos_of_nonneg_of_pos (mul_nonneg h2.le (add_nonneg ?_ (by positivity))) ?_
      · linarith [(hΘ01 s).2]
      · have := h0 s hs.le
        positivity

/-- The field of a handle is smooth. -/
theorem Handle.contDiff_vector (H : Handle w d) : ContDiff ℝ ∞ fun p =>
    (show EuclideanSpace ℝ (Fin 3) from H.vector (H.field p) p) :=
  ContDiff.sum fun k _ => (contDiff_pi.1 H.contMDiff.contDiff k).smul
    (contDiffOn_univ.1 (contMDiffOn_vectorSpace_iff_contDiffOn.1 (H.isFrame.contMDiffOn k)))

/-- Near the plane `p 2 = 0` the field of a handle is nearly tangent to it. -/
theorem Handle.exists_abs_vector_le (H : Handle w d) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) B,
      |(show EuclideanSpace ℝ (Fin 3) from H.vector (H.field p) p) 2| ≤ C * |p 2| := by
  have h1 : ContDiff ℝ ∞ fun p =>
      (show EuclideanSpace ℝ (Fin 3) from H.vector (H.field p) p) 2 :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp H.contDiff_vector
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    B).exists_bound_of_continuousOn (h1.continuous_fderiv (by simp)).continuousOn
  refine ⟨|C|, abs_nonneg _, fun p hp => ?_⟩
  let q : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, 0]
  have h2 : ‖q‖ ≤ ‖p‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [q]
    positivity
  have h3 : ‖p - q‖ = |p 2| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [q]
  have h4 := (convex_closedBall 0 B).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => h1.differentiable (by simp) x) (fun x hx => (hC x hx).trans (le_abs_self C))
      (mem_closedBall_zero_iff.2 (h2.trans (mem_closedBall_zero_iff.1 hp))) hp
  rw [h3] at h4
  refine le_trans (le_of_eq ?_) h4
  have h5 := H.vector_apply_two q rfl
  simp only at h5 ⊢
  rw [h5, sub_zero, Real.norm_eq_abs]

/-- Near the origin the field of a handle approaches the plane `p 2 = 0` at the rate one. -/
theorem Handle.exists_vector_two (H : Handle w d) :
    ∃ r > 0, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      (show EuclideanSpace ℝ (Fin 3) from H.vector (H.field p) p) 2 = -p 2 := by
  have h0 : H.speed 0 < 1 := by
    have h1 := H.isRayProfile.odd 0
    rw [neg_zero] at h1
    linarith
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.isRayProfile.contDiff_length.continuous.tendsto 0).eventually (gt_mem_nhds h0))
  refine ⟨min r 1, lt_min hr one_pos, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := exists_spacePoint_eq (ball_subset_ball (min_le_right _ _) hp)
    H.tubeLength H.tubeWidth
  have h2 : H.rate q.1.re = 1 := by
    refine H.isRayProfile.rate_eq_one _ (h1 _ ?_)
    have h3 := PiLp.norm_apply_le (spacePoint q) 0
    have h4 := (lt_min_iff.1 (mem_ball_zero_iff.1 hp)).1
    exact mem_ball_zero_iff.2 (h3.trans_lt h4)
  have h3 := H.vector_spacePoint hq (⟨H.speed q.1.re, (H.rate q.1.re - deriv H.speed q.1.re) *
    q.1.im⟩, -(H.rate q.1.re * q.2))
  have h4 := H.isFlatRay.field_apply q hq
  rw [one_smul] at h4
  rw [h4]
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h3).trans ?_
  simp [spacePoint, h2]

/-- **A square that decreases in a handle**: a function like the square of the distance from the
plane `p 2 = 0` decreases along the field. In the neck it is the square of the number of the line,
up to a factor. -/
theorem Handle.exists_square (H : Handle w d) (hw : 0 < w) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f ∧
      (∀ p, H.radius (1 / 2) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 → f p =
        (π * (p 0 ^ 2 + p 1 ^ 2) * p 2 / w) ^ 2 * (1 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2)))) ∧
      (∀ p, p 2 ≠ 0 → 0 < f p ∧ fderiv ℝ f p (H.vector (H.field p) p) < 0) ∧
      ∀ B, ∃ c > 0, ∀ p ∈ closedBall 0 B, c * f p ≤ p 2 ^ 2 ∧
        c * p 2 ^ 2 ≤ -fderiv ℝ f p (H.vector (H.field p) p) ∧
        ∀ v, c * |fderiv ℝ f p v| ≤ |p 2| * ‖v‖ := by
  obtain ⟨u, hu, -, hu1, hu2, -⟩ := H.exists_rise_shell (lt_add_one H.core) 0
  set R := H.radius
  have hR0 : 0 < R 0 := H.radius_pos le_rfl
  have hR1 : R 0 ^ 2 < R (1 / 2) ^ 2 :=
    pow_lt_pow_left₀ (H.strictMono_radius (by norm_num)) hR0.le two_ne_zero
  obtain ⟨Θ, ψ, hΘ, hΘm, hΘ01, hΘ0, hΘ1, hψ, hψ1, hψ0⟩ := exists_profile (pow_pos hR0 2) hR1
  let π₀ (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let V (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := H.vector (H.field p) p
  have hV : ContDiff ℝ ∞ V := H.contDiff_vector
  let W (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 1 ^ 2
  have hW : ContDiff ℝ ∞ W := ((π₀ 0).contDiff.pow 2).add ((π₀ 1).contDiff.pow 2)
  have hW0 (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ W p := by positivity
  have hW' (p v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ W p v = 2 * (p 0 * v 0 + p 1 * v 1) := by
    have h1 := ((π₀ 0).hasFDerivAt (x := p)).pow 2 |>.add (((π₀ 1).hasFDerivAt (x := p)).pow 2)
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h1.fderiv).trans ?_
    simp [π₀]
    ring
  let U (p : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 - Θ (W p)) * (u p - 2)
  have hU : ContDiff ℝ ∞ U := (contDiff_const.sub (hΘ.comp hW)).mul (hu.sub contDiff_const)
  have hU0 (p : EuclideanSpace ℝ (Fin 3)) : U p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hΘ01 _).2) (by linarith [(abs_le.1 (hu1 p)).2])
  have hU' (p v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ U p v =
      (1 - Θ (W p)) * fderiv ℝ u p v + deriv Θ (W p) * fderiv ℝ W p v * (2 - u p) := by
    have h1 := (hΘ.differentiable (by simp) (W p)).hasDerivAt.comp_hasFDerivAt p
      (hW.differentiable (by simp) p).hasFDerivAt
    have h2 := (h1.const_sub 1).mul ((hu.differentiable (by simp) p).hasFDerivAt.sub_const 2)
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h2.fderiv).trans ?_
    simp
    ring
  have hcore {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ H.core) : W p ≤ R 0 ^ 2 := by
    have h1 : W p ≤ ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg p) (hp.trans (H.le_radius 0 le_rfl)) 2)
  have hΘ' {s : ℝ} (hs : s ≤ R 0 ^ 2) : deriv Θ s = 0 :=
    IsLocalMin.deriv_eq_zero (.of_forall fun t => (hΘ0 s hs).trans_le (hΘ01 t).1)
  have hVX {p : EuclideanSpace ℝ (Fin 3)} (hp : H.core < ‖p‖) :
      ∃ c : ℝ, 0 < c ∧ V p = c • !₂[p 0, p 1, -2 * p 2] := H.exists_vector_eq_smul hp
  have hWV {p : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : V p = c • !₂[p 0, p 1, -2 * p 2]) :
      fderiv ℝ W p (V p) = c * (2 * W p) ∧ V p 2 = c * (-2 * p 2) := by
    rw [hW', hc]
    simp [W]
    ring
  have hUV {p : EuclideanSpace ℝ (Fin 3)} (h0 : p ≠ 0) : 0 ≤ fderiv ℝ U p (V p) := by
    rw [hU']
    refine add_nonneg (mul_nonneg (sub_nonneg.2 (hΘ01 _).2) (hu2 p h0).1.le) ?_
    rcases le_or_gt ‖p‖ H.core with h1 | h1
    · rw [hΘ' (hcore h1), zero_mul, zero_mul]
    · obtain ⟨c, hc, h2⟩ := hVX h1
      rw [(hWV h2).1]
      have h3 := hΘm.deriv_nonneg (x := W p)
      have h4 := (abs_le.1 (hu1 p)).2
      have h5 := hW0 p
      exact mul_nonneg (by positivity) (by linarith)
  -- the constants
  have hW1 (p : EuclideanSpace ℝ (Fin 3)) : W p ∈ Ioi (-1 : ℝ) := neg_one_lt_zero.trans_le (hW0 p)
  have hψW : ContDiff ℝ ∞ fun p => ψ (W p) :=
    contDiffOn_univ.1 (hψ.comp hW.contDiffOn fun p _ => hW1 p)
  have hψ' : Continuous fun p => deriv ψ (W p) :=
    (hψ.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).comp_continuous hW.continuous hW1
  have hq : Continuous fun p => deriv ψ (W p) * fderiv ℝ W p (V p) :=
    hψ'.mul ((hW.continuous_fderiv (by simp)).clm_apply hV.continuous)
  obtain ⟨r, hr, hqr⟩ : ∃ r > 0, ∀ p, ‖p‖ < r →
      V p 2 = -p 2 ∧ |deriv ψ (W p) * fderiv ℝ W p (V p)| ≤ 1 := by
    have h1 : |deriv ψ (W 0) * fderiv ℝ W 0 (V 0)| < 1 := by simp [hW']
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1
      ((hq.abs.tendsto 0).eventually (gt_mem_nhds h1))
    obtain ⟨r', hr', h3⟩ := H.exists_vector_two
    exact ⟨min r r', lt_min hr hr', fun p hp => ⟨h3 p (by simpa using (lt_min_iff.1 hp).2),
      (h2 p (by simpa using (lt_min_iff.1 hp).1)).le⟩⟩
  obtain ⟨C₂, hC₂, hV2⟩ := H.exists_abs_vector_le H.core
  obtain ⟨C₃, hC₃⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    H.core).exists_bound_of_continuousOn hq.continuousOn
  obtain ⟨C₄, hC₄⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    H.core).exists_bound_of_continuousOn hψW.continuous.continuousOn
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀ > 0, ∀ p, r ≤ ‖p‖ → ‖p‖ ≤ H.core → c₀ ≤ fderiv ℝ u p (V p) := by
    obtain ⟨c₀, hc₀, h1⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) H.core).diff
      (isOpen_ball (x := 0) (ε := r))).exists_forall_le' (a := 0) ((hu.continuous_fderiv
        (by simp)).clm_apply hV.continuous).continuousOn fun p hp => (hu2 p (by
          rintro rfl
          exact hp.2 (mem_ball_self hr))).1
    exact ⟨c₀, hc₀, fun p hp hp' => h1 p ⟨by simpa using hp', by simpa using hp⟩⟩
  set a : ℝ := (2 * C₂ * |C₄| + |C₃| + 1) / c₀
  have ha : 0 < a := by positivity
  let N (p : EuclideanSpace ℝ (Fin 3)) : ℝ := -2 * p 2 * V p 2 * ψ (W p) -
    p 2 ^ 2 * (deriv ψ (W p) * fderiv ℝ W p (V p)) + a * p 2 ^ 2 * ψ (W p) * fderiv ℝ U p (V p)
  have hN1 (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ H.core) : p 2 ^ 2 ≤ N p := by
    rcases eq_or_ne p 0 with rfl | h0
    · simp [N]
    have h1 := hψ1 (W p) ⟨hW0 p, hcore hp⟩
    rcases lt_or_ge ‖p‖ r with h2 | h2
    · have h3 := (hqr p h2).1
      have h4 := (abs_le.1 (hqr p h2).2).2
      have h5 := hUV h0
      have h6 : 0 ≤ a * p 2 ^ 2 * ψ (W p) * fderiv ℝ U p (V p) := by positivity
      simp only [N, h3]
      nlinarith [sq_nonneg (p 2)]
    · have h3 := hV2 p (by simpa using hp)
      have h4 := (le_abs_self _).trans ((hC₃ p (by simpa using hp)).trans (le_abs_self C₃))
      have h5 := (le_abs_self _).trans ((hC₄ p (by simpa using hp)).trans (le_abs_self C₄))
      have h6 := hc₀' p h2 hp
      have h7 : fderiv ℝ U p (V p) = fderiv ℝ u p (V p) := by
        rw [hU', hΘ0 _ (hcore hp), hΘ' (hcore hp)]
        ring
      have h8 : a * c₀ = 2 * C₂ * |C₄| + |C₃| + 1 := div_mul_cancel₀ _ hc₀.ne'
      have k1 : 2 * (p 2 * V p 2) * ψ (W p) ≤ 2 * (C₂ * p 2 ^ 2) * |C₄| := by
        have h9 : p 2 * V p 2 ≤ C₂ * p 2 ^ 2 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, ← sq_abs]
          nlinarith [abs_nonneg (p 2)]
        exact mul_le_mul (by linarith) h5 (by linarith) (by positivity)
      have k2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (p 2))
      have k3 : a * p 2 ^ 2 * 1 * c₀ ≤ a * p 2 ^ 2 * ψ (W p) * fderiv ℝ U p (V p) := by
        rw [h7]
        gcongr
      have k4 : a * p 2 ^ 2 * 1 * c₀ = (2 * C₂ * |C₄| + |C₃| + 1) * p 2 ^ 2 := by
        rw [← h8]
        ring
      simp only [N]
      linarith
  have hN2 (p : EuclideanSpace ℝ (Fin 3)) (hp : H.core < ‖p‖) {c : ℝ} (hc : 0 < c)
      (h : V p = c • !₂[p 0, p 1, -2 * p 2]) :
      c * (4 * ψ (W p) - 2 * W p * deriv ψ (W p)) * p 2 ^ 2 ≤ N p := by
    have h1 := hUV (norm_pos_iff.1 (H.core_pos.trans hp))
    have h2 := (hψ0 (W p) (hW0 p)).1
    have h3 : 0 ≤ a * p 2 ^ 2 * ψ (W p) * fderiv ℝ U p (V p) := by positivity
    simp only [N, (hWV h).1, (hWV h).2]
    linarith
  let g (p : EuclideanSpace ℝ (Fin 3)) : ℝ := (π / w) ^ 2 * ψ (W p) * Real.exp (-a * U p)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul hψW).mul (Real.contDiff_exp.comp (contDiff_const.mul hU))
  have hf' (p v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (fun p => p 2 ^ 2 * g p) p v =
      2 * p 2 * v 2 * g p + p 2 ^ 2 * fderiv ℝ g p v := by
    have h1 := (((π₀ 2).hasFDerivAt (x := p)).pow 2).mul (hg.differentiable (by simp) p).hasFDerivAt
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h1.fderiv).trans ?_
    simp [π₀]
    ring
  have hfV (p : EuclideanSpace ℝ (Fin 3)) : -fderiv ℝ (fun p => p 2 ^ 2 * g p) p (V p) =
      (π / w) ^ 2 * Real.exp (-a * U p) * N p := by
    have h1 := ((hψ.contDiffAt (isOpen_Ioi.mem_nhds (hW1 p))).differentiableAt
      (by simp)).hasDerivAt.comp_hasFDerivAt p (hW.differentiable (by simp) p).hasFDerivAt
    have h2 := (h1.const_mul ((π / w) ^ 2)).mul
      ((hU.differentiable (by simp) p).hasFDerivAt.const_mul (-a)).exp
    have h3 : fderiv ℝ g p (V p) = _ :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (V p)) h2.fderiv
    rw [hf', h3]
    simp [N, g]
    ring
  have hg0 (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ g p := by
    have := (hψ0 (W p) (hW0 p)).1
    positivity
  have key (B : ℝ) : ∃ c > 0, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) B,
      c * (p 2 ^ 2 * g p) ≤ p 2 ^ 2 ∧ c * p 2 ^ 2 ≤ -fderiv ℝ (fun p => p 2 ^ 2 * g p) p (V p) ∧
        ∀ v, c * |fderiv ℝ (fun p => p 2 ^ 2 * g p) p v| ≤ |p 2| * ‖v‖ := by
    have hB := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) B
    obtain ⟨c₂, hc₂, h1⟩ := (hB.diff (isOpen_ball (x := 0) (ε := H.core))).exists_forall_le'
      (a := 0) hV.continuous.norm.continuousOn fun p hp => by
        refine norm_pos_iff.2 fun h2 => ?_
        have h3 := (hu2 p (by
          rintro rfl
          exact hp.2 (mem_ball_self H.core_pos))).1
        rw [show H.vector (H.field p) p = V p from rfl, h2, map_zero] at h3
        exact h3.ne rfl
    obtain ⟨m, hm, h2⟩ := hB.exists_forall_le' (a := 0) (f := fun p => 4 * ψ (W p) -
      2 * W p * deriv ψ (W p)) ((continuous_const.mul hψW.continuous).sub
        ((continuous_const.mul hW.continuous).mul hψ')).continuousOn
          fun p _ => (hψ0 (W p) (hW0 p)).2
    obtain ⟨C₅, h3⟩ := hB.exists_bound_of_continuousOn
      (f := fun p => 2 * g p + |p 2| * ‖fderiv ℝ g p‖) ((continuous_const.mul
        hg.continuous).add ((π₀ 2).continuous.abs.mul
          (hg.continuous_fderiv (by simp)).norm)).continuousOn
    set k : ℝ := (π / w) ^ 2
    have hk : 0 < k := by positivity
    set e : ℝ := min 1 (c₂ / (2 * |B| + 1) * m)
    have he : 0 < e := by positivity
    refine ⟨min (k * e) (|C₅| + 1)⁻¹, by positivity, fun p hp => ⟨?_, ?_, fun v => ?_⟩⟩
    · have h4 : g p ≤ |C₅| + 1 := by
        have h5 := (le_abs_self _).trans (h3 p hp)
        have h6 : 0 ≤ |p 2| * ‖fderiv ℝ g p‖ := by positivity
        linarith [hg0 p, le_abs_self C₅]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg (sq_nonneg _)
        (hg0 p))).trans ?_
      rw [inv_mul_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    · have h4 : e * p 2 ^ 2 ≤ N p := by
        rcases le_or_gt ‖p‖ H.core with h5 | h5
        · exact (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans (hN1 p h5)
        · obtain ⟨c, hc, h6⟩ := hVX h5
          refine le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) (sq_nonneg _))
            (hN2 p h5 hc h6)
          refine mul_le_mul ?_ (h2 p hp) hm.le hc.le
          have h7 := h1 p ⟨hp, by simpa using h5.le⟩
          have h8 : ‖(!₂[p 0, p 1, -2 * p 2] : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 * |B| + 1 := by
            have h9 : ‖(!₂[p 0, p 1, -2 * p 2] : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 * ‖p‖ := by
              rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
                EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
              simp [mul_pow]
              nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
            linarith [mem_closedBall_zero_iff.1 hp, le_abs_self B]
          rw [h6, norm_smul, Real.norm_of_nonneg hc.le] at h7
          rw [div_le_iff₀ (by positivity)]
          exact h7.trans (mul_le_mul_of_nonneg_left h8 hc.le)
      have h5 : 0 ≤ N p := (by positivity : 0 ≤ e * p 2 ^ 2).trans h4
      have h6 : 1 ≤ Real.exp (-a * U p) := Real.one_le_exp (by nlinarith [hU0 p])
      rw [hfV]
      calc min (k * e) (|C₅| + 1)⁻¹ * p 2 ^ 2 ≤ k * e * p 2 ^ 2 := by
            gcongr
            exact min_le_left _ _
        _ = k * 1 * (e * p 2 ^ 2) := by ring
        _ ≤ k * Real.exp (-a * U p) * N p := by gcongr
    · have h4 : |fderiv ℝ (fun p => p 2 ^ 2 * g p) p v| ≤ (|C₅| + 1) * (|p 2| * ‖v‖) := by
        have h5 := (le_abs_self _).trans (h3 p hp)
        have h6 := PiLp.norm_apply_le v 2
        have h7 := (fderiv ℝ g p).le_opNorm v
        rw [Real.norm_eq_abs] at h6 h7
        calc |fderiv ℝ (fun p => p 2 ^ 2 * g p) p v|
            ≤ 2 * |p 2| * |v 2| * g p + |p 2| ^ 2 * |fderiv ℝ g p v| := by
              rw [hf']
              refine (abs_add_le _ _).trans (le_of_eq ?_)
              simp [abs_mul, abs_of_nonneg (hg0 p)]
          _ ≤ 2 * |p 2| * ‖v‖ * g p + |p 2| ^ 2 * (‖fderiv ℝ g p‖ * ‖v‖) := by
            have := hg0 p
            gcongr
          _ = (2 * g p + |p 2| * ‖fderiv ℝ g p‖) * (|p 2| * ‖v‖) := by ring
          _ ≤ (|C₅| + 1) * (|p 2| * ‖v‖) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₅]) (by positivity)
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans ?_
      rw [inv_mul_le_iff₀ (by positivity)]
      exact h4
  refine ⟨fun p => p 2 ^ 2 * g p, ((π₀ 2).contDiff.pow 2).mul hg, fun p hp => ?_,
    fun p hp => ⟨?_, ?_⟩, key⟩
  · obtain ⟨h1, h2⟩ := hΘ1 (W p) hp
    simp only [g, U, h1, h2]
    simp [W]
    field_simp
  · have h1 := (hψ0 (W p) (hW0 p)).1
    positivity
  · obtain ⟨c, hc, h1⟩ := key ‖p‖
    have h2 := (h1 p (by simp)).2.1
    have h3 : 0 < c * p 2 ^ 2 := by positivity
    exact neg_pos.1 (h3.trans_le h2)

end SeibergWitten.HeegaardPlug
