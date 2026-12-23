import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# The one-form of a handle near its plane

The field of a handle is tangent to the plane `p 2 = 0`, so its one-form is closed there. Up to a
differential with compact support it vanishes on the plane, and it is small near it.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_primitive`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Functions on three-space that are locally constant off a cylinder are constant there. -/
theorem eq_of_hasFDerivAt_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ p : EuclideanSpace ℝ (Fin 3), r < ‖(⟨p 0, p 1⟩ : ℂ)‖ →
      HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : r < ‖(⟨p 0, p 1⟩ : ℂ)‖) (hq : r < ‖(⟨q 0, q 1⟩ : ℂ)‖) :
    f p = f q := by
  let Φ (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
    !₂[x.1 * Real.cos x.2.1, x.1 * Real.sin x.2.1, x.2.2]
  have hΦ : Differentiable ℝ Φ := by
    refine differentiable_euclidean.2 fun i => ?_
    fin_cases i <;> simp [Φ] <;> fun_prop
  have h1 (p : EuclideanSpace ℝ (Fin 3)) :
      Φ (‖(⟨p 0, p 1⟩ : ℂ)‖, arg ⟨p 0, p 1⟩, p 2) = p := by
    ext i
    fin_cases i <;> simp [Φ, norm_mul_cos_arg, norm_mul_sin_arg]
  have h2 (x : ℝ × ℝ × ℝ) (hx : x.1 ∈ Ioi r) : HasFDerivAt (f ∘ Φ) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) x := by
    have h3 := (hf (Φ x) ?_).comp x (hΦ x).hasFDerivAt
    · simpa using h3
    · have h4 : (⟨(Φ x) 0, (Φ x) 1⟩ : ℂ) = x.1 * exp (x.2.1 * I) := by
        apply Complex.ext <;> simp [Φ, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      rw [h4, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hr.trans_lt hx)]
      exact hx
  have h3 := (((convex_Ioi r).prod convex_univ).isPreconnected : IsPreconnected
    (Ioi r ×ˢ (univ : Set (ℝ × ℝ))))
  have h4 := (isOpen_Ioi.prod isOpen_univ).is_const_of_fderiv_eq_zero (𝕜 := ℝ) h3
    (f := f ∘ Φ) (fun x hx => (h2 x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx => (h2 x hx.1).fderiv) (x := (‖(⟨p 0, p 1⟩ : ℂ)‖, arg ⟨p 0, p 1⟩, p 2))
    (y := (‖(⟨q 0, q 1⟩ : ℂ)‖, arg ⟨q 0, q 1⟩, q 2)) ⟨hp, trivial⟩ ⟨hq, trivial⟩
  simpa only [Function.comp_apply, h1] using h4

/-- The one-form of an exact field on three-space as a map, and its differential. -/
theorem ExactField.exists_spaceForm (N : ExactField (Manifold.Orientation.euclidean 3)) :
    ∃ (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (W : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ), ContDiff ℝ ∞ B ∧
      (∀ p v, B p v = N.form p fun _ => v) ∧
      (∀ p u v, fderiv ℝ B p u v - fderiv ℝ B p v u = W p 0 * (u 1 * v 2 - u 2 * v 1) +
        W p 1 * (u 2 * v 0 - u 0 * v 2) + W p 2 * (u 0 * v 1 - u 1 * v 0)) ∧
      (∀ p, ∃ c : ℝ, 0 < c ∧ N.vector (N.field p) p = c • WithLp.toLp 2 (W p)) ∧
      ∀ p, (∀ k, N.frame k p = EuclideanSpace.single k (1 : ℝ)) → W p = N.field p := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (F := ℝ) (0 : Fin 1)).symm
  have hN := (isSmoothForm_self_iff N.form).1 N.isSmoothForm
  let B (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := L (N.form p)
  have hB : ContDiff ℝ ∞ B := L.contDiff.comp hN
  refine ⟨B, fun p k => extDeriv (𝓡 3) N.form p ![EuclideanSpace.single (k + 1) (1 : ℝ),
    EuclideanSpace.single (k + 2) (1 : ℝ)], hB, fun p v => rfl, fun p u v => ?_,
    N.exists_vector_eq_smul, fun p hp => funext fun k => ?_⟩
  · have h1 (u : EuclideanSpace ℝ (Fin 3)) : ∑ k, u k • EuclideanSpace.single k (1 : ℝ) = u := by
      ext k
      simp [Pi.single_apply]
    have h2 := twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) N.form p)
      (fun k => EuclideanSpace.single k (1 : ℝ)) u.ofLp v.ofLp
    rw [h1, h1] at h2
    refine Eq.trans ?_ (((extDeriv_oneForm_apply (hN.differentiable (by simp) p) u v).symm.trans
      h2).trans (by simp [cross_apply, dotProduct, Fin.sum_univ_three]; rfl))
    have h3 (v u : EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ (fun y => N.form y ![v]) p u = fderiv ℝ B p u v := by
      have h4 := ((hB.differentiable (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const v p))
      have h5 : (fun y => N.form y ![v]) = fun y => B y v := funext fun y =>
        congrArg (N.form y) (funext fun i => by fin_cases i; rfl)
      rw [h5, h4.fderiv]
      simp
    exact (congrArg₂ (· - ·) (h3 v u) (h3 u v)).symm
  · rw [N.field_apply, hp, hp]

variable {w d : ℝ}

/-- Balls about the origin contain the projections of their points to the plane `p 2 = 0`. -/
theorem sub_smul_mem_closedBall {R : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBall 0 R) :
    p - p 2 • EuclideanSpace.single 2 (1 : ℝ) ∈ closedBall 0 R := by
  rw [mem_closedBall_zero_iff] at hp ⊢
  refine le_trans ?_ hp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  exact Real.sqrt_le_sqrt (by simp [sq_nonneg])

/-- A form that vanishes on the plane `p 2 = 0`, and near the origin to the first order is given by
the field, is small where the field is. -/
theorem Handle.exists_norm_le (H : Handle w d)
    {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β)
    (h0 : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 → β p = 0)
    (h1 : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, p 2 = 0 → ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ β p (EuclideanSpace.single 2 1) v = H.field p 1 * v 0 - H.field p 0 * v 1)
    (R : ℝ) : ∃ C, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖β p‖ ≤ C * (H.field p ⬝ᵥ H.field p) := by
  have hf : ContDiff ℝ ∞ H.field := contMDiff_iff_contDiff.1 H.contMDiff
  have hf' (k : Fin 3) : ContDiff ℝ ∞ fun p => H.field p k := contDiff_pi.1 hf k
  -- near the origin
  obtain ⟨r, hr, hr1, h2⟩ : ∃ r > 0, r < 1 ∧ ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
      H.field p 2 = -p 2 := by
    have h2 : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), H.speed (p 0) < 1 := by
      have h3 : H.speed 0 = 0 := by linarith [neg_zero (G := ℝ) ▸ H.isRayProfile.odd 0]
      exact (H.isRayProfile.contDiff_length.continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).continuousAt.eventually_lt
          continuousAt_const (by simp [h3])
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨min (1 / 2) (r / 2), by positivity, (min_le_left _ _).trans_lt (by norm_num),
      fun p hp => ?_⟩
    rw [mem_closedBall_zero_iff, le_min_iff] at hp
    obtain ⟨q, hq, rfl⟩ := exists_spacePoint_eq
      (mem_ball_zero_iff.2 (hp.1.trans_lt one_half_lt_one)) H.tubeLength H.tubeWidth
    have h4 := H.isRayProfile.rate_eq_one _
      (h3 (spacePoint q) (mem_ball_zero_iff.2 (hp.2.trans_lt (half_lt_self hr))))
    rw [H.isFlatRay.field_apply q hq]
    simp only [spacePoint] at h4
    simp [spacePoint, show H.rate q.1.re = 1 from h4]
  let γ (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    H.field p 1 • EuclideanSpace.proj 0 - H.field p 0 • EuclideanSpace.proj 1
  have hγ : ContDiff ℝ ∞ γ := ((hf' 1).smul contDiff_const).sub ((hf' 0).smul contDiff_const)
  have hγ1 (p) : ‖γ p‖ ≤ |H.field p 1| + |H.field p 0| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h3 (k : Fin 3) : |v k| ≤ ‖v‖ := PiLp.norm_apply_le v k
    have h4 : γ p v = H.field p 1 * v 0 - H.field p 0 * v 1 := by simp [γ]
    rw [h4, Real.norm_eq_abs, add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_mul_of_nonneg_left (h3 _) (abs_nonneg _)
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
      ‖β p - p 2 • γ p‖ ≤ C * p 2 ^ 2 := by
    let l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    refine exists_norm_le_mul_sq (l := l) (e := EuclideanSpace.single 2 (1 : ℝ))
      (isCompact_closedBall _ r) (convex_closedBall _ _) (by simp [l])
      (fun p hp => sub_smul_mem_closedBall hp) (f := fun p => β p - p 2 • γ p)
      ((hβ.sub (l.contDiff.smul hγ)).of_le ENat.LEInfty.out)
      (fun p _ hp => by simp [h0 p hp, show p 2 = 0 from hp]) fun p hp hp2 => ?_
    have h3 := ((hβ.differentiable (by simp) p).hasFDerivAt.sub
      ((l.hasFDerivAt (x := p)).smul (hγ.differentiable (by simp) p).hasFDerivAt)).fderiv
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (EuclideanSpace.single 2 (1 : ℝ))) h3).trans (ContinuousLinearMap.ext fun v => ?_)
    have h4 := h1 p (closedBall_subset_ball hr1 hp) hp2 v
    simp [h4, hp2, γ]
    simp [l]
  -- away from the origin
  obtain ⟨C', hC'⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).diff
    (isOpen_ball (x := 0) (ε := r))).exists_bound_of_continuousOn
      (f := fun p => ‖β p‖ / (H.field p ⬝ᵥ H.field p)) (hβ.continuous.norm.continuousOn.div
        (ContDiff.sum fun k _ => (hf' k).mul (hf' k)).continuous.continuousOn fun p hp h => hp.2 (by
          rw [H.eq_zero (dotProduct_self_eq_zero.1 h)]
          exact mem_ball_self hr))
  refine ⟨max (max C 0 + 1) C', fun p hp => ?_⟩
  have h3 : 0 ≤ H.field p ⬝ᵥ H.field p := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  by_cases hpr : p ∈ ball 0 r
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) h3)
    have h4 := hC p (ball_subset_closedBall hpr)
    have h5 := norm_sub_norm_le (β p) (p 2 • γ p)
    have h6 := h2 p (ball_subset_closedBall hpr)
    rw [norm_smul, Real.norm_eq_abs] at h5
    have h7 := mul_le_mul_of_nonneg_left (hγ1 p) (abs_nonneg (p 2))
    have h8 : H.field p ⬝ᵥ H.field p = H.field p 0 ^ 2 + H.field p 1 ^ 2 + p 2 ^ 2 := by
      rw [Matrix.vec3_dotProduct, h6]
      ring
    have h9 : p 2 ^ 2 ≤ H.field p ⬝ᵥ H.field p := by
      rw [h8]
      exact le_add_of_nonneg_left (by positivity)
    have h9 := mul_le_mul (le_max_left C 0) h9 (sq_nonneg _) (le_max_right _ _)
    have h10 (x : ℝ) : |p 2| * |x| ≤ (p 2 ^ 2 + x ^ 2) / 2 := by
      nlinarith [sq_nonneg (|p 2| - |x|), sq_abs (p 2), sq_abs x]
    nlinarith [h10 (H.field p 0), h10 (H.field p 1), sq_nonneg (H.field p 0),
      sq_nonneg (H.field p 1)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h3)
    have h4 := (le_abs_self _).trans (hC' p ⟨hp, hpr⟩)
    have h5 : H.field p ⬝ᵥ H.field p ≠ 0 := fun h => hpr (by
      rw [H.eq_zero (dotProduct_self_eq_zero.1 h)]
      exact mem_ball_self hr)
    exact (div_le_iff₀ (h3.lt_of_ne' h5)).1 h4

/-- **The one-form of a handle near its plane**: up to a differential with compact support it
vanishes on the plane `p 2 = 0`. -/
theorem Handle.exists_primitive (H : Handle w d) {r : ℝ} (hr : H.core < r) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ e ∧ (∀ p, r ≤ ‖p‖ → e p = 0) ∧
      ∀ B, ∃ C, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) B,
        |H.form p (fun _ => H.vector (H.field p) p) - fderiv ℝ e p (H.vector (H.field p) p)| ≤
          C * p 2 ^ 2 ∧
        ∀ v : EuclideanSpace ℝ (Fin 3), |H.form p (fun _ => v) - fderiv ℝ e p v| ≤ C * |p 2| * ‖v‖ ∧
          |H.form p (fun _ => v) - fderiv ℝ e p v| ≤ C * (H.field p ⬝ᵥ H.field p) * ‖v‖ := by
  obtain ⟨B, W, hB, hBf, hdB, hV, hW⟩ := H.toExactField.exists_spaceForm
  let l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hu : l u = 1 := by simp [l, u]
  have hW2 (p : EuclideanSpace ℝ (Fin 3)) (hp : l p = 0) : W p 2 = 0 := by
    obtain ⟨c, hc, h1⟩ := hV p
    have h2 := H.vector_apply_two p hp
    rw [h1] at h2
    simpa [hc.ne'] using h2
  -- a primitive near the plane
  obtain ⟨f, hf, hfB⟩ := exists_planePrimitive hu hB fun p hp u v hu hv => by
    rw [← sub_eq_zero, hdB, hW2 p hp, show u 2 = 0 from hu, show v 2 = 0 from hv]
    ring
  have hnorm (p : EuclideanSpace ℝ (Fin 3)) : ‖p - l p • u‖ = ‖(⟨p 0, p 1⟩ : ℂ)‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
    simp [l, u]
  have hlP (p : EuclideanSpace ℝ (Fin 3)) : (p - l p • u) 2 = 0 := by simp [l, u]
  have hB0 (p v : EuclideanSpace ℝ (Fin 3)) (hp : H.core ≤ ‖p‖) :
      B p v = -(p 2 * (p 0 * v 1 - p 1 * v 0)) / 2 := (hBf p v).trans (H.form_apply p hp v)
  -- it is constant far from the core
  have hconst (p q : EuclideanSpace ℝ (Fin 3)) (hp : H.core < ‖p - l p • u‖)
      (hq : H.core < ‖q - l q • u‖) : f p = f q := by
    refine eq_of_hasFDerivAt_zero H.core_pos.le (fun p hp => ?_) (hnorm p ▸ hp) (hnorm q ▸ hq)
    refine (hfB p).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine (hB0 _ _ ((hnorm p).symm ▸ hp.le)).trans ?_
    simp [hlP]
  let q₀ := spacePoint ((H.core + 1 : ℝ), 0)
  -- the function
  let g (p : EuclideanSpace ℝ (Fin 3)) : ℝ := f p - f q₀ + l p * B (p - l p • u) u +
    l p ^ 2 / 2 * fderiv ℝ B (p - l p • u) u u
  have hg (p) (hp : l p = 0) := fderiv_planePrimitive hu hB (hf.sub contDiff_const)
    (fun p => (hfB p).sub_const (f q₀)) hp
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun p => p - l p • u := contDiff_id.sub (l.contDiff.smul contDiff_const)
    exact ((hf.sub contDiff_const).add (l.contDiff.mul ((hB.comp h1).clm_apply
      contDiff_const))).add (((l.contDiff.pow 2).div_const 2).mul
        ((((hB.fderiv_right (m := ∞) (by simp)).comp h1).clm_apply contDiff_const).clm_apply
          contDiff_const))
  have hs : 0 < r - H.core := sub_pos.2 hr
  let χ (p : EuclideanSpace ℝ (Fin 3)) : ℝ := 2 - 2 * (l p / (r - H.core)) ^ 2
  let e (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.smoothTransition (χ p) * g p
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (contDiff_const.mul ((l.contDiff.div_const _).pow 2))
  have he : ContDiff ℝ ∞ e := (Real.smoothTransition.contDiff.comp hχ).mul hgs
  have heg (p) (hp : l p = 0) : e =ᶠ[𝓝 p] g := by
    have h1 : {q | 1 < χ q} ∈ 𝓝 p :=
      (isOpen_lt continuous_const hχ.continuous).mem_nhds (by simp [χ, hp])
    filter_upwards [h1] with q hq
    show Real.smoothTransition (χ q) * g q = g q
    rw [Real.smoothTransition.one_of_one_le (le_of_lt hq), one_mul]
  refine ⟨e, he, fun p hp => ?_, fun R => ?_⟩
  · show Real.smoothTransition (χ p) * g p = 0
    obtain h1 | h1 := le_or_gt (r - H.core) |l p|
    · have h2 : 1 ≤ |l p / (r - H.core)| := by rwa [abs_div, abs_of_pos hs, one_le_div hs]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [(one_le_sq_iff_one_le_abs _).2 h2]),
        zero_mul]
    have h2 : H.core < ‖p - l p • u‖ := by
      have h3 := norm_sub_norm_le p (l p • u)
      rw [norm_smul, show ‖u‖ = 1 by simp [u], mul_one, Real.norm_eq_abs] at h3
      linarith
    have h3 : H.core < ‖q₀ - l q₀ • u‖ := by
      have h4 : (⟨q₀ 0, q₀ 1⟩ : ℂ) = (H.core + 1 : ℝ) := by
        apply Complex.ext <;> simp [q₀, spacePoint]
      rw [hnorm, h4, norm_real, Real.norm_eq_abs]
      exact (lt_add_one _).trans_le (le_abs_self _)
    have h4 : fderiv ℝ B (p - l p • u) u u = 0 := by
      have h5 : (fun q => B q u) =ᶠ[𝓝 (p - l p • u)] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with q hq
        rw [hB0 q u (le_of_lt hq)]
        simp [u]
      have h6 := ((hB.differentiable (by simp) (p - l p • u)).hasFDerivAt.clm_apply
        (hasFDerivAt_const u _)).fderiv
      have h7 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L u)
        (h6.symm.trans h5.fderiv_eq)
      simpa using h7
    have h5 : g p = 0 := by
      show f p - f q₀ + l p * B (p - l p • u) u + l p ^ 2 / 2 * fderiv ℝ B (p - l p • u) u u = 0
      rw [hconst p q₀ h2 h3, h4, hB0 _ u h2.le, hlP]
      simp
    rw [h5, mul_zero]
  let β (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := B p - fderiv ℝ e p
  have hβ : ContDiff ℝ ∞ β := hB.sub (he.fderiv_right (by simp))
  have hβ0 (p) (hp : l p = 0) : β p = 0 := by
    rw [show β p = B p - fderiv ℝ e p from rfl, (heg p hp).fderiv_eq]
    exact sub_eq_zero.2 (hg p hp).1.symm
  have hβ1 (p) (hp : l p = 0) (v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ β p u v = W p 1 * v 0 - W p 0 * v 1 := by
    have h1 := ((hB.differentiable (by simp) p).hasFDerivAt.sub
      ((he.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fderiv ℝ e) p = fderiv ℝ (fderiv ℝ g) p := (heg p hp).fderiv.fderiv_eq
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L u v) h1).trans ?_
    rw [h2]
    refine (congrArg (fderiv ℝ B p u v - ·) ((hg p hp).2 v)).trans ((hdB p u v).trans ?_)
    simp [u, hW2 p hp]
    ring
  have hP (p) (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :
      p - l p • u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := sub_smul_mem_closedBall hp
  let V (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := H.vector (H.field p) p
  have hVs : ContDiff ℝ ∞ V :=
    contMDiff_vectorSpace_iff_contDiff.1 H.toExactField.contMDiff_vector
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
  have hc := convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_mul_sq hK hc hu hP (f := fun p => β p (V p))
    ((hβ.clm_apply hVs).of_le ENat.LEInfty.out) (fun p _ hp => by rw [hβ0 p hp]; rfl)
    fun p _ hp => by
      obtain ⟨c, -, h1⟩ := hV p
      have h2 := ((hβ.differentiable (by simp) p).hasFDerivAt.clm_apply
        (hVs.differentiable (by simp) p).hasFDerivAt).fderiv
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L u) h2).trans ?_
      have h3 : fderiv ℝ β p u (V p) = 0 := by
        rw [hβ1 p hp, show V p = c • WithLp.toLp 2 (W p) from h1]
        simp
        ring
      simp [hβ0 p hp, h3]
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_mul hK hc hu hP (hβ.of_le ENat.LEInfty.out)
    fun p _ hp => hβ0 p hp
  obtain ⟨C₃, hC₃⟩ := H.exists_norm_le hβ hβ0 (fun p hp hp2 v => by
    rw [← hW p fun k => H.frame_eq_single hp k]
    exact hβ1 p hp2 v) R
  have hβf (p v) : H.form p (fun _ => v) - fderiv ℝ e p v = β p v :=
    congrArg (· - fderiv ℝ e p v) (hBf p v).symm
  have h3 (p) : 0 ≤ H.field p ⬝ᵥ H.field p := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  refine ⟨max C₁ (max C₂ C₃), fun p hp => ⟨?_, fun v => ⟨?_, ?_⟩⟩⟩
  · rw [hβf]
    exact (hC₁ p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · refine (congrArg abs (hβf p v)).trans_le ?_
    exact ((β p).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hC₂ p hp).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _)))
        (norm_nonneg _))
  · refine (congrArg abs (hβf p v)).trans_le ?_
    exact ((β p).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hC₃ p hp).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (h3 p)))
        (norm_nonneg _))

end SeibergWitten.HeegaardPlug
