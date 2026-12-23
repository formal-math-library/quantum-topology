/-
Handles exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayProfile

/-!
# Handles exist

We put the one-form, the frame and the profile of the ray together.

## Main results

* `SeibergWitten.HeegaardPlug.exists_handle`: handles exist.
-/

open Complex Filter Manifold Matrix Module Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Lengths that are one up to `d` and grow exponentially from `d + 1` on. -/
private theorem exists_stretch (d : ℝ) : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, 0 < r t) ∧
    (∀ t, t ≤ d → r t = 1) ∧ ∀ t, d + 1 ≤ t → deriv r t = r t := by
  let χ (t : ℝ) : ℝ := Real.smoothTransition (2 * (t - d))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨fun t => 1 - χ t + χ t * Real.exp t,
    (contDiff_const.sub hχ).add (hχ.mul Real.contDiff_exp), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h1 : 0 ≤ χ t := Real.smoothTransition.nonneg _
    have h2 : χ t ≤ 1 := Real.smoothTransition.le_one _
    have h3 := Real.exp_pos t
    rcases h2.lt_or_eq with h2 | h2
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h2) (mul_nonneg h1 h3.le)
    · simpa [h2] using h3
  · have h1 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [h1]
  · have h1 : (fun t => 1 - χ t + χ t * Real.exp t) =ᶠ[𝓝 t] Real.exp := by
      filter_upwards [Ioi_mem_nhds (show d + 1 / 2 < t by linarith)] with s hs
      have h2 : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs])
      simp [h2]
    exact h1.deriv_eq.trans ((congrFun Real.deriv_exp t).trans h1.eq_of_nhds.symm)

/-- A longer ray has the same profile. -/
theorem IsRayProfile.mono {l l' : ℝ} {k m : ℝ → ℝ} (h : IsRayProfile l k m) (hl : l ≤ l') :
    IsRayProfile l' k m :=
  { h with eq_of_le := fun t ht => h.eq_of_le t (by linarith) }

/-- The point is a linear function of its coordinates. -/
theorem isBoundedLinearMap_spacePoint : IsBoundedLinearMap ℝ spacePoint := by
  have h : IsLinearMap ℝ spacePoint :=
    ⟨fun p q => by ext k; fin_cases k <;> simp [spacePoint],
      fun c p => by ext k; fin_cases k <;> simp [spacePoint]⟩
  exact (LinearMap.toContinuousLinearMap h.mk').isBoundedLinearMap

/-- If the frame is the standard one near the ray, the field is flat there. -/
theorem isFlatRay_spacePoint {H : ExactField (Manifold.Orientation.euclidean 3)}
    {u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ} {l δ : ℝ} {k m : ℝ → ℝ}
    (hu : ∀ p j, extDeriv (𝓡 3) H.form p ![EuclideanSpace.single (j + 1) (1 : ℝ),
      EuclideanSpace.single (j + 2) (1 : ℝ)] = u p j)
    (hflat : ∀ q ∈ rayDomain l δ, u (spacePoint q) =
      ![k q.1.re, (m q.1.re - deriv k q.1.re) * q.1.im, -(m q.1.re * q.2)])
    (hray : ∀ q ∈ rayDomain l δ, ∀ k, H.frame k (spacePoint q) = EuclideanSpace.single k (1 : ℝ)) :
    H.IsFlatRay 1 1 l δ k m spacePoint := by
  refine ⟨isBoundedLinearMap_spacePoint.contDiff.contMDiff.contMDiffOn, fun q hq v => ?_,
    fun q hq => ?_⟩
  · have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) spacePoint q v = spacePoint v := by
      rw [mfderiv_eq_fderiv, isBoundedLinearMap_spacePoint.fderiv]
      rfl
    refine h1.trans ((sum_smul_single (spacePoint v)).symm.trans
      (Finset.sum_congr rfl fun j _ => ?_))
    have h2 : spacePoint v j = ![1 * v.1.re, 1 * v.1.im, 1 * v.2] j := by
      fin_cases j <;> simp [spacePoint]
    exact congrArg₂ (fun (c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) => c • X) h2 (hray q hq j).symm
  · rw [one_smul, ← hflat q hq]
    funext j
    rw [H.field_apply, ← hu]
    exact congrArg₂ (fun X Y : EuclideanSpace ℝ (Fin 3) =>
      extDeriv (𝓡 3) H.form (spacePoint q) ![X, Y]) (hray q hq (j + 1)) (hray q hq (j + 2))

/-- **Handles exist**, with necks of any circumference and length. The length of the field may grow
as slowly as one likes along the ray, and then it is constant while the lines leave the ray at the
rate one, as long as one likes. -/
theorem exists_handle {w ε s : ℝ} (d : ℝ) (hw : 0 < w) (hε : 0 < ε) (hs : 0 ≤ s) :
    ∃ H : Handle w d, H.tubeWidth = 1 / 2 ∧ (∀ t, deriv H.speed t ≤ ε * H.rate t) ∧ ∃ a : ℝ,
      1 ≤ a ∧ a + s + 1 ≤ H.tubeLength ∧ (∀ t ≥ a, H.speed t = 1) ∧ ∀ t ≤ a + s, H.rate t = 1 := by
  obtain ⟨l, k, m, hl, hk, hkε, a, ha, hal, hka⟩ := exists_isRayProfile hε hs
  obtain ⟨α, u, ρ₀, hα, hu, hflat, haxis, ⟨A, hA, hrise⟩, hu1, hu2, hfar⟩ :=
    exists_handleForm (hk.mono (show l ≤ l + 2 by linarith))
  obtain ⟨r, hr, hr0, hr1, hrd⟩ := exists_stretch d
  have hflat' (p : EuclideanSpace ℝ (Fin 3)) (h0 : p 0 ∈ Ioo (l - 1) (l + 2)) (h1 : |p 1| < 1)
      (h2 : |p 2| < 1) : u p = ![1, 0, 0] := by
    have h3 := hflat (⟨p 0, p 1⟩, p 2) (.inr ⟨⟨by linarith [h0.1], h0.2⟩, h1, h2⟩)
    have h4 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
      ext k
      fin_cases k <;> rfl
    obtain ⟨h5, h6⟩ := hk.eq_of_le (p 0) h0.1.le
    have h7 : deriv k (p 0) = 0 := by simpa [h6] using hk.deriv_mem_Icc (p 0)
    rw [h4] at h3
    simpa [h5, h6, h7] using h3
  obtain ⟨e, η, ρ, he, hρ, hρl, hray, hunit, hneck⟩ :=
    exists_handleFrame hl hα hu hflat'
      (fun p hp => by_contra fun h => by simpa [hp] using hrise p h)
      (fun p hp => (hfar p hp).1) hw hr hr0
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨H, rfl, rfl⟩ := exists_exactField he hα
  have hH (p : EuclideanSpace ℝ (Fin 3)) (h : l - 1 / 2 < p 0 ∨ ρ ≤ ‖p‖) :
      H.field p ⬝ᵥ H.field p = 1 := by
    rw [(hunit p h).field_eq]
    exact (hunit p h).dotProduct_self
  refine ⟨{ H with
    tubeLength := l + 1
    tubeWidth := 1 / 2
    core := ρ
    speed := k
    rate := m
    radius := fun t => ρ * Real.exp t
    stretch := r
    one_lt_tubeLength := by linarith
    tubeWidth_pos := by norm_num
    isRayProfile := hk.mono (by linarith)
    isFlatRay := isFlatRay_spacePoint hu (fun q hq => hflat q ?_) hray
    exists_rise := ?_
    vector_apply_two := fun p hp => ?_
    axis := fun s hs => ?_
    eventually_dotProduct_self := fun s hs => ?_
    dotProduct_self := fun p hp => hH p (.inr hp)
    form_apply := fun p hp => (hfar p (hρ.trans hp)).2
    contDiff_radius := contDiff_const.mul Real.contDiff_exp
    deriv_radius_pos := fun t => ?_
    le_radius := fun t ht => ?_
    tendsto_radius := Real.tendsto_exp_atTop.const_mul_atTop hρ0
    contDiff_stretch := hr
    stretch_pos := hr0
    stretch_eq_one := hr1
    deriv_stretch := hrd
    isLineMap := fun z t ht hz => ?_ }, rfl, hkε, a, ha, hal.trans (lt_add_one l).le, hka⟩
  · exact hq.imp id fun h => ⟨⟨h.1.1, by linarith [h.1.2]⟩, by linarith [h.2.1],
      by linarith [h.2.2]⟩
  · have h1 (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
      contDiff_euclidean.1 contDiff_id i
    refine ⟨fun p => A * p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2,
      ((contDiff_const.mul ((h1 0).pow 2)).add ((h1 1).pow 2)).sub ((h1 2).pow 2), fun p hp => ?_⟩
    have h2 (i : Fin 3) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
    have h3 := ((h2 0).const_mul A).add (h2 1) |>.sub (h2 2)
    have h4 (v : EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => A * p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2) p v =
          2 * (A * (p 0 * v 0) + (p 1 * v 1 - p 2 * v 2)) := by
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3.fderiv).trans ?_
      simp
      ring
    constructor
    · obtain ⟨c, hc, h5⟩ := H.exists_vector_eq_smul p
      have h6 : H.vector (H.field p) p = c • WithLp.toLp 2 (u p) := by
        rw [h5, ← funext (hu p)]
      rw [h6]
      refine (mul_pos (mul_pos two_pos hc) (hrise p hp)).trans_eq (Eq.trans ?_ (h4 _).symm)
      simp
      ring
    · have h5 : 0 < A * p 0 ^ 2 + p 1 ^ 2 + 2 * p 2 ^ 2 := by
        by_contra h5
        have h6 (i : Fin 3) : 0 ≤ p i ^ 2 := sq_nonneg _
        have h7 := mul_nonneg hA.le (h6 0)
        refine hp (PiLp.ext fun i => pow_eq_zero_iff two_ne_zero |>.1 ?_)
        fin_cases i
        · exact (mul_eq_zero.1 (by linarith [h6 1, h6 2] : A * p 0 ^ 2 = 0)).resolve_left hA.ne'
        · change p 1 ^ 2 = 0
          linarith [h6 1, h6 2]
        · change p 2 ^ 2 = 0
          linarith [h6 1, h6 2]
      refine (mul_pos two_pos h5).trans_eq (Eq.trans ?_ (h4 _).symm)
      simp
      ring
  · obtain ⟨c, hc, h1⟩ := H.exists_vector_eq_smul p
    refine (congrArg (fun X : EuclideanSpace ℝ (Fin 3) => X 2) h1).trans (mul_eq_zero_of_right c ?_)
    exact (hu p 2).trans (hu2 p hp)
  · obtain ⟨c, hc, h1⟩ := H.exists_vector_eq_smul (spacePoint (s, 0))
    refine ⟨c * u (spacePoint (s, 0)) 0, mul_pos hc (haxis _ hs), h1.trans ?_⟩
    rw [mul_smul]
    refine congrArg (c • ·) ?_
    ext j
    refine (hu _ j).trans ?_
    fin_cases j
    · simp
    · simpa using hu1 (spacePoint (s, 0)) (ofReal_im s)
    · simpa using hu2 (spacePoint (s, 0)) rfl
  · have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | l - 1 / 2 < p 0} :=
      isOpen_lt continuous_const (contDiff_euclidean.1 contDiff_id 0 : ContDiff ℝ ∞ _).continuous
    filter_upwards [h1.mem_nhds (show l - 1 / 2 < s by linarith)] with p hp
    exact hH p (.inl hp)
  · rw [((Real.hasDerivAt_exp t).const_mul ρ).deriv]
    exact mul_pos hρ0 (Real.exp_pos t)
  · exact le_mul_of_one_le_right hρ0.le (Real.one_le_exp ht)
  · set p := neckPoint w (fun t => ρ * Real.exp t) (z, t) with hp
    have h1 : p 0 ^ 2 + p 1 ^ 2 = (ρ * Real.exp t) ^ 2 := neckPoint_sq_add_sq _ _ _
    have h2 : ρ ≤ ρ * Real.exp t := le_mul_of_one_le_right hρ0.le (Real.one_le_exp ht.le)
    have h3 : ρ ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := h1 ▸ pow_le_pow_left₀ hρ0.le h2 2
    have h4 : r (Real.log (√(p 0 ^ 2 + p 1 ^ 2) / ρ)) = r t := by
      rw [h1, Real.sqrt_sq (hρ0.le.trans h2), mul_div_cancel_left₀ _ hρ0.ne', Real.log_exp]
    have h5 : ρ ≤ ‖p‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg p)).2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith [sq_nonneg (p 2)]
    obtain ⟨h6, h7, h8⟩ := hneck p h3
    have h9 := isLineMap_neckPoint hw hρ0 hp.symm (hr0 _) h6 (hunit p (.inr h5)) h7 h8
    rw [h4] at h9
    exact_mod_cast h9

end SeibergWitten.HeegaardPlug
