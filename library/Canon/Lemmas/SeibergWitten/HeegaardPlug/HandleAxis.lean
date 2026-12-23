/-
The axis of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier

/-!
# The axis of a handle

The field of a handle runs along an axis. We find the time on the axis and complex frames of the
planes across it.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.exists_axisTime`: the time on the axis.
* `SeibergWitten.HeegaardPlug.Handle.exists_isAxisFrame`: the frames.
-/

open Complex Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The field of a handle near the ray. -/
theorem Handle.spaceField_tube (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧ |p 2| < H.tubeWidth) :
    H.spaceField p = !₂[H.speed (p 0), (H.rate (p 0) - deriv H.speed (p 0)) * p 1,
      -(H.rate (p 0) * p 2)] := by
  have h1 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
    ext k
    fin_cases k <;> rfl
  have h2 := H.isFlatRay.field_apply (⟨p 0, p 1⟩, p 2) (.inr hp)
  rw [h1, one_smul] at h2
  exact (H.vector_eq hp _).trans (congrArg (WithLp.toLp 2) h2)

/-- The field of a handle on the ray. -/
theorem Handle.spaceField_ray (H : Handle w d) {s : ℝ} (hs : s ∈ Ioo 0 H.tubeLength) :
    H.spaceField (spacePoint (s, 0)) = spacePoint (H.speed s, 0) := by
  rw [H.spaceField_tube ⟨hs, by simpa [spacePoint] using H.tubeWidth_pos,
    by simpa [spacePoint] using H.tubeWidth_pos⟩]
  ext k
  fin_cases k <;> simp [spacePoint]

/-- The field of a handle on the neck. -/
theorem Handle.spaceField_neckPoint (H : Handle w d) {z : ℂ} {t : ℝ} (ht : 0 < t)
    (hz : |z.im| ≤ H.stretch t ^ 2) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : HasDerivAt (fun s => neckPoint w H.radius (z, s)) u t) :
    H.spaceField (neckPoint w H.radius (z, t)) = u := by
  have h1 := H.isLineMap z t ht hz
  have h2 := (contMDiffAt_iff_contDiffAt.1 h1.contMDiffAt).differentiableAt (by simp)
  have h3 : HasDerivAt (fun s => neckPoint w H.radius (z, s)) _ t :=
    h2.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  have h4 := h1.mfderiv_apply
  rw [one_smul, mfderiv_eq_fderiv] at h4
  exact h4.symm.trans (h3.unique hu)

/-- The field of a handle on the axis of the neck. -/
theorem Handle.spaceField_radius (H : Handle w d) {t : ℝ} (ht : 0 < t) :
    H.spaceField (spacePoint (H.radius t, 0)) = spacePoint ((deriv H.radius t : ℝ), 0) := by
  have h1 (s : ℝ) : neckPoint w H.radius (0, s) = spacePoint (H.radius s, 0) := by
    simp [neckPoint]
  rw [← h1]
  refine H.spaceField_neckPoint ht (by simpa using sq_nonneg _) ?_
  simp only [h1]
  exact isBoundedLinearMap_spacePoint.hasFDerivAt.comp_hasDerivAt t
    ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (H.contDiff_radius.differentiable (by simp) t).hasDerivAt).prodMk (hasDerivAt_const t 0))

/-- **The time on the axis** of a handle. -/
theorem Handle.exists_axisTime (H : Handle w d) (h2 : 2 ≤ H.tubeLength) : ∃ (T : ℝ) (γ : ℝ → ℝ),
    0 < T ∧ ContDiff ℝ ∞ γ ∧ (∀ t, 0 < deriv γ t) ∧ (∀ t ≥ 0, γ t = H.radius t) ∧
      (∀ t < -T + 1 / 2, γ t = H.tubeLength - 1 / 2 + (t + T)) ∧ ∀ t, H.tubeLength - 1 < γ t →
        H.spaceField (spacePoint (γ t, 0)) = spacePoint ((deriv γ t : ℝ), 0) := by
  set l := H.tubeLength
  -- the speed on the axis
  let f (s : ℝ) : ℝ := H.spaceField (spacePoint (s, 0)) 0
  have hf : ContDiff ℝ ∞ f :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (H.contDiff_spaceField.comp (isBoundedLinearMap_spacePoint.contDiff.comp
        (ofRealCLM.contDiff.prodMk contDiff_const)))
  have hf0 (s : ℝ) (hs : 0 < s) :
      0 < f s ∧ H.spaceField (spacePoint (s, 0)) = spacePoint (f s, 0) := by
    obtain ⟨c, hc, h1⟩ := H.axis s hs
    replace h1 : H.spaceField (spacePoint (s, 0)) = c • EuclideanSpace.single 0 (1 : ℝ) := h1
    have h3 : f s = c := (congrArg (· 0) h1).trans (by simp)
    rw [h1, h3]
    refine ⟨hc, ?_⟩
    ext k
    fin_cases k <;> simp [spacePoint]
  have hf1 (s : ℝ) (hs : s ∈ Ioo (l - 1) l) : f s = 1 := by
    have h1 := congrArg (· 0) (H.spaceField_ray ⟨by linarith [hs.1], hs.2⟩)
    refine h1.trans ?_
    simp [spacePoint, (H.isRayProfile.eq_of_le s hs.1.le).1]
  obtain ⟨g, hg, hg1, hg2⟩ := exists_extension (sub_one_lt l) hf.contDiffOn hf1
  have hg0 (s : ℝ) : 0 < g s := by
    rcases lt_or_ge s l with hs | hs
    · rw [hg2 s hs]
      exact one_pos
    · rw [hg1 s (by linarith)]
      exact (hf0 s (by linarith)).1
  have hc : l ≤ H.core := H.le_core (by linarith : 1 ≤ l - 1) (sub_one_lt l) le_rfl fun t ht =>
    (H.isRayProfile.eq_of_le t ht.1).1
  have hR (t : ℝ) (ht : 0 ≤ t) : l ≤ H.radius t := hc.trans (H.le_radius t ht)
  have hgR (t : ℝ) (ht : 0 ≤ t) : g (H.radius t) = deriv H.radius t := by
    have h3 : EqOn (fun t => g (H.radius t)) (deriv H.radius) (Ioi 0) := fun t ht => by
      beta_reduce
      rw [hg1 _ (by linarith [hR t (le_of_lt ht)])]
      exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (H.spaceField_radius ht)
    have h4 := h3.closure (hg.continuous.comp H.contDiff_radius.continuous)
      (H.contDiff_radius.continuous_deriv (by simp))
    rw [closure_Ioi] at h4
    exact h4 ht
  -- functions with slope one
  have key {u u' : ℝ → ℝ} (hu : ∀ s, HasDerivAt u (u' s) s) {a b : ℝ}
      (h : ∀ s ∈ uIcc a b, u' s = 1) : u b - b = u a - a := by
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (fun s _ =>
      ((hu s).sub (hasDerivAt_id s)).hasDerivWithinAt) (fun s hs => by rw [h s hs]; simp)
        (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h3
    exact h3
  -- the time as a function of the point
  let F (x : ℝ) : ℝ := ∫ s in H.radius 0..x, (g s)⁻¹
  have hF (x : ℝ) : HasDerivAt F (g x)⁻¹ x :=
    have h3 : Continuous fun s => (g s)⁻¹ := hg.continuous.inv₀ fun s => (hg0 s).ne'
    intervalIntegral.integral_hasDerivAt_right (h3.intervalIntegrable _ _)
      h3.aestronglyMeasurable.stronglyMeasurableAtFilter h3.continuousAt
  have hFs : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt, by
    rw [funext fun x => (hF x).deriv]
    exact hg.inv fun s => (hg0 s).ne'⟩
  have hFm : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(hF x).deriv]
    exact inv_pos.2 (hg0 x)
  have hFr (t : ℝ) (ht : 0 ≤ t) : F (H.radius t) = t := by
    have h3 := key (fun s => (hF (H.radius s)).comp s
      (H.contDiff_radius.differentiable (by simp) s).hasDerivAt) (a := 0) (b := t) fun s hs => by
        rw [uIcc_of_le ht] at hs
        rw [hgR s hs.1, inv_mul_cancel₀ (H.deriv_radius_pos s).ne']
    have h4 : F (H.radius 0) = 0 := intervalIntegral.integral_same
    simp only [Function.comp_apply, h4] at h3
    linarith
  have hFl (x : ℝ) (hx : x < l) : F x = F (l - 1 / 2) + (x - (l - 1 / 2)) := by
    have h3 := key hF (a := l - 1 / 2) (b := x) fun s hs => by
      rw [hg2 s (hs.2.trans_lt (max_lt (by linarith) hx)), inv_one]
    linarith
  have hFt : Tendsto F atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (H.radius (max b 0))).mono fun x hx =>
      (le_max_left b 0).trans ((hFr _ (le_max_right b 0)).symm.trans_le (hFm.monotone hx))
  have hFb : Tendsto F atBot atBot :=
    (tendsto_atBot_add_const_left atBot (F (l - 1 / 2)) (tendsto_atBot_add_const_right atBot
      (-(l - 1 / 2)) tendsto_id)).congr' ((eventually_lt_atBot l).mono fun x hx => (hFl x hx).symm)
  let e := hFm.orderIsoOfSurjective F (hFs.continuous.surjective hFt hFb)
  have heF (t : ℝ) : F (e.symm t) = t := hFm.orderIsoOfSurjective_self_symm_apply F _ t
  have heF' (x : ℝ) : e.symm (F x) = x := hFm.orderIsoOfSurjective_symm_apply_self F _ x
  have he : ContDiff ℝ ∞ e.symm := e.toHomeomorph.contDiff_symm_deriv
    (fun x => (inv_pos.2 (hg0 x)).ne') hF hFs
  have hed (t : ℝ) : HasDerivAt e.symm (g (e.symm t)) t := by
    have h3 := HasDerivAt.of_local_left_inverse he.continuous.continuousAt (hF (e.symm t))
      (inv_pos.2 (hg0 _)).ne' (.of_forall heF)
    rwa [inv_inv] at h3
  refine ⟨-F (l - 1 / 2), e.symm, ?_, he, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h3 := hFm (show l - 1 / 2 < H.radius 0 by linarith [hR 0 le_rfl])
    rw [hFr 0 le_rfl] at h3
    linarith
  · rw [(hed t).deriv]
    exact hg0 _
  · rw [← heF' (H.radius t), hFr t ht]
  · rw [← heF' (l - 1 / 2 + _), hFl _ (by linarith)]
    congr 1
    ring
  · rw [(hed t).deriv, hg1 _ ht]
    exact (hf0 _ (by linarith)).2

/-- The planes across the ray of a handle, where the field has length one. -/
theorem Handle.cross_ray (H : Handle w d) {x : ℝ} (hx : x ∈ Ioo 0 H.tubeLength)
    (h : ∀ᶠ s in 𝓝 x, H.speed s = 1) :
    H.field (spacePoint (x, 0)) ⬝ᵥ H.field (spacePoint (x, 0)) = 1 ∧
      (∀ z, H.crossMul (spacePoint (x, 0)) z = I * z) ∧ H.crossArea (spacePoint (x, 0)) = 1 ∧
      ∀ z, H.crossDeriv (spacePoint (x, 0)) z = H.rate x * conj z := by
  set p := spacePoint (x, 0) with hp
  have h0 : p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧ |p 2| < H.tubeWidth := by
    simpa [hp, spacePoint, H.tubeWidth_pos] using hx
  have h1 (a : Fin 3 → ℝ) : H.vector a p = WithLp.toLp 2 a := H.vector_eq h0 a
  have h2 : H.field p = ![1, 0, 0] := by
    have h2 := H.spaceField_tube h0
    have h3 : H.spaceField p = WithLp.toLp 2 (H.field p) := h1 _
    have h4 := congrArg WithLp.ofLp (h3.symm.trans h2)
    refine h4.trans ?_
    simp [hp, spacePoint, h.self_of_nhds]
  refine ⟨by simp [h2], fun z => ?_, ?_, fun z => ?_⟩
  · have h3 : H.coord p (crossVector z) = (crossVector z).ofLp :=
      (congrArg (H.coord p) (h1 _).symm).trans (H.coord_vector p _)
    have h4 : (0 : ℝ) • H.field p + H.field p ⨯₃ H.coord p (crossVector z) = ![0, -z.im, z.re] := by
      rw [h3, h2, crossVector_apply]
      simp [spacePoint, cross_apply]
    refine (congrArg (fun u => crossPart u.2) (H.leftMul_eq p (0, crossVector z))).trans
      ((congrArg crossPart ((h1 _).trans (congrArg (WithLp.toLp 2) h4))).trans ?_)
    simp [crossPart_apply, Complex.ext_iff]
  · have h3 := H.field_apply p 0
    rw [H.frame_apply h0, H.frame_apply h0, h2] at h3
    exact h3.symm
  · have h3 : HasDerivAt (fun s : ℝ => crossPart (H.spaceField (p + s • crossVector z)))
        (H.crossDeriv p z) 0 :=
      crossPart.hasFDerivAt.comp_hasDerivAt 0 (H.hasDerivAt_spaceField p z)
    have h4 : HasDerivAt (fun s : ℝ => s • (H.rate x * conj z)) (H.rate x * conj z) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (H.rate x * conj z)
    refine h3.unique (h4.congr_of_eventuallyEq ?_)
    have h5 : deriv H.speed x = 0 := by
      have h5 : H.speed =ᶠ[𝓝 x] fun _ => 1 := h
      rw [h5.deriv_eq, deriv_const]
    have h6 (r : ℝ) : ∀ᶠ s : ℝ in 𝓝 0, |s * r| < H.tubeWidth :=
      (continuous_id.mul continuous_const).abs.continuousAt.eventually_lt_const
        (by simpa using H.tubeWidth_pos)
    filter_upwards [h6 z.re, h6 z.im] with s hs hs'
    have h7 (k : Fin 3) : (p + s • crossVector z) k = ![x, s * z.re, s * z.im] k := by
      fin_cases k <;> simp [hp, crossVector_apply, spacePoint]
    rw [H.spaceField_tube (by rw [h7, h7, h7]; exact ⟨hx, hs, hs'⟩), h7, h7, h7, crossPart_apply]
    simp [h5, Complex.ext_iff]
    exact ⟨mul_left_comm _ _ _, mul_left_comm _ _ _⟩

/-- The planes across the axis of the neck. -/
private theorem Handle.cross_neck (H : Handle w d) {t : ℝ} (ht : t ∈ Ioo 0 d)
    (hR : 0 < H.radius t) :
    let r (t : ℝ) : ℝ := 2 * Real.pi * H.radius t / w
    let q (t : ℝ) : ℝ := w / (Real.pi * H.radius t ^ 2)
    let p := spacePoint (H.radius t, 0)
    H.crossMul p (r t) = q t * I ∧ H.crossArea p * (r t * q t) = 1 ∧
      H.crossDeriv p (r t) = deriv r t ∧ H.crossDeriv p (q t * I) = deriv q t * I := by
  intro r q p
  have hs : H.stretch t = 1 := H.stretch_eq_one t ht.2.le
  have h1 := H.isLineMap 0 t ht.1 (by simpa using sq_nonneg _)
  rw [hs] at h1
  have h2 := (contMDiffAt_iff_contDiffAt.1 h1.contMDiffAt).differentiableAt (by simp)
  have hRd : HasDerivAt H.radius (deriv H.radius t) t :=
    (H.contDiff_radius.differentiable (by simp) t).hasDerivAt
  have hqd : HasDerivAt q (deriv q t) t := by
    refine DifferentiableAt.hasDerivAt ?_
    exact (differentiableAt_const w).div ((hRd.differentiableAt.pow 2).const_mul Real.pi)
      (mul_pos Real.pi_pos (pow_pos hR 2)).ne'
  have hrd : deriv r t = 2 * Real.pi * deriv H.radius t / w :=
    ((hRd.const_mul (2 * Real.pi)).div_const w).deriv
  -- the neck in the two directions
  have hn0 : neckPoint w H.radius (0, t) = p := by simp [neckPoint, p]
  have hn1 (s t : ℝ) : neckPoint w H.radius (s, t) =
      spacePoint (H.radius t * exp (2 * Real.pi * s / w * I), 0) := by
    simp [neckPoint]
  have hn2 (s t : ℝ) : neckPoint w H.radius (s * I, t) = spacePoint (H.radius t, s * q t) := by
    simp [neckPoint, q]
    ring_nf
  have hd1 (a : ℝ) : HasDerivAt (fun s : ℝ => spacePoint (a * exp (2 * Real.pi * s / w * I), 0))
      (crossVector (2 * Real.pi * a / w : ℝ)) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => (a : ℂ) * exp (2 * Real.pi * s / w * I))
        (a * (exp (2 * Real.pi * (0 : ℝ) / w * I) * (2 * Real.pi / w * I))) 0 := by
      refine ((HasDerivAt.cexp ?_).const_mul (a : ℂ))
      have h4 := (((ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (2 * Real.pi : ℂ)).div_const
        (w : ℂ)).mul_const I
      simpa using h4
    refine (isBoundedLinearMap_spacePoint.hasFDerivAt.comp_hasDerivAt 0
      (h3.prodMk (hasDerivAt_const 0 (0 : ℝ)))).congr_deriv ?_
    rw [crossVector_apply]
    change spacePoint _ = _
    simp
    ring_nf
  have hd2 (a b : ℝ) : HasDerivAt (fun s : ℝ => spacePoint (a, s * b)) (crossVector (b * I)) 0 := by
    refine (isBoundedLinearMap_spacePoint.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (a : ℂ)).prodMk ((hasDerivAt_id (0 : ℝ)).mul_const b))).congr_deriv ?_
    rw [crossVector_apply]
    change spacePoint _ = _
    simp
  have hf1 (s : ℝ) : H.spaceField (spacePoint (H.radius t * exp (2 * Real.pi * s / w * I), 0)) =
      spacePoint ((deriv H.radius t : ℝ) * exp (2 * Real.pi * s / w * I), 0) := by
    rw [← hn1]
    refine H.spaceField_neckPoint ht.1 (by simpa using sq_nonneg _) ?_
    simp only [hn1]
    exact isBoundedLinearMap_spacePoint.hasFDerivAt.comp_hasDerivAt t
      (((ofRealCLM.hasFDerivAt.comp_hasDerivAt t hRd).mul_const _).prodMk (hasDerivAt_const t 0))
  have hf2 (s : ℝ) (hs' : |s| ≤ 1) : H.spaceField (spacePoint (H.radius t, s * q t)) =
      spacePoint ((deriv H.radius t : ℝ), s * deriv q t) := by
    rw [← hn2]
    refine H.spaceField_neckPoint ht.1 (by simpa [hs] using hs') ?_
    simp only [hn2]
    exact isBoundedLinearMap_spacePoint.hasFDerivAt.comp_hasDerivAt t
      ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t hRd).prodMk (hqd.const_mul s))
  -- the differential of the neck
  have hm (v : ℂ) {u : EuclideanSpace ℝ (Fin 3)}
      (hu : HasDerivAt (fun s : ℝ => neckPoint w H.radius (s * v, t)) u 0) :
      fderiv ℝ (neckPoint w H.radius) (0, t) (v, 0) = u := by
    refine HasDerivAt.unique ?_ hu
    refine h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 (HasDerivAt.prodMk ?_ (hasDerivAt_const 0 t)) ?_
    · simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v
    · simp
  have hm1 : fderiv ℝ (neckPoint w H.radius) (0, t) (1, 0) = crossVector (r t) :=
    hm 1 (by simpa only [hn1, mul_one] using hd1 (H.radius t))
  have hm2 : fderiv ℝ (neckPoint w H.radius) (0, t) (I, 0) = crossVector (q t * I) :=
    hm I (by simpa only [hn2] using hd2 (H.radius t) (q t))
  have hX {v u : ℂ} {g g' : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : HasDerivAt g (crossVector v) 0)
      (hg0 : g 0 = p) (hg' : HasDerivAt g' (crossVector u) 0)
      (h : ∀ᶠ s in 𝓝 0, H.spaceField (g s) = g' s) : H.crossDeriv p v = u := by
    have h3 : HasDerivAt (fun s => H.spaceField (g s)) _ 0 :=
      (H.contDiff_spaceField.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg
        hg0.symm
    refine (congrArg crossPart (h3.unique (hg'.congr_of_eventuallyEq h))).trans ?_
    rw [crossPart_crossVector]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 := h1.leftMul_apply
    rw [mfderiv_eq_fderiv] at h3
    simp only [hn0, ofReal_one, one_pow, one_mul] at h3
    have h4 : leftMul H.isFrame H.field p (0, crossVector (r t)) = (0, crossVector (q t * I)) := by
      rw [← hm1, ← hm2]
      exact h3
    refine (congrArg (fun x : ℝ × EuclideanSpace ℝ (Fin 3) => crossPart x.2) h4).trans ?_
    rw [crossPart_crossVector]
  · have h3 := h1.extDeriv_apply
    rw [mfderiv_eq_fderiv, hn0] at h3
    have h4 : extDeriv (𝓡 3) H.form p ![crossVector (r t), crossVector (q t * I)] = 1 := by
      rw [← hm1, ← hm2]
      exact h3
    rw [← h4]
    refine Eq.trans ?_ (twoForm_apply _ _ _).symm
    rw [Matrix.vec3_dotProduct]
    simp [cross_apply, crossVector_apply, spacePoint, ExactField.crossArea]
    exact .inl rfl
  · rw [hrd]
    exact hX (hd1 (H.radius t)) (by simp [p]) (hd1 _) (.of_forall hf1)
  · refine hX (hd2 (H.radius t) (q t)) (by simp [p]) (hd2 (deriv H.radius t) (deriv q t)) ?_
    filter_upwards [eventually_abs_sub_lt 0 one_pos] with s hs
    exact_mod_cast hf2 s (by simpa using hs.le)

/-- **Frames along the axis** of a handle. -/
theorem Handle.exists_isAxisFrame (H : Handle w d) (hw : 0 < w) (hd : 0 < d) {σ : ℝ} (hσ : |σ| = 1)
    (h2 : 2 ≤ H.tubeLength) {T : ℝ} {γ : ℝ → ℝ} (hT : 0 < T) (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ∀ t, 0 < deriv γ t) (hγR : ∀ t ≥ 0, γ t = H.radius t)
    (hγT : ∀ t < -T + 1 / 2, γ t = H.tubeLength - 1 / 2 + (t + T))
    (hγX : ∀ t, H.tubeLength - 1 < γ t →
      H.spaceField (spacePoint (γ t, 0)) = spacePoint ((deriv γ t : ℝ), 0)) :
    ∃ (E : ℝ → ℂ →L[ℝ] ℂ) (m c : ℝ → ℝ), ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ c ∧
      (∀ t < -T + 1 / 2, (∀ y, E t y = y.re + σ * y.im * I) ∧ m t = 0 ∧ c t = 0) ∧
      (∀ t ∈ Ico 0 d, m t = 0 ∧ c t = 0 ∧ ∀ y, E t y =
        2 * Real.pi * H.radius t / w * y.re + σ * w / (Real.pi * H.radius t ^ 2) * y.im * I) ∧
      ∀ t > -T - 1 / 2, H.IsAxisFrame σ γ E m c t := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hp : ContDiff ℝ ∞ fun t => spacePoint (γ t, 0) :=
    isBoundedLinearMap_spacePoint.contDiff.comp ((ofRealCLM.contDiff.comp hγ).prodMk contDiff_const)
  have hmono : StrictMono γ := strictMono_of_deriv_pos hγ'
  have hγl (t : ℝ) (ht : -T - 1 / 2 < t) : H.tubeLength - 1 < γ t := by
    have h3 := hmono ht
    rw [hγT _ (by linarith)] at h3
    linarith
  have hj : ContDiff ℝ ∞ fun t => H.crossMul (spacePoint (γ t, 0)) :=
    contDiff_const.clm_comp (contDiff_const.clm_comp
      ((H.contDiff_leftMul.comp hp).clm_comp contDiff_const))
  have hY : ContDiff ℝ ∞ fun t => H.crossDeriv (spacePoint (γ t, 0)) :=
    contDiff_const.clm_comp (((H.contDiff_spaceField.fderiv_right le_rfl).comp hp).clm_comp
      contDiff_const)
  have hA : ContDiff ℝ ∞ H.crossArea := contDiff_twoForm H.isSmoothForm.extDeriv _ _
  have key := exists_complexFrame (a := -T - 1 / 2) (b := -T + 1 / 2) (by linarith) hσ2 hj hY
    (hA.comp hp) (fun t ht => ?_) (fun t ht => ?_)
  · obtain ⟨E, m, c, hE, hm, hc, h3, h4⟩ := key
    have hR (t : ℝ) (ht : 0 ≤ t) : 0 < H.radius t := by
      rw [← hγR t ht]
      linarith [hγl t (by linarith)]
    let r (t : ℝ) : ℝ := 2 * Real.pi * H.radius t / w
    let q (t : ℝ) : ℝ := w / (Real.pi * H.radius t ^ 2)
    have hr (t : ℝ) (ht : 0 ≤ t) : 0 < r t := div_pos (mul_pos Real.two_pi_pos (hR t ht)) hw
    have hrd : Differentiable ℝ r :=
      ((H.contDiff_radius.differentiable (by simp)).const_mul _).div_const _
    have hqd (t : ℝ) (ht : 0 ≤ t) : DifferentiableAt ℝ q t :=
      (differentiableAt_const w).div
        (((H.contDiff_radius.differentiable (by simp) t).pow 2).const_mul Real.pi)
          (mul_pos Real.pi_pos (pow_pos (hR t ht) 2)).ne'
    have hE1 (t : ℝ) (ht : t ∈ Ioo 0 d) (y : ℂ) : E t y = r t * y.re + σ * y.im * (q t * I) := by
      obtain ⟨n1, n2, -⟩ := H.cross_neck ht (hR t ht.1.le)
      obtain ⟨-, -, -, r₀, hr₀, h5, h6⟩ := h4 t (by linarith [ht.1])
      simp only [Function.comp_apply, hγR t ht.1.le] at h5 h6
      have h7 : H.crossMul (spacePoint (H.radius t, 0)) r₀ = (r₀ / r t) * (q t * I) := by
        have h7 : (r₀ : ℂ) = (r₀ / r t) • (r t : ℂ) := by
          rw [real_smul, ofReal_div, div_mul_cancel₀ _ (ofReal_ne_zero.2 (hr t ht.1.le).ne')]
        nth_rw 1 [h7]
        rw [map_smul, n1, real_smul, ofReal_div]
      have h8 : r₀ = r t := by
        have h8 : (H.crossMul (spacePoint (H.radius t, 0)) r₀).im = r₀ / r t * q t := by
          rw [h7, ← ofReal_div]
          simp
        rw [h8] at h5
        have h9 := hr t ht.1.le
        field_simp at h5
        refine (sq_eq_sq₀ hr₀.le h9.le).1 ?_
        linear_combination -r₀ ^ 2 * n2 + r t * h5
      rw [h6, h7, h8, div_self (ofReal_ne_zero.2 (hr t ht.1.le).ne'), one_mul]
    have h5 : ∀ t ∈ Ioo 0 d, m t = 0 ∧ c t = 0 ∧ ∀ y, E t y =
        2 * Real.pi * H.radius t / w * y.re + σ * w / (Real.pi * H.radius t ^ 2) * y.im * I := by
      intro t ht
      obtain ⟨-, -, n3, n4⟩ := H.cross_neck ht (hR t ht.1.le)
      obtain ⟨h5, -, h6, -⟩ := h4 t (by linarith [ht.1])
      simp only [hγR t ht.1.le] at h6
      have h7 (y : ℂ) : deriv E t y = deriv r t * y.re + σ * y.im * (deriv q t * I) := by
        have h7 : HasDerivAt (fun s => E s y) (deriv E t y) t := by
          simpa using ((hE.differentiable (by simp) t).hasDerivAt).clm_apply (hasDerivAt_const t y)
        refine h7.unique (HasDerivAt.congr_of_eventuallyEq ?_
          (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hE1 s hs y))
        exact (((hrd t).hasDerivAt.ofReal_comp).mul_const _).add
          ((((hqd t ht.1.le).hasDerivAt.ofReal_comp).mul_const I).const_mul _)
      have h8 (y : ℂ) : 2 * c t * y.im - m t * conj y = 0 := by
        refine (injective_iff_map_eq_zero _).1 h5 _ ?_
        have h8 : E t y = y.re • (r t : ℂ) + (σ * y.im) • (q t * I) := by
          rw [hE1 t ht, real_smul, real_smul]
          push_cast
          ring
        have h9 := h6 y
        rw [h7, h8, map_add, map_smul, map_smul, n3, n4, real_smul, real_smul] at h9
        push_cast at h9
        linear_combination h9
      have h9 : m t = 0 := by simpa using h8 1
      refine ⟨h9, by simpa [h9] using h8 I, fun y => ?_⟩
      rw [hE1 t ht]
      simp [r, q]
      ring
    refine ⟨E, m, c, hE, hm, hc, h3, ?_, fun t ht => ?_⟩
    · have h6 {V : Type} [TopologicalSpace V] [T2Space V] {f g : ℝ → V} (hf : Continuous f)
          (hg : ContinuousOn g (Ico 0 d)) (h : EqOn f g (Ioo 0 d)) : EqOn f g (Ico 0 d) :=
        h.of_subset_closure hf.continuousOn hg Ioo_subset_Ico_self
          (Ico_subset_Icc_self.trans (closure_Ioo hd.ne).ge)
      have h7 := h6 hm.continuous continuousOn_const fun t ht => (h5 t ht).1
      have h8 := h6 hc.continuous continuousOn_const fun t ht => (h5 t ht).2.1
      refine fun t ht => ⟨h7 ht, h8 ht, fun y => ?_⟩
      refine h6 (hE.continuous.clm_apply continuous_const) ?_ (fun t ht => (h5 t ht).2.2 y) ht
      have h9 : Continuous fun t => (H.radius t : ℂ) :=
        continuous_ofReal.comp H.contDiff_radius.continuous
      refine (((continuous_const.mul h9).div_const _).mul continuous_const).continuousOn.add
        (((ContinuousOn.div continuousOn_const (continuous_const.mul (h9.pow 2)).continuousOn
          fun t ht => ?_).mul continuousOn_const).mul continuousOn_const)
      exact mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
        (pow_ne_zero 2 (ofReal_ne_zero.2 (hR t ht.1).ne'))
    · obtain ⟨h6, h7, h8, -⟩ := h4 t ht
      exact ⟨by linarith [hγl t ht], hγ' t,
        (H.eventually_dotProduct_self _ (hγl t ht)).self_of_nhds, hγX t (hγl t ht), h6, h7, h8⟩
  · have h3 := hγT t ht.2
    obtain ⟨-, h4, h5, h6⟩ := H.cross_ray (x := γ t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ((eventually_gt_nhds (hγl t ht.1)).mono fun s hs => (H.isRayProfile.eq_of_le s hs.le).1)
    refine ⟨h4, ContinuousLinearMap.ext fun z => ?_, h5⟩
    rw [h6, (H.isRayProfile.eq_of_le _ (hγl t ht.1).le).2]
    simp
  · have h3 := hγX t (hγl t ht)
    obtain ⟨h4, h5, h6⟩ := H.crossMul_crossMul (hγ' t)
      (H.eventually_dotProduct_self _ (hγl t ht)).self_of_nhds h3
    refine ⟨h4, h5, h6, ?_, ?_⟩
    · refine (congrArg im (crossPart_apply _)).trans
        (((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivAt 0
          (H.hasDerivAt_spaceField _ 1)).unique
            ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun s => ?_)))
      exact H.vector_apply_two _ (by simp [spacePoint, crossVector_apply])
    · refine Eq.trans ?_ (H.fderiv_crossArea h3)
      refine ((hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ?_).deriv
      exact isBoundedLinearMap_spacePoint.hasFDerivAt.comp_hasDerivAt t
        ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hγ.differentiable (by simp) t).hasDerivAt).prodMk (hasDerivAt_const t 0))

end SeibergWitten.HeegaardPlug
