/-
The tubes in a level as charts of the level.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.FramedCores
import Canon.Lemmas.Links5.Proofs.Cerf.LevelChart

/-!
# Tubes as charts of the level

Over less than a period a tube is a chart of the level.  In it one reads to which side another tube
pushes its core off, and where a chart of the level meets the real parallels of the tube.

## Main results

* `Links5.Cerf.isLevelChart_tube`: a tube is a chart.
* `Links5.Cerf.isFramed_of_eventually`: tubes whose parallels run over the parallels of another one.
* `Links5.Cerf.eventually_eq_of_plane`: a plane of a chart which consists of real parallels.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {h : M → ℝ} {m : ℕ} {T : Fin m → ℝ × ℂ → M}

/-- The parallels of the core of a tube at a compact set of points of the normal plane form a
compact set. -/
theorem isCompact_image_tube {S : Set M} (hT : IsTubeSystem S T) (i : Fin m) {K : Set ℂ}
    (hK : IsCompact K) : IsCompact (T i '' (univ ×ˢ K)) := by
  have e : T i '' (univ ×ˢ K) = T i '' (Icc (0 : ℝ) (2 * π) ×ˢ K) := by
    refine (image_subset_iff.2 ?_).antisymm (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro ⟨s, w⟩ ⟨-, hw⟩
    obtain ⟨s', hs', e⟩ := hT.exists_mem_Icc i s w
    exact ⟨(s', w), ⟨hs', hw⟩, e.symm⟩
  rw [e]
  exact (isCompact_Icc.prod hK).image (hT.contMDiff i).continuous

/-- Over less than a period a tube is a chart of the level. -/
theorem isLevelChart_tube (hT : IsTubeSystem {x | h x = 0} T) (i : Fin m) (t : ℝ) :
    IsLevelChart h (T i) {p | |p.1 - t| < π} := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const,
    (contMDiff_prod_iff.1 (hT.contMDiff i)).contMDiffOn, fun p hp q hq e => ?_,
    fun p _ => mfderiv_prod_eq (T i) p ▸ hT.mfderiv_injective i p, fun p _ => hT.mem i p⟩
  obtain ⟨-, hw, k, hk⟩ := hT.injective i i p.1 q.1 p.2 q.2 e
  have h1 : |(k : ℝ) * (2 * π)| < 2 * π := by
    rw [← hk, show p.1 - q.1 = (p.1 - t) - (q.1 - t) by ring]
    exact (abs_sub _ _).trans_lt
      (by linarith [show |p.1 - t| < π from hp, show |q.1 - t| < π from hq])
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h1
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact Prod.ext hk hw

/-- The vector space of a tube has dimension three. -/
theorem finrank_real_prod_complex : Module.finrank ℝ (ℝ × ℂ) = 3 := by
  simp [Complex.finrank_real_complex]

variable [IsManifold (𝓡 4) ∞ M]

/-- **A tube whose parallels run over those of another one is framed by it.** -/
theorem isFramed_of_eventually (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (i : Fin m) {V : ℝ × ℂ → M} (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ V)
    (hVl : ∀ p, h (V p) = 0) {t : ℝ}
    (hVd : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) V (t, 0))) {s w r : ℝ} (hr : 0 < r)
    (h0 : V (t, 0) = T i (s, w))
    (hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), ∃ s' : ℝ, V (p.1, p.2) = T i (s', (w + r * p.2 : ℝ))) :
    IsFramed V t (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (s, w) ((0 : ℝ), (1 : ℂ))) := by
  have hV' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ V := contMDiff_prod_iff.1 hV
  obtain ⟨c, hc0, hc⟩ := (isLevelChart_tube hT i s).exists_coord hh hreg finrank_real_prod_complex
    (q := (s, (w : ℂ))) (by simp [Real.pi_pos]) (Eventually.of_forall fun p => ⟨hV' p, hVl p⟩) h0
  set D := fderiv ℝ c (t, 0)
  have hD : HasFDerivAt c D (t, 0) := (hc.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4), ∀ v : ℝ × ℂ,
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (s, w) v = L v := ⟨_, fun _ => rfl⟩
  have hVD : ∀ v : ℝ × ℂ, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) V (t, 0) v = L (D v) := fun v => by
    rw [← hL, mfderiv_prod_eq, mfderiv_prod_eq]
    exact mfderiv_eq_of_coord ((contMDiff_prod_iff.1 (hT.contMDiff i)).mdifferentiableAt (by simp))
      hD.differentiableAt hc0 (hc.mono fun p hp => hp.2.2) v
  -- the normal coordinate
  have hline : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), (c (p.1, p.2)).2 = (w + r * p.2 : ℝ) := by
    have hι : Tendsto (fun p : ℝ × ℝ => ((p.1, (p.2 : ℂ)) : ℝ × ℂ)) (𝓝 (t, 0)) (𝓝 (t, 0)) :=
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).tendsto' _ _ (by simp)
    filter_upwards [hev, hι.eventually hc] with p ⟨s', hs'⟩ hp
    exact (hT.injective i i _ _ _ _ (hp.2.2.trans hs')).2.1
  have h1 : (D (1, 0)).2 = 0 := by
    have e1 : HasDerivAt (fun x : ℝ => (c (x, 0)).2) (D (1, 0)).2 t :=
      HasFDerivAt.comp_hasDerivAt (l := fun p => (c p).2) (f := fun x : ℝ => (x, (0 : ℂ))) t hD.snd
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    refine e1.unique ((hasDerivAt_const t (w : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hline] with x hx
    simpa using hx
  have h2 : (D (0, 1)).2 = r := by
    have e0 : HasDerivAt (fun x : ℝ => ((t, (x : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk
        (by simpa only [id, Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
    have e1 : HasDerivAt (fun x : ℝ => (c (t, x)).2) (D (0, 1)).2 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun p => (c p).2)
        (l' := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp D) 0
        (by simpa only [Complex.ofReal_zero] using hD.snd) e0
    have e2 : HasDerivAt (fun x : ℝ => ((w + r * x : ℝ) : ℂ)) r 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul r).const_add w).ofReal_comp
      simpa using this
    refine e1.unique (e2.congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hline] with x hx
    exact hx
  have h3 : (D (1, 0)).1 ≠ 0 := fun h => by
    have e1 : D (1, 0) = 0 := Prod.ext h h1
    have e2 := hVd (a₁ := ((1 : ℝ), (0 : ℂ))) (a₂ := ((0 : ℝ), (0 : ℂ))) (by
      rw [hVD, hVD, e1, Prod.mk_zero_zero, map_zero D])
    exact one_ne_zero (congrArg Prod.fst e2 : (1 : ℝ) = 0)
  refine ⟨r⁻¹, -(r⁻¹ * (D (0, 1)).1 / (D (1, 0)).1), inv_pos.2 hr, ?_⟩
  have e : ((0 : ℝ), (1 : ℂ)) = r⁻¹ • D (0, 1) +
      (-(r⁻¹ * (D (0, 1)).1 / (D (1, 0)).1)) • D (1, 0) := by
    refine Prod.ext ?_ ?_
    · simp
      field_simp
      simp
    · simp [h1, h2, hr.ne']
  rw [frameVec, coreVec, hVD, hVD, hL, ← map_smul L, ← map_smul L, ← map_add L, ← e]

/-- A function which vanishes on a coordinate plane near a point, and whose differential at the
point does not vanish, has no other zeros near the point. -/
theorem eventually_eq_of_plane {f : ℝ × ℝ × ℝ → ℝ} {f' : ℝ × ℝ × ℝ →L[ℝ] ℝ} {q : ℝ × ℝ × ℝ}
    (hf : HasStrictFDerivAt f f' q) (hf' : f' ≠ 0)
    (h0 : ∀ᶠ p in 𝓝 q, p.2.1 = q.2.1 → f p = 0) : ∀ᶠ p in 𝓝 q, f p = 0 → p.2.1 = q.2.1 := by
  -- the differential vanishes along the plane
  have h1 : ∀ a c : ℝ, f' (a, 0, c) = 0 := fun a c => by
    have e0 : HasDerivAt (fun r : ℝ => q + r • ((a, 0, c) : ℝ × ℝ × ℝ)) (a, 0, c) 0 := by
      simpa only [one_smul, id] using
        ((hasDerivAt_id (0 : ℝ)).smul_const ((a, 0, c) : ℝ × ℝ × ℝ)).const_add q
    have e1 : HasDerivAt (fun r : ℝ => f (q + r • ((a, 0, c) : ℝ × ℝ × ℝ))) (f' (a, 0, c)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := f) (l' := f') 0
        (by simpa only [zero_smul, add_zero] using hf.hasFDerivAt) e0
    refine e1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have h2 := e0.continuousAt.eventually (by simpa only [zero_smul, add_zero] using h0)
    filter_upwards [h2] with r hr using hr (by simp)
  have hκ : f' (0, 1, 0) ≠ 0 := fun hκ => hf' <| ContinuousLinearMap.ext fun v => by
    have e : v = (v.1, 0, v.2.2) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) := by simp
    rw [e, map_add, map_smul, hκ, h1]
    simp
  have hπ : Tendsto (fun p : ℝ × ℝ × ℝ => (p, ((p.1, q.2.1, p.2.2) : ℝ × ℝ × ℝ))) (𝓝 q)
      (𝓝 (q, q)) := Continuous.tendsto' (by fun_prop) _ _ rfl
  have hπ2 : Tendsto (fun p : ℝ × ℝ × ℝ => ((p.1, q.2.1, p.2.2) : ℝ × ℝ × ℝ)) (𝓝 q) (𝓝 q) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [hπ.eventually ((hasStrictFDerivAt_iff_isLittleO.1 hf).def
    (half_pos (abs_pos.2 hκ))), hπ2.eventually h0] with p hp hp0 hfp
  have e : p - (p.1, q.2.1, p.2.2) = (p.2.1 - q.2.1) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  have h3 : ‖((0, 1, 0) : ℝ × ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  rw [hfp, hp0 rfl, e, map_smul, norm_smul, h3, smul_eq_mul, mul_one, sub_zero, zero_sub, norm_neg,
    norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hp
  have h4 := abs_pos.2 hκ
  by_contra hne
  have h5 := abs_pos.2 (sub_ne_zero.2 hne)
  nlinarith [mul_pos h4 h5]

/-- **A plane of a chart which consists of real parallels of a tube** contains all points near it
that lie on real parallels. -/
theorem eventually_plane_of_parallel [T2Space M] (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (i : Fin m) {β : ℝ × ℝ × ℝ → M} {O : Set (ℝ × ℝ × ℝ)} (hβ : IsLevelChart h β O)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ O) {s₀ : ℝ}
    (hq0 : ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β q = T i (t, u) → q.2.1 = s₀)
    (hpl : ∀ᶠ p in 𝓝 q, p.2.1 = s₀ → ∃ t u : ℝ, β p = T i (t, u)) :
    ∀ᶠ p in 𝓝 q, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β p = T i (t, u) → p.2.1 = s₀ := by
  have hβq := (hβ.eventually hq).self_of_nhds.1
  by_cases h0 : β q ∈ T i '' (univ ×ˢ (Complex.ofReal '' Icc (0 : ℝ) 1))
  · obtain ⟨⟨t, _⟩, ⟨-, u, hu, rfl⟩, e⟩ := h0
    have hs := hq0 t u hu e.symm
    obtain ⟨c, hc0, hc⟩ := (isLevelChart_tube hT i t).exists_coord hh hreg finrank_real_prod_complex
      (q := (t, (u : ℂ))) (by simp [Real.pi_pos]) (hβ.eventually hq) e.symm
    have hcs := hc.self_of_nhds.1
    set D := fderiv ℝ c q
    have hD : HasStrictFDerivAt c D q := hcs.hasStrictFDerivAt (by simp)
    -- the coordinates have an injective differential
    have hDi : Injective D := fun v v' e => hβ.mfderiv_injective q hq <| by
      have key := mfderiv_eq_of_coord
        ((contMDiff_prod_iff.1 (hT.contMDiff i)).mdifferentiableAt (by simp))
        hD.hasFDerivAt.differentiableAt hc0 (hc.mono fun p hp => hp.2.2)
      exact (key v).trans ((congrArg _ e).trans (key v').symm)
    have hDs : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℂ)) (by simp [Complex.finrank_real_complex])).1 hDi
    have hF : HasStrictFDerivAt (fun p => (c p).2.im)
        (Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp D)) q :=
      (Complex.imCLM.hasStrictFDerivAt (x := (c q).2)).comp q hD.snd
    have hF' : Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp D) ≠ 0 := fun h0 => by
      obtain ⟨v, hv⟩ := hDs (0, Complex.I)
      have := DFunLike.congr_fun h0 v
      simp [hv] at this
    have key := eventually_eq_of_plane hF hF' (by
      filter_upwards [hc, hpl] with p hp hp' hps
      obtain ⟨t', u', e'⟩ := hp' (hps.trans hs)
      rw [(hT.injective i i _ _ _ _ (hp.2.2.trans e')).2.1, Complex.ofReal_im])
    filter_upwards [key, hc] with p hp hp' t' u' _ e'
    rw [← hs]
    refine hp ?_
    rw [(hT.injective i i _ _ _ _ (hp'.2.2.trans e')).2.1, Complex.ofReal_im]
  · have hcl : IsClosed (T i '' (univ ×ˢ (Complex.ofReal '' Icc (0 : ℝ) 1))) :=
      (isCompact_image_tube hT i (isCompact_Icc.image Complex.continuous_ofReal)).isClosed
    filter_upwards [hβq.continuousAt.eventually (hcl.isOpen_compl.eventually_mem h0)]
      with p hp t u hu e
    exact absurd ⟨(t, (u : ℂ)), ⟨mem_univ _, u, hu, rfl⟩, e.symm⟩ hp

end Links5.Cerf
