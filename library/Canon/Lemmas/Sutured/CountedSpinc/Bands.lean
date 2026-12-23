/-
Functions given in band coordinates about a family of circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.BandTranslate
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# Functions on bands

A family of disjoint circles on a surface has positively oriented bands inside any open set about
it.  A periodic function of the coordinates of a band that takes one value near the rims extends
by that value to the surface; it is continuous and differentiable where the function is.  A
function that is constant on the regions jumps from below to above the core by its jump.

## Main results

* `Sutured.CountedSpinc.exists_positive_bands`.
* `Sutured.CountedSpinc.bandExtend`, `Sutured.CountedSpinc.bandExtend_apply`,
  `Sutured.CountedSpinc.continuous_bandExtend`,
  `Sutured.CountedSpinc.exists_hasFDerivAt_bandExtend`.
* `Sutured.CountedSpinc.sub_eq_of_hasJump`.
-/

open Set Filter Topology Function FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.CountedSpinc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Negating the heights changes the orientation. -/
theorem isPositiveAt_flip {G : ℝ × ℝ → S} (hG : IsBand G) :
    IsPositiveAt (fun p : ℝ × ℝ => G (p.1, -p.2)) 0 ↔ ¬ IsPositiveAt G 0 := by
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G (0, 0)) (G r)
  have hd : DifferentiableAt ℝ Γ (0, 0) :=
    (HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G (0, 0)))).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun r : ℝ × ℝ => Γ (r.1, -r.2)) ((fderiv ℝ Γ (0, 0)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 0) :=
    HasFDerivAt.comp (g := Γ) (0, 0) (by simpa using hd.hasFDerivAt)
      (hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg)
  have e : HS.bandArea (fun p : ℝ × ℝ => G (p.1, -p.2)) (G (0, 0)) (0, 0) =
      -HS.bandArea G (G (0, 0)) (0, 0) := by
    simp only [HS.bandArea]
    rw [show (fun r : ℝ × ℝ => chartAt ℂ (G (0, 0)) (G (r.1, -r.2))) = fun r => Γ (r.1, -r.2)
      from rfl, h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      signedArea_map]
    simp [Γ]
  have hne : HS.bandArea G (G (0, 0)) (0, 0) ≠ 0 := by
    obtain ⟨δ, hδ, hbox⟩ :=
      HS.exists_oriented_box hG (isClosed_empty (X := S)) (φ₀ := 0) (by simp)
    exact left_ne_zero_of_mul (hbox (0, 0) (by simp [hδ.1.le]) (by simp [hδ.1.le])).2.2.ne'
  simp only [IsPositiveAt, neg_zero, e, neg_pos, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

/-- A family of disjoint circles has positively oriented bands with disjoint images inside any
open set about it. -/
theorem exists_positive_bands [SigmaCompactSpace S] {d : ℕ} {c : Fin d → Circle → S}
    (hc : CurveFamily.IsCurveFamily c) (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hne : ∀ k s, curveVelocity (fun θ => c k (Circle.exp θ)) s ≠ 0) {U : Set S} (hU : IsOpen U)
    (hcU : ∀ k, range (c k) ⊆ U) :
    ∃ G : Fin d → ℝ × ℝ → S, (∀ k, IsBand (G k)) ∧ (∀ k s, G k (s, 0) = c k (Circle.exp s)) ∧
      (∀ k, IsPositiveAt (G k) 0) ∧ (∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ∈ U) ∧
      ∀ k l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G k p = G l q → k = l := by
  have hr : ∀ k, range (fun θ => c k (Circle.exp θ)) = range (c k) := fun k =>
    Circle.exp_surjective.range_comp (c k)
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := exists_isBand (γ := fun k θ => c k (Circle.exp θ))
    (fun k => (hsm k).comp contMDiff_circleExp) (fun k θ => by simp [Circle.exp_add]) hne
    (fun k s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective k h)
      exact ⟨m, by linarith⟩)
    (fun k l hkl => by simpa only [hr, Function.onFun, comp_apply] using hc.disjoint hkl)
    hU.isClosed_compl (fun k => by rw [hr, disjoint_compl_right_iff_subset]; exact hcU k)
  classical
  set σ : Fin d → ℝ := fun k => if IsPositiveAt (G k) 0 then 1 else -1 with hσ
  refine ⟨fun k p => G k (p.1, σ k * p.2), fun k => ?_, fun k s => by simp [hG0], fun k => ?_,
    fun k p hp => of_not_not (hGK k _ ?_), fun k l p q hp hq h => hGd k l _ _ ?_ ?_ h⟩
  · simp only [hσ]
    split_ifs
    · simpa using hG k
    · simpa using BP.isBand_flip (hG k)
  · simp only [hσ]
    split_ifs with h
    · simpa using h
    · simpa using (isPositiveAt_flip (hG k)).2 h
  all_goals (simp only [hσ]; split_ifs <;> simpa)

open Classical in
/-- The function of the band coordinates `f`, extended by `x₀`. -/
def bandExtend {X : Type*} (G : ℝ × ℝ → S) (f : ℝ × ℝ → X) (x₀ : X) (q : S) : X :=
  if h : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = q then f h.choose else x₀

variable {X : Type*} {G : ℝ × ℝ → S} {f : ℝ × ℝ → X} {x₀ : X}

omit [RiemannSurface S] in
/-- In the band the extension is the function. -/
theorem bandExtend_apply (hG : IsBand G) (hf : ∀ y, Periodic (fun θ => f (θ, y)) (2 * π))
    {p : ℝ × ℝ} (hp : |p.2| < 1) : bandExtend G f x₀ (G p) = f p := by
  have h : ∃ p' : ℝ × ℝ, |p'.2| < 1 ∧ G p' = G p := ⟨p, hp, rfl⟩
  obtain ⟨h2, k, hk⟩ := hG.injective _ _ h.choose_spec.1 hp h.choose_spec.2
  rw [bandExtend, dif_pos h]
  have := (hf h.choose.2).int_mul k p.1
  rw [show h.choose = (p.1 + k * (2 * π), h.choose.2) from Prod.ext (by linarith) rfl]
  simpa [h2] using this

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Off the band the extension is the constant. -/
theorem bandExtend_of_notMem {q : S} (hq : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ q) :
    bandExtend G f x₀ q = x₀ :=
  dif_neg fun ⟨p, hp, he⟩ => hq p hp he

omit [RiemannSurface S] in
/-- The middle half of a band is compact. -/
theorem isCompact_middle (hG : IsBand G) : IsCompact (G '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) := by
  have h : G '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)) =
      G '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
    refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) le_rfl))
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(toIcoMod Real.two_pi_pos 0 p.1, p.2), ⟨?_, hp.2⟩, ?_⟩
    · simpa using Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos 0 p.1)
    · rw [toIcoMod, sub_eq_add_neg, ← neg_smul, zsmul_eq_mul, hG.periodic_int]
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous

/-- Off the middle half of the band the extension of a function that is constant near the rims
is constant. -/
theorem bandExtend_eventuallyEq_const (hG : IsBand G)
    (hf : ∀ y, Periodic (fun θ => f (θ, y)) (2 * π))
    (hrim : ∀ p : ℝ × ℝ, 1 / 2 ≤ |p.2| → f p = x₀) {q : S}
    (hq : q ∉ G '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) :
    bandExtend G f x₀ =ᶠ[𝓝 q] fun _ => x₀ := by
  filter_upwards [(isCompact_middle hG).isClosed.isOpen_compl.mem_nhds hq] with u hu
  by_cases h : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = u
  · obtain ⟨p, hp, rfl⟩ := h
    rw [bandExtend_apply hG hf hp]
    refine hrim p (le_of_lt (not_le.1 fun hle => hu ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩))
    exact abs_le.1 hle
  · exact dif_neg h

omit [RiemannSurface S] in
/-- Near a point of the strip the band maps neighbourhoods to neighbourhoods. -/
theorem map_nhds_band (hG : IsBand G) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    map G (𝓝 p) = 𝓝 (G p) := by
  refine le_antisymm hG.contMDiff.continuous.continuousAt fun V hV => ?_
  obtain ⟨O, hOV, hO, hpO⟩ := _root_.mem_nhds_iff.1
    (inter_mem (mem_map.1 hV) ((continuous_snd.abs.isOpen_preimage _ isOpen_Iio).mem_nhds hp))
  refine mem_of_superset ((hG.isOpen_image hO fun r hr => (hOV hr).2).mem_nhds
    ⟨p, hpO, rfl⟩) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact (hOV hr).1

variable [TopologicalSpace X]

omit [RiemannSurface S] in
/-- In the band the extension is continuous within a set where the function is. -/
theorem continuousWithinAt_bandExtend (hG : IsBand G)
    (hf : ∀ y, Periodic (fun θ => f (θ, y)) (2 * π)) {p : ℝ × ℝ} (hp : |p.2| < 1) {A : Set S}
    (hfp : ContinuousWithinAt f (G ⁻¹' A) p) :
    ContinuousWithinAt (bandExtend G f x₀) A (G p) := by
  rw [ContinuousWithinAt, bandExtend_apply hG hf hp, nhdsWithin, ← map_nhds_band hG hp,
    ← Filter.push_pull, tendsto_map'_iff, comap_principal]
  refine hfp.congr' ?_
  filter_upwards [nhdsWithin_le_nhds ((continuous_snd.abs.isOpen_preimage _ isOpen_Iio).mem_nhds
    (show p ∈ (fun r : ℝ × ℝ => |r.2|) ⁻¹' Iio 1 from hp))] with r hr
  exact (bandExtend_apply hG hf hr).symm

/-- The extension of a continuous periodic function that is constant near the rims. -/
theorem continuous_bandExtend (hG : IsBand G)
    (hf : ∀ y, Periodic (fun θ => f (θ, y)) (2 * π))
    (hrim : ∀ p : ℝ × ℝ, 1 / 2 ≤ |p.2| → f p = x₀)
    (hc : ∀ p : ℝ × ℝ, |p.2| < 1 → ContinuousAt f p) : Continuous (bandExtend G f x₀) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ G '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))
  · obtain ⟨p, hp, rfl⟩ := hq
    have hp' : |p.2| < 1 := lt_of_le_of_lt (abs_le.2 hp.2) (by norm_num)
    exact (continuousWithinAt_univ _ _).1
      (continuousWithinAt_bandExtend hG hf hp' (hc p hp').continuousWithinAt)
  · exact continuousAt_const.congr (bandExtend_eventuallyEq_const hG hf hrim hq).symm

omit [TopologicalSpace X] in
/-- The derivative of the extension in the chart at a point of the band. -/
theorem exists_hasFDerivAt_bandExtend {f : ℝ × ℝ → ℂ} {x₀ : ℂ} (hG : IsBand G)
    (hpos : IsPositiveAt G 0) (hf : ∀ y, Periodic (fun θ => f (θ, y)) (2 * π))
    {p : ℝ × ℝ} (hp : |p.2| < 1) {L : ℝ × ℝ →L[ℝ] ℂ} (hL : HasFDerivAt f L p) :
    ∃ L' : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun u => bandExtend G f x₀ ((chartAt ℂ (G p)).symm u)) L'
        (chartAt ℂ (G p) (G p)) ∧
      ∃ a : ℝ, 0 < a ∧ signedArea (L' 1) (L' Complex.I) = a * signedArea (L (1, 0)) (L (0, 1)) := by
  set φ := chartAt ℂ (G p)
  set Γ : ℝ × ℝ → ℂ := fun r => φ (G r)
  set D := fderiv ℝ Γ p
  have hcd := HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G p))
  have hpos' : 0 < signedArea (D (1, 0)) (D (0, 1)) := hG.bandArea_pos hpos hp
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have h1 := signedArea_map D v (0, 1)
    have h2 := signedArea_map D (1, 0) v
    rw [hv] at h1 h2
    simp [signedArea] at h1 h2
    refine Prod.ext (h1.resolve_right ?_) (h2.resolve_right ?_) <;>
      exact fun h => hpos'.ne' (by simp [signedArea, h])
  have hrank : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := (D.toLinearMap.linearEquivOfInjective hinj hrank).toContinuousLinearEquiv
  have he : (e : ℝ × ℝ →L[ℝ] ℂ) = D := ContinuousLinearMap.ext fun v => rfl
  have hΓ : HasStrictFDerivAt Γ (e : ℝ × ℝ →L[ℝ] ℂ) p := by
    rw [he]; exact hcd.hasStrictFDerivAt one_ne_zero
  have hev : ∀ᶠ u in 𝓝 (Γ p), bandExtend G f x₀ (φ.symm u) = f (hΓ.localInverse Γ e p u) := by
    have h1 : Tendsto (hΓ.localInverse Γ e p) (𝓝 (Γ p)) (𝓝 p) := hΓ.localInverse_tendsto
    filter_upwards [hΓ.eventually_right_inverse,
      h1.eventually ((continuous_snd.abs.isOpen_preimage _ isOpen_Iio).mem_nhds
        (show p ∈ (fun r : ℝ × ℝ => |r.2|) ⁻¹' Iio 1 from hp)),
      h1.eventually (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (mem_chart_source ℂ (G p))))] with u hu h2 h3
    rw [← bandExtend_apply (x₀ := x₀) hG hf h2]
    congr 1
    conv_lhs => rw [← hu]
    exact φ.left_inv h3
  have hinv : HasFDerivAt (hΓ.localInverse Γ e p) (e.symm : ℂ →L[ℝ] ℝ × ℝ) (Γ p) :=
    hΓ.to_localInverse.hasFDerivAt
  have hat : hΓ.localInverse Γ e p (Γ p) = p := hΓ.localInverse_apply_image
  refine ⟨L.comp (e.symm : ℂ →L[ℝ] ℝ × ℝ),
    ((hat.symm ▸ hL).comp (Γ p) hinv).congr_of_eventuallyEq hev,
    (signedArea (D (1, 0)) (D (0, 1)))⁻¹, inv_pos.2 hpos', ?_⟩
  have h1 := signedArea_map D (e.symm 1) (e.symm Complex.I)
  have hD : ∀ v, D (e.symm v) = v := fun v => e.apply_symm_apply v
  rw [hD, hD] at h1
  rw [show signedArea 1 Complex.I = 1 by simp [signedArea]] at h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [signedArea_map, eq_inv_of_mul_eq_one_left h1.symm]

/-- **The jump across the core.**  A function that is constant on the regions of the complement
of closed curves is larger above the core than below by its jump. -/
theorem sub_eq_of_hasJump (hG : IsBand G) (hpos : IsPositiveAt G 0) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (hinj : Injective c)
    (hv : ∀ s, velocity c s ≠ 0) (hcG : ∀ s, G (s, 0) = c (Circle.exp s)) {C C' : Set S}
    (hC : IsClosed C) (hC' : IsClosed C') (hCC' : C ⊆ range c ∪ C') {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ w ∈ connectedComponentIn Cᶜ u, g w = g u) {θ r : ℝ} {n : ℤ}
    (hn : HasJump g c θ n) (hθ : G (θ, 0) ∉ C') (hr : 0 < r)
    (hoff : ∀ t ∈ Icc (-r) r, t ≠ 0 → G (θ, t) ∉ C) :
    g (G (θ, r)) - g (G (θ, -r)) = n := by
  have h := HS.sub_eq_of_band_segment hG hC hg hinj hc hv (φ := θ) (h := fun _ => (0 : ℝ))
    (differentiableAt_const _) (fun s => (hcG s).symm) hn hC' hCC' hθ
    (mem_chart_source ℂ (G (θ, 0))) hr (by simpa using hoff)
  simpa using h.1 (hG.bandArea_pos hpos (by simp))

end Sutured.CountedSpinc
