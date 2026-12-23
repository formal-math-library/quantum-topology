/-
A level curve of an annulus which is transverse to a given simple closed curve.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Skein.FramedLink
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Level curves of an annulus transverse to a simple closed curve

Let `τ` be an embedded annulus of a surface `S` and `c` a smooth closed curve of `S`.  Where `c`
runs in the open annulus it has a height, the second coordinate of `τ⁻¹ ∘ c`, and the level curve
`τ (·, v)` fails to be transverse to `c` at a common point only if `v` is a critical value of the
height.  By Sard's theorem in dimension one the critical values form a null set, so some level
`|v| < 1` has a level curve transverse to `c` wherever the two meet.

## Main results

* `Skein.KCF.exists_hasDerivAt_zero_of_not_isTransverseAt`: near a point where a level curve of
  `τ` meets `c` without being transverse to it, the height of `c` in the band is a function with
  derivative zero at that point (inverse function theorem in a chart of `S`).
* `Skein.KCF.exists_level_isTransverseAt`: some level curve of an annulus is transverse to a given
  simple closed curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.KCF

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map from a vector space to a manifold, read in the chart at the image of a point, is
smooth at that point. -/
private theorem contDiffAt_extChartAt_comp {f : F → S} {x : F} {n : WithTop ℕ∞}
    (hf : ContMDiffAt 𝓘(ℝ, F) I n f x) : ContDiffAt ℝ n (extChartAt I (f x) ∘ f) x := by
  have h := (contMDiffAt_iff.1 hf).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, id] at h
  exact h

/-- A map from a vector space to a manifold, read in the chart at the image of a point, has its
manifold derivative at that point as derivative. -/
private theorem hasFDerivAt_extChartAt_comp {f : F → S} {x : F} {f' : F →L[ℝ] E}
    (hf : HasMFDerivAt 𝓘(ℝ, F) I f x f') : HasFDerivAt (extChartAt I (f x) ∘ f) f' x := by
  have h := hf.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id] at h
  exact hasFDerivWithinAt_univ.1 h

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Let the level curve `τ (·, v₀)` of a map `τ` of the plane into a surface, immersive at
`(t₀, v₀)` with `|v₀| < 1`, meet the curve `c` at `τ (t₀, v₀) = c x` without being transverse to
it there.  Then near `x` the curve `c` stays in the image of the strip `|v| < 1`, at a height
`w` which has derivative zero at `x`. -/
theorem exists_hasDerivAt_zero_of_not_isTransverseAt (hE : Module.finrank ℝ E = 2)
    {τ : ℝ × ℝ → S} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ τ) {c : ℝ → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {t₀ v₀ x : ℝ} (hv₀ : |v₀| < 1)
    (himm : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I τ (t₀, v₀)))
    (h : τ (t₀, v₀) = c x) (hnt : ¬ IsTransverseAt I (fun t => τ (t, v₀)) c t₀ x) :
    ∃ w : ℝ → ℝ, HasDerivAt w 0 x ∧ ∀ᶠ t' in 𝓝 x, |w t'| < 1 ∧ ∃ t, τ (t, w t') = c t' := by
  set p₀ : ℝ × ℝ := (t₀, v₀) with hp₀
  set φ := extChartAt I (τ p₀) with hφ
  -- the band in the chart
  have hF : ContDiffAt ℝ ∞ (φ ∘ τ) p₀ := contDiffAt_extChartAt_comp hτ.contMDiffAt
  let A : (ℝ × ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I τ p₀
  have hF' : HasFDerivAt (φ ∘ τ) A p₀ :=
    hasFDerivAt_extChartAt_comp (hτ.mdifferentiableAt (by simp)).hasMFDerivAt
  -- the differential is an isomorphism
  have hA : Function.Injective A := himm
  have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [hE, Module.finrank_prod, Module.finrank_self]
  let A' : (ℝ × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hA hfin).toContinuousLinearEquiv
  have hA' : (A' : (ℝ × ℝ) →L[ℝ] E) = A := by
    ext <;> rfl
  have hF'' : HasFDerivAt (φ ∘ τ) (A' : (ℝ × ℝ) →L[ℝ] E) p₀ := by
    rw [hA']
    exact hF'
  -- the inverse function theorem
  let Φ := hF.toOpenPartialHomeomorph (φ ∘ τ) hF'' (by simp)
  have hΦ : (Φ : ℝ × ℝ → E) = φ ∘ τ := hF.toOpenPartialHomeomorph_coe hF'' _
  have hp₀Φ : p₀ ∈ Φ.source := hF.mem_toOpenPartialHomeomorph_source hF'' _
  have hq₀Φ : φ (τ p₀) ∈ Φ.target := hF.image_mem_toOpenPartialHomeomorph_target hF'' _
  have hsymm : Φ.symm (φ (τ p₀)) = p₀ := by
    have := Φ.left_inv hp₀Φ
    rwa [hΦ] at this
  have hG : HasFDerivAt Φ.symm (A'.symm : E →L[ℝ] ℝ × ℝ) (φ (τ p₀)) :=
    Φ.hasFDerivAt_symm hq₀Φ (by rw [hsymm, hΦ]; exact hF'')
  -- the curve in the chart
  have hφc : extChartAt I (c x) = φ := by rw [hφ, h]
  have hC : HasDerivAt (φ ∘ c) (velocity I c x) x := by
    let B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I c x
    have h1 : HasFDerivAt (extChartAt I (c x) ∘ c) B x :=
      hasFDerivAt_extChartAt_comp (hc.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hφc] at h1
    exact h1.hasDerivAt
  have hCx : (φ ∘ c) x = φ (τ p₀) := by rw [Function.comp_apply, h]
  have hGC : HasDerivAt (Φ.symm ∘ (φ ∘ c)) (A'.symm (velocity I c x)) x := by
    have hG' : HasFDerivAt Φ.symm (A'.symm : E →L[ℝ] ℝ × ℝ) ((φ ∘ c) x) := by
      rw [hCx]
      exact hG
    exact hG'.comp_hasDerivAt x hC
  let w : ℝ → ℝ := fun t' => (Φ.symm (φ (c t'))).2
  have hw : HasDerivAt w (A'.symm (velocity I c x)).2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hGC
  -- the velocity of the level curve
  have hγ : velocity I (fun t => τ (t, v₀)) t₀ = A (1, 0) := by
    have hγsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => τ (t, v₀)) :=
      hτ.comp (contMDiff_iff_contDiff.2 (by fun_prop))
    let B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => τ (t, v₀)) t₀
    have h0 : HasFDerivAt (φ ∘ fun t => τ (t, v₀)) B t₀ :=
      hasFDerivAt_extChartAt_comp (hγsm.mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasDerivAt (φ ∘ fun t => τ (t, v₀)) (velocity I (fun t => τ (t, v₀)) t₀) t₀ :=
      h0.hasDerivAt
    have h2 : HasDerivAt ((φ ∘ τ) ∘ fun t : ℝ => (t, v₀)) (A (1, 0)) t₀ :=
      hF'.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ v₀))
    exact h1.unique h2
  -- non-transversality kills the derivative
  have hzero : (A'.symm (velocity I c x)).2 = 0 := by
    unfold IsTransverseAt at hnt
    push Not at hnt
    obtain ⟨a, b, hab, hne⟩ := hnt
    rw [hγ] at hab
    have h3 := congrArg A'.symm hab
    have hA1 : A'.symm (A (1, 0)) = (1, 0) := by
      rw [← hA']
      exact A'.symm_apply_apply _
    rw [map_add, map_smul, map_smul, hA1, map_zero] at h3
    have h31 := congrArg Prod.fst h3
    have h32 := congrArg Prod.snd h3
    simp at h31 h32
    rcases h32 with hb | h0
    · exfalso
      rw [hb] at h31
      simp at h31
      exact hne h31 hb
    · exact h0
  refine ⟨w, hzero ▸ hw, ?_⟩
  -- near `x` the curve stays in the image of the local inverse
  have hcont : ContinuousAt (Φ.symm ∘ (φ ∘ c)) x := hGC.continuousAt
  have hW : {p : ℝ × ℝ | τ p ∈ φ.source ∧ |p.2| < 1} ∈ 𝓝 p₀ := by
    refine inter_mem
      (hτ.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)) ?_
    exact (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hv₀
  have e1 : ∀ᶠ t' in 𝓝 x, c t' ∈ φ.source :=
    hc.continuous.continuousAt.preimage_mem_nhds
      (by rw [← h]; exact extChartAt_source_mem_nhds _)
  have e2 : ∀ᶠ t' in 𝓝 x, (φ ∘ c) t' ∈ Φ.target :=
    hC.continuousAt.preimage_mem_nhds (by rw [hCx]; exact Φ.open_target.mem_nhds hq₀Φ)
  have e3 : ∀ᶠ t' in 𝓝 x,
      (Φ.symm ∘ (φ ∘ c)) t' ∈ {p : ℝ × ℝ | τ p ∈ φ.source ∧ |p.2| < 1} :=
    hcont.preimage_mem_nhds (by rw [Function.comp_apply, hCx, hsymm]; exact hW)
  filter_upwards [e1, e2, e3] with t' h1 h2 h3
  refine ⟨h3.2, (Φ.symm (φ (c t'))).1, ?_⟩
  have h4 : Φ (Φ.symm (φ (c t'))) = φ (c t') := Φ.right_inv h2
  rw [hΦ] at h4
  exact φ.injOn h3.1 h1 h4

/-- **Sard's theorem for the levels of an annulus.**  Some level curve `τ (·, v)`, `|v| < 1`, of
an annulus `τ` in a surface is transverse to a given simple closed curve `c` wherever the two
meet: `v` is a regular value of the height of `c` in the annulus, the second coordinate of
`τ⁻¹ ∘ c`. -/
theorem exists_level_isTransverseAt (hE : Module.finrank ℝ E = 2) {τ : ℝ × ℝ → S}
    (hτ : IsBandFamily I (fun _ : Fin 1 => τ)) {c : ℝ → S} (hc : IsLoop I c) :
    ∃ v : ℝ, |v| < 1 ∧ ∀ t t', τ (t, v) = c t' → IsTransverseAt I (fun t => τ (t, v)) c t t' := by
  classical
  obtain ⟨hsm, -, himm, hinj, -⟩ := hτ
  -- the height of `c` in the band
  let u : ℝ → ℝ := fun t' => if h : ∃ v, |v| < 1 ∧ ∃ t, τ (t, v) = c t' then h.choose else 0
  have hu : ∀ t' t v, |v| < 1 → τ (t, v) = c t' → u t' = v := by
    intro t' t v hv h
    have hex : ∃ v, |v| < 1 ∧ ∃ t, τ (t, v) = c t' := ⟨v, hv, t, h⟩
    obtain ⟨hv', t₁, h₁⟩ := hex.choose_spec
    have hut : u t' = hex.choose := dif_pos hex
    rw [hut]
    exact (hinj 0 0 t₁ hex.choose t v hv'.le hv.le (h₁.trans h.symm)).2.1
  -- the parameters of `c` at which some level curve is not transverse to `c`
  let s : Set ℝ :=
    {t' | ∃ t v, |v| < 1 ∧ τ (t, v) = c t' ∧ ¬ IsTransverseAt I (fun t => τ (t, v)) c t t'}
  have hs : ∀ x ∈ s, HasFDerivWithinAt u (0 : ℝ →L[ℝ] ℝ) s x := by
    rintro x ⟨t₀, v₀, hv₀, h, hnt⟩
    obtain ⟨w, hw, hev⟩ := exists_hasDerivAt_zero_of_not_isTransverseAt hE (hsm 0) hc.contMDiff
      hv₀ (himm 0 t₀ v₀ hv₀.le) h hnt
    have huw : u =ᶠ[𝓝 x] w := by
      filter_upwards [hev] with t' ht'
      obtain ⟨h1, t, h2⟩ := ht'
      exact hu t' t (w t') h1 h2
    have hux : HasDerivAt u 0 x := hw.congr_of_eventuallyEq huw
    simpa using hux.hasFDerivAt.hasFDerivWithinAt
  have hnull : MeasureTheory.volume (u '' s) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume hs
      (fun x _ => by simp)
  have hnot : ¬ Ioo (-1 : ℝ) 1 ⊆ u '' s := by
    intro hsub
    have h0 := MeasureTheory.measure_mono_null hsub hnull
    rw [Real.volume_Ioo] at h0
    norm_num at h0
  obtain ⟨v, hv, hvs⟩ := not_subset.1 hnot
  have hv' : |v| < 1 := abs_lt.2 hv
  refine ⟨v, hv', fun t t' h => ?_⟩
  by_contra hnt
  exact hvs ⟨t', ⟨t, v, hv', h, hnt⟩, hu t' t v hv' h⟩

end Skein.KCF
