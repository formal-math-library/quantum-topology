/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.SLn.Web
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Changes of parameter of framed curves

A change of parameter between two curves with nowhere vanishing velocity that is only known to
be continuous is smooth, and it multiplies the velocity by its derivative.  The coefficients by
which one continuous framing is expressed through another and the velocity are continuous.

## Main statements

* `Skein.contDiffOn_of_comp_eq`: a continuous solution `φ` of `g ∘ φ = h` is smooth where `g` is
  regular.
* `Skein.contDiffOn_of_proj_eq`, `Skein.curveVelocity_eq_smul`: changes of parameter of curves.
* `Skein.IsReparametrisation`: one framed curve is the other, run through at other times.
* `Skein.isReparametrisation_of_exists`: pointwise conditions suffice.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein

/-- A continuous solution of `g ∘ φ = h` is differentiable where `g` has non-zero derivative. -/
theorem hasDerivWithinAt_of_comp_eq {g h φ : ℝ → ℝ} {s u : Set ℝ} {t g' h' : ℝ}
    (hg : HasDerivWithinAt g g' u (φ t)) (hg0 : g' ≠ 0) (hh : HasDerivWithinAt h h' s t)
    (hφ : ContinuousWithinAt φ s t) (hmaps : MapsTo φ s u) (ht : t ∈ s)
    (heq : ∀ r ∈ s, g (φ r) = h r) : HasDerivWithinAt φ (h' / g') s t := by
  have hst : Tendsto φ (𝓝[s] t) (𝓝[u] (φ t)) := hφ.tendsto_nhdsWithin hmaps
  have h1 := HasFDerivWithinAt.of_comp_of_leftInverse hst hg.hasFDerivWithinAt
    hh.hasFDerivWithinAt (eventually_nhdsWithin_of_forall heq)
    (f'symm := ContinuousLinearMap.toSpanSingleton ℝ g'⁻¹)
    (fun x => by simp [hg0]) ht
  simpa [hasDerivWithinAt_iff_hasFDerivWithinAt, div_eq_mul_inv,
    ContinuousLinearMap.comp_toSpanSingleton] using h1

/-- A continuous solution of `g ∘ φ = h` is smooth where `g` is smooth with non-zero derivative. -/
theorem contDiffOn_of_comp_eq {g h φ : ℝ → ℝ} {s u : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hu : UniqueDiffOn ℝ u) (hg : ContDiffOn ℝ ∞ g u) (hh : ContDiffOn ℝ ∞ h s)
    (hg0 : ∀ r ∈ s, derivWithin g u (φ r) ≠ 0) (hφ : ContinuousOn φ s) (hmaps : MapsTo φ s u)
    (heq : ∀ r ∈ s, g (φ r) = h r) : ContDiffOn ℝ ∞ φ s := by
  have hd : ∀ r ∈ s, HasDerivWithinAt φ (derivWithin h s r / derivWithin g u (φ r)) s r :=
    fun r hr => hasDerivWithinAt_of_comp_eq
      ((hg.differentiableOn (by simp) _ (hmaps hr)).hasDerivWithinAt) (hg0 r hr)
      ((hh.differentiableOn (by simp) _ hr).hasDerivWithinAt) (hφ r hr) hmaps hr heq
  refine contDiffOn_infty.2 fun k => ?_
  induction k with
  | zero => simpa using hφ
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
    refine ⟨fun r hr => (hd r hr).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun r hr => (hd r hr).derivWithin (hs r hr)
    exact (hh.derivWithin hs (by exact_mod_cast le_top)).div
      ((hg.derivWithin hu (by exact_mod_cast le_top)).comp ih hmaps) hg0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : ℝ → TangentBundle J M} {s u : Set ℝ} {φ : ℝ → ℝ} {t : ℝ}

/-- A curve read in the chart at one of its points has there the velocity of the curve as its
derivative. -/
theorem hasDerivWithinAt_extChartAt
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun r => (F r).proj) s t) :
    HasDerivWithinAt (fun r => extChartAt J (F t).proj (F r).proj)
      (show E from curveVelocity F s t) s t := by
  have h := hF.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, mfld_simps] at h
  exact HasFDerivWithinAt.hasDerivWithinAt h

/-- Near a point where its velocity does not vanish, a curve has a coordinate with non-zero
derivative. -/
theorem exists_coordinate [IsManifold J ∞ M]
    (hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun r => (G r).proj) u t)
    (hu : UniqueDiffWithinAt ℝ u t) (h0 : (show E from curveVelocity G u t) ≠ 0) :
    ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ (G t).proj ∈ U ∧ ContMDiffOn J 𝓘(ℝ, ℝ) ∞ f U ∧
      derivWithin (fun r => f (G r).proj) u t ≠ 0 := by
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) h0
  refine ⟨(chartAt H (G t).proj).source, fun p => L (extChartAt J (G t).proj p),
    (chartAt H _).open_source, mem_chart_source H _,
    L.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := J)), ?_⟩
  have h := L.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_extChartAt hG)
  exact ((h.derivWithin hu).trans hL).trans_ne one_ne_zero

/-- A continuous change of parameter between curves is smooth if the velocity of the second one
does not vanish. -/
theorem contDiffOn_of_proj_eq [IsManifold J ∞ M] (hs : UniqueDiffOn ℝ s) (hu : UniqueDiffOn ℝ u)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun r => (F r).proj) s)
    (hG : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun r => (G r).proj) u)
    (h0 : ∀ r ∈ u, (show E from curveVelocity G u r) ≠ 0) (hφ : ContinuousOn φ s)
    (hmaps : MapsTo φ s u) (heq : ∀ r ∈ s, (G (φ r)).proj = (F r).proj) :
    ContDiffOn ℝ ∞ φ s := by
  intro t ht
  have hφt := hmaps ht
  obtain ⟨U, f, hU, htU, hf, hd⟩ :=
    exists_coordinate ((hG _ hφt).mdifferentiableWithinAt (by simp)) (hu _ hφt) (h0 _ hφt)
  set g : ℝ → ℝ := fun r => f (G r).proj with hgdef
  obtain ⟨V₁, hV₁, hV₁U⟩ := continuousOn_iff'.1 hG.continuousOn U hU
  have hsub : ∀ r ∈ u ∩ V₁, (G r).proj ∈ U := fun r hr => (hV₁U.superset ⟨hr.2, hr.1⟩).1
  have htV₁ : φ t ∈ u ∩ V₁ := ⟨hφt, (hV₁U.subset ⟨htU, hφt⟩).1⟩
  have hg : ContDiffOn ℝ ∞ g (u ∩ V₁) :=
    (hf.comp (hG.mono inter_subset_left) hsub).contDiffOn
  have hu₁ : UniqueDiffOn ℝ (u ∩ V₁) := hu.inter hV₁
  obtain ⟨V₂, hV₂, hV₂U⟩ := continuousOn_iff'.1 (hg.continuousOn_derivWithin hu₁ (by simp))
    {0}ᶜ isOpen_compl_singleton
  have htV₂ : φ t ∈ V₂ := by
    have h1 : φ t ∈ derivWithin g (u ∩ V₁) ⁻¹' {0}ᶜ ∩ (u ∩ V₁) := by
      refine ⟨?_, htV₁⟩
      show derivWithin g (u ∩ V₁) (φ t) ≠ 0
      rw [derivWithin_inter (hV₁.mem_nhds htV₁.2)]
      exact hd
    rw [hV₂U] at h1
    exact h1.1
  obtain ⟨W, hW, hWV⟩ := continuousOn_iff'.1 hφ (V₁ ∩ V₂) (hV₁.inter hV₂)
  have htW : t ∈ W := by
    have h1 : t ∈ φ ⁻¹' (V₁ ∩ V₂) ∩ s := ⟨⟨htV₁.2, htV₂⟩, ht⟩
    rw [hWV] at h1
    exact h1.1
  have hmem : ∀ r ∈ s ∩ W, φ r ∈ u ∩ V₁ ∩ V₂ := fun r hr => by
    have := (hWV.superset ⟨hr.2, hr.1⟩).1
    exact ⟨⟨hmaps hr.1, this.1⟩, this.2⟩
  have key : ContDiffOn ℝ ∞ φ (s ∩ W) := by
    refine contDiffOn_of_comp_eq (hs.inter hW) (hu₁.inter hV₂) (hg.mono inter_subset_left)
      (h := fun r => f (F r).proj) ?_ (fun r hr => ?_) (hφ.mono inter_subset_left) hmem
      fun r hr => congrArg f (heq r hr.1)
    · refine (hf.comp (hF.mono inter_subset_left) fun r hr => ?_).contDiffOn
      show (F r).proj ∈ U
      rw [← heq r hr.1]
      exact hsub _ (hmem r hr).1
    · rw [derivWithin_inter (hV₂.mem_nhds (hmem r hr).2)]
      exact (hV₂U.superset ⟨(hmem r hr).2, (hmem r hr).1⟩).1
  exact (key t ⟨ht, htW⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s (hW.mem_nhds htW))

/-- A differentiable change of parameter multiplies the velocity by its derivative. -/
theorem curveVelocity_eq_smul (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s)
    (hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun r => (G r).proj) u (φ t))
    (hφ : DifferentiableWithinAt ℝ φ s t) (hmaps : MapsTo φ s u)
    (heq : ∀ r ∈ s, (G (φ r)).proj = (F r).proj) :
    @Eq E (curveVelocity F s t) (derivWithin φ s t • (show E from curveVelocity G u (φ t))) := by
  have hφ' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s t
      (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin φ s t)) :=
    hφ.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := (hG.hasMFDerivWithinAt.comp t hφ' hmaps).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun r hr => (heq r hr).symm) (heq t ht).symm
  unfold curveVelocity
  refine (congrArg (fun L : ℝ →L[ℝ] E => L 1)
    (h2.mfderivWithin hs.uniqueMDiffWithinAt)).trans ?_
  refine (congrArg (mfderivWithin 𝓘(ℝ, ℝ) J (fun r => (G r).proj) u (φ t))
    (show ((1 : ℝ) • derivWithin φ s t : ℝ) = derivWithin φ s t • (1 : ℝ) by simp)).trans ?_
  exact map_smul _ _ _

variable (F G s φ) in
/-- The framed curve `G`, run through at the times `φ`, is the framed curve `F`, both on the times
`s`: `φ` maps `s` onto `s`, the points agree, the velocity of `F` is the positive derivative of `φ`
times that of `G`, and the framing of `G` is a positive continuous multiple of that of `F` plus a
continuous multiple of the velocity. -/
def IsReparametrisation : Prop :=
  ContDiffOn ℝ ∞ φ s ∧ (MapsTo φ s s ∧ SurjOn φ s s) ∧ (∀ t ∈ s, 0 < derivWithin φ s t) ∧
    (∀ t ∈ s, (G (φ t)).proj = (F t).proj ∧
      @Eq E (curveVelocity F s t) (derivWithin φ s t • (show E from curveVelocity G s (φ t)))) ∧
    ∃ b c : ℝ → ℝ, ContinuousOn b s ∧ ContinuousOn c s ∧ ∀ t ∈ s, 0 < b t ∧
      @Eq E (G (φ t)).2 (b t • (show E from (F t).2) + c t • (show E from curveVelocity F s t))

/-- A change of parameter is increasing on an interval. -/
theorem IsReparametrisation.strictMonoOn (h : IsReparametrisation F G s φ) (hs : Convex ℝ s) :
    StrictMonoOn φ s := by
  refine strictMonoOn_of_deriv_pos hs h.1.continuousOn fun t ht => ?_
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
  exact h.2.2.1 t (interior_subset ht)

/-- The velocities of a smooth curve form a continuous path of tangent vectors. -/
theorem continuousOn_velocityPath [IsManifold J ∞ M] (hs : UniqueDiffOn ℝ s)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun r => (F r).proj) s) :
    ContinuousOn (fun r => (⟨(F r).proj, curveVelocity F s r⟩ : TangentBundle J M)) s := by
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h := hF.continuousOn_tangentMapWithin (by simp) hs.uniqueMDiffOn
  have h1 : Continuous fun r : ℝ => (⟨r, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact h.comp h1.continuousOn fun r hr => hr

/-- Coefficients that express one continuous path of tangent vectors through two others that are
linearly independent are continuous. -/
theorem continuousWithinAt_coefficients [IsManifold J ∞ M] {W W' V : ℝ → TangentBundle J M}
    {b c : ℝ → ℝ} (hW : ContinuousOn W s) (hW' : ContinuousOn W' s) (hV : ContinuousOn V s)
    (hpW : ∀ r ∈ s, (W r).proj = (V r).proj) (hpW' : ∀ r ∈ s, (W' r).proj = (V r).proj)
    (heq : ∀ r ∈ s, @Eq E (W' r).2 (b r • (show E from (W r).2) + c r • (show E from (V r).2)))
    (ht : t ∈ s) (hli : LinearIndependent ℝ ![(show E from (V t).2), (show E from (W t).2)]) :
    ContinuousWithinAt b s t ∧ ContinuousWithinAt c s t := by
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by simp)
  set e := trivializationAt E (TangentSpace J) (V t).proj with he
  have hbase : (V t).proj ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace J) _
  have hproj : ContinuousOn (fun r => (V r).proj) s :=
    (FiberBundle.continuous_proj E (TangentSpace J)).comp_continuousOn hV
  have hev : ∀ᶠ r in 𝓝[s] t, (V r).proj ∈ e.baseSet :=
    (hproj t ht).preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)
  have hread : ∀ P : ℝ → TangentBundle J M, ContinuousOn P s → (P t).proj = (V t).proj →
      ContinuousWithinAt (fun r => (e (P r)).2) s t := fun P hP hp =>
    (continuous_snd.continuousAt.comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds
        (e.mem_source.2 (hp.symm ▸ hbase))))).comp_continuousWithinAt (hP t ht)
  have hlin : ∀ r ∈ s, (V r).proj ∈ e.baseSet →
      (e (W' r)).2 = b r • (e (W r)).2 + c r • (e (V r)).2 := by
    intro r hr hb
    have := heq r hr
    have h1 := hpW r hr
    have h2 := hpW' r hr
    generalize hW0 : W r = w at *
    generalize hW0' : W' r = w' at *
    generalize hV0 : V r = v at *
    obtain ⟨p, x⟩ := w
    obtain ⟨p', x'⟩ := w'
    obtain ⟨q, y⟩ := v
    obtain rfl : p = q := h1
    obtain rfl : p' = p := h2
    set L := e.continuousLinearEquivAt ℝ p' hb with hL
    have hx : x' = b r • x + c r • y := this
    show L x' = b r • L x + c r • L y
    rw [hx, map_add, map_smul, map_smul]
  obtain ⟨hw0, hv0⟩ : (e (W t)).2 = (show E from (W t).2) ∧
      (e (V t)).2 = (show E from (V t).2) := by
    have hself : ∀ P : TangentBundle J M, P.proj = (V t).proj → (e P).2 = (show E from P.2) := by
      rintro ⟨p, x⟩ rfl
      exact (tangentBundleCore J M).coordChange_self _ _ (mem_chart_source H _) _
    exact ⟨hself _ (hpW t ht), hself _ rfl⟩
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ)
    (show (show E from (V t).2) ≠ 0 from hli.ne_zero 0)
  set w₁ : E := (show E from (W t).2) - f (W t).2 • (show E from (V t).2) with hw₁
  have hw₁0 : w₁ ≠ 0 := by
    intro h
    have := (LinearIndependent.pair_iff.1 hli (-(f (W t).2)) 1 (by
      rw [one_smul, neg_smul, neg_add_eq_sub]; exact h)).2
    exact one_ne_zero this
  obtain ⟨g₀, hg₀⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw₁0
  set g : E →L[ℝ] ℝ := g₀ - g₀ (V t).2 • f with hg
  have hgv : g (V t).2 = 0 := by
    show g₀ (V t).2 - g₀ (V t).2 * f (V t).2 = 0
    rw [hf, mul_one, sub_self]
  have hgw : g (W t).2 = 1 := by
    rw [← hg₀, hw₁, map_sub, map_smul]
    show g₀ (W t).2 - g₀ (V t).2 * f (W t).2 = g₀ (W t).2 - f (W t).2 * g₀ (V t).2
    ring
  have cW := hread W hW (hpW t ht)
  have cW' := hread W' hW' (hpW' t ht)
  have cV := hread V hV rfl
  set det : ℝ → ℝ := fun r => g (e (W r)).2 * f (e (V r)).2 - g (e (V r)).2 * f (e (W r)).2
    with hdet
  have hcd : ContinuousWithinAt det s t :=
    ((g.continuous.continuousAt.comp_continuousWithinAt cW).mul
      (f.continuous.continuousAt.comp_continuousWithinAt cV)).sub
    ((g.continuous.continuousAt.comp_continuousWithinAt cV).mul
      (f.continuous.continuousAt.comp_continuousWithinAt cW))
  have hd0 : det t = 1 := by simp [hdet, hw0, hv0, hgw, hgv, hf]
  have hne : ∀ᶠ r in 𝓝[s] t, det r ≠ 0 :=
    hcd.eventually_ne (by rw [hd0]; exact one_ne_zero)
  have hev' : ∀ᶠ r in 𝓝[s] t,
      b r = (g (e (W' r)).2 * f (e (V r)).2 - g (e (V r)).2 * f (e (W' r)).2) / det r ∧
      c r = (g (e (W r)).2 * f (e (W' r)).2 - g (e (W' r)).2 * f (e (W r)).2) / det r := by
    filter_upwards [hev, hne, self_mem_nhdsWithin] with r hr hr0 hrs
    simp only [hdet] at hr0
    rw [hlin r hrs hr]
    simp only [map_add, map_smul, smul_eq_mul, hdet]
    constructor <;> (rw [eq_div_iff hr0]; ring)
  have hd1 : det t ≠ 0 := by rw [hd0]; exact one_ne_zero
  refine ⟨ContinuousWithinAt.congr_of_eventuallyEq ?_ (hev'.mono fun r h => h.1)
    (hev'.self_of_nhdsWithin ht).1, ContinuousWithinAt.congr_of_eventuallyEq ?_
    (hev'.mono fun r h => h.2) (hev'.self_of_nhdsWithin ht).2⟩
  · exact (((g.continuous.continuousAt.comp_continuousWithinAt cW').mul
      (f.continuous.continuousAt.comp_continuousWithinAt cV)).sub
      ((g.continuous.continuousAt.comp_continuousWithinAt cV).mul
        (f.continuous.continuousAt.comp_continuousWithinAt cW'))).div hcd hd1
  · exact (((g.continuous.continuousAt.comp_continuousWithinAt cW).mul
      (f.continuous.continuousAt.comp_continuousWithinAt cW')).sub
      ((g.continuous.continuousAt.comp_continuousWithinAt cW').mul
        (f.continuous.continuousAt.comp_continuousWithinAt cW))).div hcd hd1

/-- A change of parameter of `s` onto itself with positive derivative under which at every time the
framing differs by a positive factor and a multiple of the velocity is a reparametrisation. -/
theorem isReparametrisation_of_exists [IsManifold J ∞ M] (hs : UniqueDiffOn ℝ s)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun r => (F r).proj) s) (hFc : ContinuousOn F s)
    (hli : ∀ r ∈ s, LinearIndependent ℝ
      ![(show E from curveVelocity F s r), (show E from (F r).2)])
    (hG : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun r => (G r).proj) s) (hGc : ContinuousOn G s)
    (hφ : ContDiffOn ℝ ∞ φ s) (hmaps : MapsTo φ s s) (hsurj : SurjOn φ s s)
    (hpos : ∀ r ∈ s, 0 < derivWithin φ s r) (hp : ∀ r ∈ s, (G (φ r)).proj = (F r).proj)
    (h : ∀ r ∈ s, ∃ b c : ℝ, 0 < b ∧
      @Eq E (G (φ r)).2 (b • (show E from (F r).2) + c • (show E from curveVelocity F s r))) :
    IsReparametrisation F G s φ := by
  choose! b c hb hbc using h
  have hcont : ∀ r ∈ s, ContinuousWithinAt b s r ∧ ContinuousWithinAt c s r := fun r hr =>
    continuousWithinAt_coefficients (W := F) (W' := fun r => G (φ r)) hFc
      (hGc.comp hφ.continuousOn hmaps) (continuousOn_velocityPath hs hF) (fun _ _ => rfl) hp hbc hr
      (hli r hr)
  exact ⟨hφ, ⟨hmaps, hsurj⟩, hpos, fun r hr => ⟨hp r hr, curveVelocity_eq_smul (hs r hr) hr
      ((hG _ (hmaps hr)).mdifferentiableWithinAt (by simp))
      (hφ.differentiableOn (by simp) r hr) hmaps hp⟩,
    b, c, fun r hr => (hcont r hr).1, fun r hr => (hcont r hr).2,
    fun r hr => ⟨hb r hr, hbc r hr⟩⟩

end Skein
