/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Skein.StatedInsertion

/-!
# A chart of a surface at a transverse crossing of two curves

At a transverse crossing of two smooth curves in the interior of a surface there is a chart of
the surface in which the two curves are the coordinate axes: an injective immersion of the whole
plane which on a closed square about the origin restricts to the two curves on the axes.

The chart is first built near the origin, by the inverse function theorem for the map
`(x, y) ↦ γ (t₀ + x) + c (t₁ + y) - q` read in a chart of the surface at the crossing point `q`;
then the plane is compressed into a small open square, coordinate by coordinate.

## Main results

* `Skein.KCF.exists_injective_isLocalDiffeomorphAt`: a local diffeomorphism at the origin of the
  plane agrees on a small closed square with an injective local diffeomorphism of the plane.
* `Skein.KCF.exists_chart_of_isTransverseAt`: the chart at a transverse crossing.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The coordinatewise compression of the plane into an open square is a local diffeomorphism
at every point. -/
theorem isLocalDiffeomorphAt_scaledCompress_prod {w : ℝ} (hw : 0 < w) (p : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (scaledCompress 0 w 1 p.1, scaledCompress 0 w 1 p.2)) p := by
  have hκ : ContDiff ℝ ∞ (scaledCompress 0 w 1) := contDiff_scaledCompress 0 w 1
  have hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => (scaledCompress 0 w 1 p.1, scaledCompress 0 w 1 p.2) :=
    (hκ.comp contDiff_fst).prodMk (hκ.comp contDiff_snd)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hK.contMDiff.contMDiffAt) ?_
  have h1 : HasDerivAt (scaledCompress 0 w 1) (deriv (scaledCompress 0 w 1) p.1) p.1 :=
    (hκ.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (scaledCompress 0 w 1) (deriv (scaledCompress 0 w 1) p.2) p.2 :=
    (hκ.differentiable (by simp) _).hasDerivAt
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (scaledCompress 0 w 1 p.1, scaledCompress 0 w 1 p.2))
      ((deriv (scaledCompress 0 w 1) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (scaledCompress 0 w 1) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (h1.comp_hasFDerivAt p hasFDerivAt_fst).prodMk (h2.comp_hasFDerivAt p hasFDerivAt_snd)
  have hp1 := deriv_scaledCompress_pos (m := 0) hw one_pos p.1
  have hp2 := deriv_scaledCompress_pos (m := 0) hw one_pos p.2
  rw [mfderiv_eq_fderiv, hd.fderiv]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e1 : deriv (scaledCompress 0 w 1) p.1 * v.1 = 0 := congrArg Prod.fst hv
    have e2 : deriv (scaledCompress 0 w 1) p.2 * v.2 = 0 := congrArg Prod.snd hv
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hp1.ne')
      ((mul_eq_zero.1 e2).resolve_left hp2.ne')
  · intro v
    refine ⟨(v.1 / deriv (scaledCompress 0 w 1) p.1, v.2 / deriv (scaledCompress 0 w 1) p.2), ?_⟩
    refine Prod.ext ?_ ?_
    · show deriv (scaledCompress 0 w 1) p.1 * (v.1 / deriv (scaledCompress 0 w 1) p.1) = v.1
      field_simp
    · show deriv (scaledCompress 0 w 1) p.2 * (v.2 / deriv (scaledCompress 0 w 1) p.2) = v.2
      field_simp

/-- **A local diffeomorphism at the origin of the plane is an injective local diffeomorphism of
the plane on a small square.**  If `f` is a local diffeomorphism at the origin of the plane and
`N` a neighbourhood of the origin, there is an injective map of the whole plane, a local
diffeomorphism at every point, which agrees with `f` on a closed square about the origin
contained in `N`. -/
theorem exists_injective_isLocalDiffeomorphAt {f : ℝ × ℝ → S}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ f 0) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 0) :
    ∃ (ψ : ℝ × ℝ → S) (a : ℝ), 0 < a ∧ Icc (-a) a ×ˢ Icc (-a) a ⊆ N ∧ Injective ψ ∧
      (∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ ψ p) ∧
      ∀ p ∈ Icc (-a) a ×ˢ Icc (-a) a, ψ p = f p := by
  obtain ⟨Φ, h0, hΦ⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds h0) hN)
  have hw : 0 < ε / 4 := by positivity
  have hlt : ∀ t, |scaledCompress 0 (ε / 4) 1 t| < ε := fun t => by
    have h1 := abs_scaledCompress_sub_lt (m := 0) hw one_pos t
    rw [sub_zero] at h1
    linarith
  have hid : ∀ t ∈ Icc (-(3 * (ε / 4))) (3 * (ε / 4)), scaledCompress 0 (ε / 4) 1 t = t :=
    fun t ht => scaledCompress_of_abs_le hw one_pos (by rw [sub_zero]; exact abs_le.2 ht)
  have hinj : Injective (scaledCompress 0 (ε / 4) 1) :=
    (strictMono_scaledCompress hw one_pos).injective
  have hmem : ∀ p : ℝ × ℝ, (scaledCompress 0 (ε / 4) 1 p.1, scaledCompress 0 (ε / 4) 1 p.2) ∈
      Metric.ball (0 : ℝ × ℝ) ε := fun p => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (hlt _) (hlt _)
  have hsq : ∀ p ∈ Icc (-(3 * (ε / 4))) (3 * (ε / 4)) ×ˢ Icc (-(3 * (ε / 4))) (3 * (ε / 4)),
      (scaledCompress 0 (ε / 4) 1 p.1, scaledCompress 0 (ε / 4) 1 p.2) = p := fun p hp =>
    Prod.ext (hid _ hp.1) (hid _ hp.2)
  refine ⟨fun p => f (scaledCompress 0 (ε / 4) 1 p.1, scaledCompress 0 (ε / 4) 1 p.2),
    3 * (ε / 4), by positivity, fun p hp => ?_, fun p p' hpp' => ?_, fun p => ?_,
    fun p hp => ?_⟩
  · rw [← hsq p hp]
    exact (hball (hmem p)).2
  · have h1 := (hball (hmem p)).1
    have h2 := (hball (hmem p')).1
    have h3 : Φ (scaledCompress 0 (ε / 4) 1 p.1, scaledCompress 0 (ε / 4) 1 p.2) =
        Φ (scaledCompress 0 (ε / 4) 1 p'.1, scaledCompress 0 (ε / 4) 1 p'.2) := by
      rw [← hΦ h1, ← hΦ h2]
      exact hpp'
    have h4 := Φ.injOn h1 h2 h3
    exact Prod.ext (hinj (congrArg Prod.fst h4)) (hinj (congrArg Prod.snd h4))
  · have hfp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ f
        (scaledCompress 0 (ε / 4) 1 p.1, scaledCompress 0 (ε / 4) 1 p.2) :=
      ⟨Φ, (hball (hmem p)).1, hΦ⟩
    exact IsLocalDiffeomorphAt.comp I S (isLocalDiffeomorphAt_scaledCompress_prod hw p) hfp
  · show f (scaledCompress 0 (ε / 4) 1 p.1, scaledCompress 0 (ε / 4) 1 p.2) = f p
    rw [hsq p hp]

/-- The velocity of a differentiable curve is the derivative of the curve read in the chart at
its point. -/
theorem hasDerivAt_extChartAt_comp {γ : ℝ → S} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) :
    HasDerivAt (fun s => extChartAt I (γ t) (γ s)) (velocity I γ t) t := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ.mdifferentiableAt (by simp)
  have h1 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) I t γ)
      (mfderiv 𝓘(ℝ, ℝ) I γ t) (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) t t) :=
    hd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, id, Function.comp_id] at h1
  have h2 : HasFDerivAt (fun s => extChartAt I (γ t) (γ s))
      (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I γ t) t := hasFDerivWithinAt_univ.1 h1
  exact h2.hasDerivAt

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **The local model of a transverse crossing.**  At a transverse crossing of two smooth curves
in the interior of a surface there is a local diffeomorphism of the plane at the origin into the
surface which near the origin restricts to the two curves on the coordinate axes. -/
theorem exists_isLocalDiffeomorphAt_of_isTransverseAt (hE : Module.finrank ℝ E = 2)
    {γ c : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {t₀ t₁ : ℝ}
    (h : γ t₀ = c t₁) (hint : I.IsInteriorPoint (γ t₀)) (htr : IsTransverseAt I γ c t₀ t₁) :
    ∃ f : ℝ × ℝ → S, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ f 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (p.1, 0) = γ (t₀ + p.1) ∧ f (0, p.2) = c (t₁ + p.2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set φ := extChartAt I (γ t₀) with hφ
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source (γ t₀)
  have hγc : Continuous fun p : ℝ × ℝ => γ (t₀ + p.1) :=
    hγ.continuous.comp (continuous_const.add continuous_fst)
  have hcc : Continuous fun p : ℝ × ℝ => c (t₁ + p.2) :=
    hc.continuous.comp (continuous_const.add continuous_snd)
  -- the parameters of the points of the two curves which lie in the chart
  set U : Set (ℝ × ℝ) := {p | γ (t₀ + p.1) ∈ φ.source ∧ c (t₁ + p.2) ∈ φ.source} with hU
  have hUo : IsOpen U := (hsrc.preimage hγc).inter (hsrc.preimage hcc)
  have hc0 : c (t₁ + 0) = γ t₀ := by rw [add_zero, h]
  have h0U : (0 : ℝ × ℝ) ∈ U := by
    refine ⟨?_, ?_⟩
    · show γ (t₀ + 0) ∈ φ.source
      rw [add_zero]
      exact mem_extChartAt_source _
    · show c (t₁ + 0) ∈ φ.source
      rw [hc0]
      exact mem_extChartAt_source _
  -- the sum of the two curves in the chart
  set G : ℝ × ℝ → E := fun p => φ (γ (t₀ + p.1)) + φ (c (t₁ + p.2)) - φ (γ t₀) with hG
  have hG0 : G 0 = φ (γ t₀) := by
    show φ (γ (t₀ + 0)) + φ (c (t₁ + 0)) - φ (γ t₀) = φ (γ t₀)
    rw [hc0, add_zero, add_sub_cancel_right]
  have hGsm : ∀ p ∈ U, ContDiffAt ℝ ∞ G p := by
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p : ℝ × ℝ => φ (γ (t₀ + p.1))) p :=
      ContMDiffAt.comp p (contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hp.1))
        (hγ.contMDiffAt.comp p (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p : ℝ × ℝ => φ (c (t₁ + p.2))) p :=
      ContMDiffAt.comp p (contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hp.2))
        (hc.contMDiffAt.comp p (contDiff_const.add contDiff_snd).contMDiff.contMDiffAt)
    exact ((contMDiffAt_iff_contDiffAt.1 h1).add (contMDiffAt_iff_contDiffAt.1 h2)).sub
      contDiffAt_const
  -- its differential at the origin
  have hv₁ : HasDerivAt (fun x : ℝ => φ (γ (t₀ + x))) (velocity I γ t₀) 0 := by
    refine HasDerivAt.comp_const_add (f := fun s => φ (γ s)) t₀ 0 ?_
    rw [add_zero]
    exact hasDerivAt_extChartAt_comp hγ.contMDiffAt
  have hv₂ : HasDerivAt (fun y : ℝ => φ (c (t₁ + y))) (velocity I c t₁) 0 := by
    refine HasDerivAt.comp_const_add (f := fun s => φ (c s)) t₁ 0 ?_
    rw [add_zero, hφ, h]
    exact hasDerivAt_extChartAt_comp hc.contMDiffAt
  set L : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (velocity I γ t₀) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (velocity I c t₁) with hL
  have hGd : HasFDerivAt G L 0 := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => φ (γ (t₀ + p.1)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (velocity I γ t₀)) 0 := by
      have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
        hasFDerivAt_fst
      have hg : HasFDerivAt (fun x : ℝ => φ (γ (t₀ + x)))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (velocity I γ t₀))
          (0 : ℝ × ℝ).1 := hv₁.hasFDerivAt
      refine (hg.comp (0 : ℝ × ℝ) hfst).congr_fderiv ?_
      ext <;> simp
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => φ (c (t₁ + p.2)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (velocity I c t₁)) 0 := by
      have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
        hasFDerivAt_snd
      have hg : HasFDerivAt (fun y : ℝ => φ (c (t₁ + y)))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (velocity I c t₁))
          (0 : ℝ × ℝ).2 := hv₂.hasFDerivAt
      refine (hg.comp (0 : ℝ × ℝ) hsnd).congr_fderiv ?_
      ext <;> simp
    exact (h1.add h2).sub_const _
  have hLbij : Bijective L := by
    have hinj : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      have hv' : v.1 • velocity I γ t₀ + v.2 • velocity I c t₁ = 0 := by simpa [hL] using hv
      obtain ⟨h1, h2⟩ := htr v.1 v.2 hv'
      exact Prod.ext h1 h2
    have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
      rw [hE, Module.finrank_prod, Module.finrank_self]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (L : ℝ × ℝ →ₗ[ℝ] E))).1 hinj⟩
  -- the local model
  have htgt : interior φ.target ∈ 𝓝 (G 0) := by
    rw [hG0]
    exact isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hint)
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ U ∧ G p ∈ interior φ.target :=
    (hUo.eventually_mem h0U).and ((hGsm 0 h0U).continuousAt htgt)
  have hfsm : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p => φ.symm (G p)) p := by
    filter_upwards [hev] with p hp
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (G p) :=
      (contMDiffOn_extChartAt_symm (γ t₀)).contMDiffAt (mem_interior_iff_mem_nhds.1 hp.2)
    exact h1.comp p (contMDiffAt_iff_contDiffAt.2 (hGsm p hp.1))
  have hf0 : φ.symm (G 0) = γ t₀ := by
    rw [hG0]
    exact extChartAt_to_inv (γ t₀)
  have hfd : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => φ.symm (G p)) 0 v = L v := by
    intro v
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p => φ.symm (G p)) 0 :=
      hfsm.self_of_nhds.mdifferentiableAt (by simp)
    have h1 : HasFDerivWithinAt
        (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) I (0 : ℝ × ℝ) (fun p => φ.symm (G p)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => φ.symm (G p)) 0) (range 𝓘(ℝ, ℝ × ℝ))
        (extChartAt 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ) 0) := hmd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, id, Function.comp_id,
      hf0] at h1
    have h2 : HasFDerivAt (fun p => φ (φ.symm (G p)))
        (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => φ.symm (G p)) 0) 0 :=
      hasFDerivWithinAt_univ.1 h1
    have h3 : (fun p => φ (φ.symm (G p))) =ᶠ[𝓝 0] G := by
      filter_upwards [hev] with p hp
      exact φ.right_inv (interior_subset hp.2)
    exact DFunLike.congr_fun ((h2.congr_of_eventuallyEq h3.symm).unique hGd) v
  refine ⟨fun p => φ.symm (G p), Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hfsm ?_, ?_⟩
  · have : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => φ.symm (G p)) 0) = ⇑L := funext hfd
    rw [this]
    exact hLbij
  · filter_upwards [hUo.eventually_mem h0U] with p hp
    constructor
    · show φ.symm (φ (γ (t₀ + p.1)) + φ (c (t₁ + 0)) - φ (γ t₀)) = γ (t₀ + p.1)
      rw [hc0, add_sub_cancel_right]
      exact φ.left_inv hp.1
    · show φ.symm (φ (γ (t₀ + 0)) + φ (c (t₁ + p.2)) - φ (γ t₀)) = c (t₁ + p.2)
      rw [add_zero, add_sub_cancel_left]
      exact φ.left_inv hp.2

/-- **A chart at a transverse crossing.**  At a transverse crossing of two smooth curves in the
interior of a surface there is a chart in which they are the coordinate axes: a smooth injective
immersion `ψ` of the whole plane into the interior of the surface with `ψ (x, 0) = γ (t₀ + x)`
and `ψ (0, y) = c (t₁ + y)` for `|x|, |y| ≤ a`. -/
theorem exists_chart_of_isTransverseAt (hE : Module.finrank ℝ E = 2) {γ c : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {t₀ t₁ : ℝ}
    (h : γ t₀ = c t₁) (hint : I.IsInteriorPoint (γ t₀)) (htr : IsTransverseAt I γ c t₀ t₁) :
    ∃ (ψ : ℝ × ℝ → S) (a : ℝ), 0 < a ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p)) ∧
      Function.Injective ψ ∧
      (∀ p, I.IsInteriorPoint (ψ p)) ∧
      (∀ x, |x| ≤ a → ψ (x, 0) = γ (t₀ + x)) ∧ ∀ y, |y| ≤ a → ψ (0, y) = c (t₁ + y) := by
  obtain ⟨f, hf, hax⟩ := exists_isLocalDiffeomorphAt_of_isTransverseAt hE hγ hc h hint htr
  obtain ⟨ψ, a, ha, hsub, hinj, hloc, heq⟩ := exists_injective_isLocalDiffeomorphAt hf hax
  have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha.le⟩
  refine ⟨ψ, a, ha, fun p => (hloc p).contMDiffAt,
    fun p => ((hloc p).mfderivToContinuousLinearEquiv (by simp)).injective, hinj,
    fun p => ((hloc p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint,
    fun x hx => ?_, fun y hy => ?_⟩
  · have hm : ((x, 0) : ℝ × ℝ) ∈ Icc (-a) a ×ˢ Icc (-a) a := ⟨abs_le.1 hx, h0⟩
    rw [heq _ hm]
    exact (hsub hm).1
  · have hm : ((0, y) : ℝ × ℝ) ∈ Icc (-a) a ×ˢ Icc (-a) a := ⟨h0, abs_le.1 hy⟩
    rw [heq _ hm]
    exact (hsub hm).2

end Skein.KCF
