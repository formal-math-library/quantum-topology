/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Canon.Lemmas.Skein.Wall.StripSlice
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The side of a framing along a core

Two bands with the same core and the same tangent planes along it differ, to first order, by
the side of the core to which their transversals point: the transversal derivative of the second
is `α • (velocity of the core) + β • (transversal derivative of the first)` with `β ≠ 0`.  The
coefficient `β` is continuous along the core, so its sign is constant on a connected set of
parameters.

## Main results

* `Skein.KRel.continuousOn_coeff_of_mfderivWithin`: the coefficient `β` is continuous.
* `Skein.KRel.forall_pos_or_forall_neg_of_range_eq`: along a closed core the second band lies on
  one side of the first.
* `Skein.KRel.pos_of_range_eq_of_isTangleGerm`: along the arcs of two germs of tangles the
  second band lies on the same side as the first, because both ends are run through upwards.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

section Coefficient

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An injective continuous linear map of the plane into a normed space has a continuous left
inverse. -/
theorem exists_comp_eq_id_of_injective (P : ℝ × ℝ →L[ℝ] F) (hP : Injective P) :
    ∃ L : F →L[ℝ] ℝ × ℝ, ∀ x, L (P x) = x := by
  have hPl : Injective P.toLinearMap := hP
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.range P.toLinearMap)
  set e := LinearEquiv.ofInjective P.toLinearMap hPl with he
  refine ⟨(LinearMap.toContinuousLinearMap e.symm.toLinearMap).comp π, fun x => ?_⟩
  have h1 : π (P x) = e x := by
    have := hπ (e x)
    rwa [he, LinearEquiv.ofInjective_apply] at this
  simp [h1]

end Coefficient

section Continuity

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M]

/-- The derivative within a set of a map of the plane into a manifold, read in a chart of the
target: it is the differential within the set followed by the differential of the chart. -/
theorem fderivWithin_extChartAt_comp_apply {f : ℝ × ℝ → M} {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f D) (y : M) {p : ℝ × ℝ}
    (hp : p ∈ D) (hy : f p ∈ (extChartAt J y).source) (v : ℝ × ℝ) :
    fderivWithin ℝ (extChartAt J y ∘ f) D p v =
      mfderiv J 𝓘(ℝ, E') (extChartAt J y) (f p) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f D p v) := by
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f D p :=
    (hf p hp).mdifferentiableWithinAt (by simp)
  have hcd : MDifferentiableAt J 𝓘(ℝ, E') (extChartAt J y) (f p) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy)
  have hcomp := mfderiv_comp_mfderivWithin p hcd hfd (hD p hp).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  rw [hcomp]
  rfl

/-- **The coefficient of a transversal is continuous along the core.**  Let `f` and `g` be maps
of the plane into a manifold, smooth on the strip over a set `K` of parameters, with the same
core over `K`, the differential of `f` being injective along the core.  If along the core the
transversal derivative of `g` is `α s • ∂₁ f + β s • ∂₂ f`, the coefficient `β` is continuous
on `K`. -/
theorem continuousOn_coeff_of_mfderivWithin {K : Set ℝ} (hK : UniqueDiffOn ℝ K)
    {f g : ℝ × ℝ → M} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f (K ×ˢ univ))
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ g (K ×ˢ univ)) (hcore : ∀ s ∈ K, g (s, 0) = f (s, 0))
    (hinj : ∀ s ∈ K, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0)))
    {α β : ℝ → ℝ}
    (h : ∀ s ∈ K, mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (K ×ˢ univ) (s, 0) (0, 1) =
      α s • mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) (1, 0) +
        β s • mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) (0, 1)) :
    ContinuousOn β K := by
  intro s₀ hs₀
  set D : Set (ℝ × ℝ) := K ×ˢ univ with hDdef
  have hDu : UniqueDiffOn ℝ D := hK.prod uniqueDiffOn_univ
  have hmem : ∀ s ∈ K, ((s, 0) : ℝ × ℝ) ∈ D := fun s hs => ⟨hs, mem_univ _⟩
  set y := f (s₀, 0) with hy
  set F : ℝ × ℝ → E' := extChartAt J y ∘ f with hF
  set G : ℝ × ℝ → E' := extChartAt J y ∘ g with hG
  have hγ : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  -- near `s₀` the core lies in the domain of the chart
  have hfsrc : ∀ᶠ s in 𝓝[K] s₀, f (s, 0) ∈ (extChartAt J y).source := by
    have hc : ContinuousWithinAt (fun s : ℝ => f (s, 0)) K s₀ :=
      ContinuousWithinAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (x := s₀)
        (hf _ (hmem s₀ hs₀)).continuousWithinAt hγ.continuousWithinAt hmem
    exact hc (extChartAt_source_mem_nhds y)
  -- the two maps read in the chart are smooth at `(s₀, 0)`
  have hFd : ContDiffWithinAt ℝ ∞ F D (s₀, 0) := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact (contMDiffAt_extChartAt (I := J) (x := y)).comp_contMDiffWithinAt_of_eq
      (hf _ (hmem s₀ hs₀)) rfl
  have hGd : ContDiffWithinAt ℝ ∞ G D (s₀, 0) := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact (contMDiffAt_extChartAt (I := J) (x := y)).comp_contMDiffWithinAt_of_eq
      (hg _ (hmem s₀ hs₀)) (hcore s₀ hs₀)
  have hF' : ContinuousWithinAt (fun s : ℝ => fderivWithin ℝ F D (s, 0)) K s₀ :=
    ContinuousWithinAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (x := s₀)
      (hFd.fderivWithin_right (m := 0) hDu (by norm_num) (hmem s₀ hs₀)).continuousWithinAt
      hγ.continuousWithinAt hmem
  have hG' : ContinuousWithinAt (fun s : ℝ => fderivWithin ℝ G D (s, 0)) K s₀ :=
    ContinuousWithinAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (x := s₀)
      (hGd.fderivWithin_right (m := 0) hDu (by norm_num) (hmem s₀ hs₀)).continuousWithinAt
      hγ.continuousWithinAt hmem
  -- a left inverse of the derivative of `F` at `(s₀, 0)`
  have hP : Injective (fderivWithin ℝ F D (s₀, 0)) :=
    (injective_mfderivWithin_iff_fderivWithin_extChartAt_comp hDu hf y (hmem s₀ hs₀)
      (mem_extChartAt_source y)).1 (hinj s₀ hs₀)
  obtain ⟨L, hL⟩ := exists_comp_eq_id_of_injective _ hP
  -- the determinants
  set u : ℝ → ℝ × ℝ := fun s => L (fderivWithin ℝ F D (s, 0) (1, 0)) with hu
  set v : ℝ → ℝ × ℝ := fun s => L (fderivWithin ℝ F D (s, 0) (0, 1)) with hv
  set w : ℝ → ℝ × ℝ := fun s => L (fderivWithin ℝ G D (s, 0) (0, 1)) with hw
  have huc : ContinuousWithinAt u K s₀ :=
    L.continuous.continuousAt.comp_continuousWithinAt (hF'.clm_apply continuousWithinAt_const)
  have hvc : ContinuousWithinAt v K s₀ :=
    L.continuous.continuousAt.comp_continuousWithinAt (hF'.clm_apply continuousWithinAt_const)
  have hwc : ContinuousWithinAt w K s₀ :=
    L.continuous.continuousAt.comp_continuousWithinAt (hG'.clm_apply continuousWithinAt_const)
  set μ : ℝ → ℝ := fun s => (u s).1 * (v s).2 - (u s).2 * (v s).1 with hμ
  set δ : ℝ → ℝ := fun s => (u s).1 * (w s).2 - (u s).2 * (w s).1 with hδ
  have hμc : ContinuousWithinAt μ K s₀ :=
    (huc.fst.mul hvc.snd).sub (huc.snd.mul hvc.fst)
  have hδc : ContinuousWithinAt δ K s₀ :=
    (huc.fst.mul hwc.snd).sub (huc.snd.mul hwc.fst)
  have hμ0 : μ s₀ = 1 := by
    simp only [hμ, hu, hv, hL]
    norm_num
  -- the relation between the determinants
  have hrel : ∀ s ∈ K, f (s, 0) ∈ (extChartAt J y).source → δ s = β s * μ s := by
    intro s hs hsrc
    have e1 := fderivWithin_extChartAt_comp_apply hDu hf y (hmem s hs) hsrc (1, 0)
    have e2 := fderivWithin_extChartAt_comp_apply hDu hf y (hmem s hs) hsrc (0, 1)
    have hsrc' : g (s, 0) ∈ (extChartAt J y).source := by rwa [hcore s hs]
    have e3 := fderivWithin_extChartAt_comp_apply hDu hg y (hmem s hs) hsrc' (0, 1)
    let B : M → E' →L[ℝ] E' := fun z => mfderiv J 𝓘(ℝ, E') (extChartAt J y) z
    set A : E' →L[ℝ] E' := B (f (s, 0)) with hA
    have hA' : B (g (s, 0)) = A := congrArg B (hcore s hs)
    set a : E' := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f D (s, 0) (1, 0) with ha
    set b : E' := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f D (s, 0) (0, 1) with hb
    set c : E' := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g D (s, 0) (0, 1) with hc
    have hcab : c = α s • a + β s • b := h s hs
    have e1' : fderivWithin ℝ F D (s, 0) (1, 0) = A a := e1
    have e2' : fderivWithin ℝ F D (s, 0) (0, 1) = A b := e2
    have e3' : fderivWithin ℝ G D (s, 0) (0, 1) = A c := by rw [← hA']; exact e3
    have hw' : w s = α s • u s + β s • v s := by
      simp only [hw, hu, hv, e1', e2', e3', hcab, map_add, map_smul]
    simp only [hδ, hμ, hw', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have hμne : ∀ᶠ s in 𝓝[K] s₀, μ s ≠ 0 :=
    Filter.Tendsto.eventually_ne hμc (by rw [hμ0]; exact one_ne_zero)
  have hev : β =ᶠ[𝓝[K] s₀] fun s => δ s / μ s := by
    filter_upwards [hfsrc, hμne, self_mem_nhdsWithin] with s hs1 hs2 hs3
    rw [hrel s hs3 hs1, mul_div_assoc, div_self hs2, mul_one]
  have h0 : β s₀ = δ s₀ / μ s₀ := by
    rw [hrel s₀ hs₀ (mem_extChartAt_source y), hμ0, mul_one, div_one]
  exact (hδc.div hμc (by rw [hμ0]; exact one_ne_zero)).congr_of_eventuallyEq hev h0

omit [IsManifold J ∞ M] in
/-- Two maps of the strip over a set `K` of parameters with the same core over `K` have the
same derivative along the core. -/
theorem mfderivWithin_apply_one_zero_eq_of_core {K : Set ℝ} (hK : UniqueDiffOn ℝ K)
    {f g : ℝ × ℝ → M} {s : ℝ} (hs : s ∈ K)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0))
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J g (K ×ˢ univ) (s, 0))
    (hcore : ∀ t ∈ K, g (t, 0) = f (t, 0)) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (K ×ˢ univ) (s, 0) : ℝ × ℝ →L[ℝ] E') (1, 0) =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) : ℝ × ℝ →L[ℝ] E') (1, 0) := by
  have hu1 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K s :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hK s hs)
  have hι1 : HasFDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)
  have hm1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) K s :=
    hι1.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hd1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) K s =
      ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hι1.hasFDerivWithinAt.fderivWithin (hK s hs)
  have hmaps1 : K ⊆ (fun t : ℝ => ((t, 0) : ℝ × ℝ)) ⁻¹' (K ×ˢ univ) :=
    fun t ht => ⟨ht, mem_univ _⟩
  have c1 := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) s (g := f)
    (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) hf hm1 hmaps1 hu1
  have c1' := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) s (g := g)
    (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) hg hm1 hmaps1 hu1
  have e1 : mfderivWithin 𝓘(ℝ, ℝ) J (g ∘ fun t : ℝ => ((t, 0) : ℝ × ℝ)) K s =
      mfderivWithin 𝓘(ℝ, ℝ) J (f ∘ fun t : ℝ => ((t, 0) : ℝ × ℝ)) K s :=
    mfderivWithin_congr (fun t ht => hcore t ht) (hcore s hs)
  rw [e1, c1, hd1] at c1'
  set Lf : ℝ × ℝ →L[ℝ] E' := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) with hLf
  set Lg : ℝ × ℝ →L[ℝ] E' := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (K ×ˢ univ) (s, 0) with hLg
  have k1 : Lf.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = Lg.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    c1'
  have k2 := congrArg (fun A : ℝ →L[ℝ] E' => A 1) k1
  have k3 : Lg (1, 0) = Lf (1, 0) := by simpa using k2.symm
  exact k3

/-- **The side of a transversal is constant over a connected set of parameters.**  Let `f` and
`g` be maps of the plane into a manifold, smooth on the strip over a connected set `K` of
parameters, with the same core and the same tangent planes along the core over `K`, the
differential of `f` being injective there.  Then the transversal derivative of `g` is, modulo
the velocity of the core, a positive multiple of that of `f` at all points of the core over `K`,
or a negative multiple at all these points. -/
theorem forall_pos_or_forall_neg_of_mfderivWithin {K : Set ℝ} (hK : UniqueDiffOn ℝ K)
    (hKc : IsPreconnected K) {f g : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f (K ×ˢ univ))
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ g (K ×ˢ univ)) (hcore : ∀ s ∈ K, g (s, 0) = f (s, 0))
    (hinj : ∀ s ∈ K, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0)))
    (hrange : ∀ s ∈ K,
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (K ×ˢ univ) (s, 0)).toLinearMap =
        LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0)).toLinearMap) :
    (∀ s ∈ K, ∀ α β : ℝ, mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (K ×ˢ univ) (s, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) (0, 1) → 0 < β) ∨
      ∀ s ∈ K, ∀ α β : ℝ, mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (K ×ˢ univ) (s, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (K ×ˢ univ) (s, 0) (0, 1) → β < 0 := by
  set D : Set (ℝ × ℝ) := K ×ˢ univ with hDdef
  have hmemD : ∀ s ∈ K, ((s, 0) : ℝ × ℝ) ∈ D := fun s hs => ⟨hs, mem_univ _⟩
  -- the differentials as maps of the model spaces
  set Lf : ℝ → ℝ × ℝ →L[ℝ] E' := fun s => mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f D (s, 0) with hLf
  set Lg : ℝ → ℝ × ℝ →L[ℝ] E' := fun s => mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g D (s, 0) with hLg
  have hLinj : ∀ s ∈ K, Injective (Lf s) := hinj
  have hLrange : ∀ s ∈ K, LinearMap.range (Lg s).toLinearMap = LinearMap.range (Lf s).toLinearMap :=
    hrange
  have hdecomp : ∀ (A : ℝ × ℝ →L[ℝ] E') (a b : ℝ), A (a, b) = a • A (1, 0) + b • A (0, 1) := by
    intro A a b
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hone : ∀ s ∈ K, Lg s (1, 0) = Lf s (1, 0) := fun s hs =>
    mfderivWithin_apply_one_zero_eq_of_core hK hs
      ((hf _ (hmemD s hs)).mdifferentiableWithinAt (by simp))
      ((hg _ (hmemD s hs)).mdifferentiableWithinAt (by simp)) hcore
  -- uniqueness of the coefficients
  have huniq : ∀ s ∈ K, ∀ α β α' β' : ℝ, α • Lf s (1, 0) + β • Lf s (0, 1) =
      α' • Lf s (1, 0) + β' • Lf s (0, 1) → β = β' := by
    intro s hs α β α' β' h
    rw [← hdecomp, ← hdecomp] at h
    exact (Prod.mk.inj (hLinj s hs h)).2
  -- existence of the coefficients
  have hex : ∀ s ∈ K, ∃ α β : ℝ, Lg s (0, 1) = α • Lf s (1, 0) + β • Lf s (0, 1) := by
    intro s hs
    have h1 : Lg s (0, 1) ∈ LinearMap.range (Lf s).toLinearMap := by
      rw [← hLrange s hs]
      exact ⟨(0, 1), rfl⟩
    obtain ⟨⟨a, b⟩, hab⟩ := h1
    exact ⟨a, b, by rw [← hdecomp]; exact hab.symm⟩
  choose! α β hαβ using hex
  -- the coefficient does not vanish
  have hne : ∀ s ∈ K, β s ≠ 0 := by
    intro s hs h0
    have h1 : Lf s (0, 1) ∈ LinearMap.range (Lg s).toLinearMap := by
      rw [hLrange s hs]
      exact ⟨(0, 1), rfl⟩
    obtain ⟨⟨a, b⟩, hab⟩ := h1
    have h2 : Lg s (a, b) = Lf s (a + b * α s, 0) := by
      rw [hdecomp (Lg s), hdecomp (Lf s), hone s hs, hαβ s hs, h0]
      simp only [zero_smul, add_zero, smul_smul]
      rw [add_smul]
    have h3 : Lf s (0, 1) = Lf s (a + b * α s, 0) := by
      rw [← h2]
      exact hab.symm
    exact zero_ne_one (Prod.mk.inj (hLinj s hs h3)).2.symm
  -- the coefficient is continuous
  have hcont : ContinuousOn β K :=
    continuousOn_coeff_of_mfderivWithin hK hf hg hcore hinj hαβ
  -- its sign is constant
  have hsign : (∀ s ∈ K, 0 < β s) ∨ ∀ s ∈ K, β s < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨s₁, hs₁, h₁⟩, s₂, hs₂, h₂⟩ := hcon
    obtain ⟨s, hs, hs0⟩ := hKc.intermediate_value hs₁ hs₂ hcont ⟨h₁, h₂⟩
    exact hne s hs hs0
  rcases hsign with hpos | hneg
  · refine Or.inl fun s hs a b hab => ?_
    have hab' : Lg s (0, 1) = a • Lf s (1, 0) + b • Lf s (0, 1) := hab
    rw [huniq s hs a b (α s) (β s) (hab'.symm.trans (hαβ s hs))]
    exact hpos s hs
  · refine Or.inr fun s hs a b hab => ?_
    have hab' : Lg s (0, 1) = a • Lf s (1, 0) + b • Lf s (0, 1) := hab
    rw [huniq s hs a b (α s) (β s) (hab'.symm.trans (hαβ s hs))]
    exact hneg s hs

end Continuity

section Tangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **The side of a framing is constant along a closed core.**  Two smooth maps of the plane with
the same core curve and the same tangent planes along it, the first an immersion along the core:
the transversal derivative of the second is, modulo the velocity of the core, a positive
multiple of that of the first at all points of the core, or a negative multiple at all points. -/
theorem forall_pos_or_forall_neg_of_range_eq [IsManifold I ∞ S] {f g : ℝ × ℝ → S × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ g) (hcore : ∀ s, g (s, 0) = f (s, 0))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (s, 0)))
    (hrange : ∀ s, LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g (s, 0)).toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (s, 0)).toLinearMap) :
    (∀ s, ∀ α β : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g (s, 0) (0, 1) =
        α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (s, 0) (1, 0) +
          β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (s, 0) (0, 1) → 0 < β) ∨
      ∀ s, ∀ α β : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g (s, 0) (0, 1) =
        α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (s, 0) (1, 0) +
          β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (s, 0) (0, 1) → β < 0 := by
  have key := forall_pos_or_forall_neg_of_mfderivWithin (J := I.prod 𝓘(ℝ, ℝ)) (K := univ)
    uniqueDiffOn_univ isPreconnected_univ (f := f) (g := g)
    (by rw [univ_prod_univ]; exact hf.contMDiffOn) (by rw [univ_prod_univ]; exact hg.contMDiffOn)
    (fun s _ => hcore s) (fun s _ => by rw [univ_prod_univ, mfderivWithin_univ]; exact hinj s)
    (fun s _ => by rw [univ_prod_univ, mfderivWithin_univ, mfderivWithin_univ]; exact hrange s)
  simp only [univ_prod_univ, mfderivWithin_univ, mem_univ, forall_true_left] at key
  exact key

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Along the core the differential within the rectangle `[0, 1] × [-1, 1]` is the differential
within the strip `[0, 1] × ℝ`. -/
theorem mfderivWithin_bandRect_eq_strip {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : ℝ × ℝ → M) (t : ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect (t, 0) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) := by
  have hN : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
    prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
  have hset : bandRect =
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
    rw [bandRect, prod_inter_prod, inter_univ, univ_inter]
  rw [hset, mfderivWithin_inter hN]

/-- The transversal derivative of a map of the strip into the thickened surface at a point of
the core whose transversal is vertical: its component along the surface is zero and its height
is the derivative of the height along the transversal. -/
theorem mfderivWithin_strip_apply_zero_one_of_vertical {f : ℝ × ℝ → S × ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0))
    (hconst : ∀ s, (f (t, s)).1 = (f (t, 0)).1) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :
      ℝ × ℝ →L[ℝ] E × ℝ) (0, 1) = (0, deriv (fun s => (f (t, s)).2) 0) := by
  set D := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) with hD
  have hDf : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
      D := hf.hasMFDerivWithinAt
  -- the vertical line through `(t, 0)`
  set γ : ℝ → ℝ × ℝ := fun s => (t, s) with hγ
  have hγd : HasFDerivAt γ (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
  have hγm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ univ 0
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    hγd.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : (univ : Set ℝ) ⊆ γ ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) := fun s _ => ⟨ht, mem_univ _⟩
  have hcomp := HasMFDerivWithinAt.comp (0 : ℝ) hDf hγm hmaps
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (univ : Set ℝ) (0 : ℝ) :=
    uniqueMDiffWithinAt_univ 𝓘(ℝ, ℝ)
  -- the first component is constant along the line
  have hfst := (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) (f (γ 0))).comp_hasMFDerivWithinAt
    (0 : ℝ) hcomp
  have hfstc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (Prod.fst ∘ f ∘ γ) univ 0 0 :=
    (hasMFDerivWithinAt_const (f (t, 0)).1 univ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_inf_of_right fun s _ => hconst s) rfl
  have e1 := hu.eq hfst hfstc
  -- the height along the line
  have hsnd := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (f (γ 0))).comp_hasMFDerivWithinAt
    (0 : ℝ) hcomp
  set D' : ℝ × ℝ →L[ℝ] E × ℝ := D with hD'
  have hsnd' : HasFDerivWithinAt (Prod.snd ∘ f ∘ γ)
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (D'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)))
      univ 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hsnd
  have hderiv : HasDerivAt (fun s => (f (t, s)).2) ((D' ((0 : ℝ), (1 : ℝ))).2) 0 := by
    have h1 := (hsnd'.hasDerivWithinAt).hasDerivAt univ_mem
    exact h1
  have e1' : (D' ((0 : ℝ), (1 : ℝ))).1 = 0 := by
    have h1 := DFunLike.congr_fun e1 (1 : ℝ)
    have h2 : (D' ((0 : ℝ), (1 : ℝ))).1 =
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (D'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1 := by
      simp
    rw [h2]
    exact h1
  exact Prod.ext e1' hderiv.deriv.symm

/-- **The side of a framing of an arc with vertical upward ends.**  Two germs of tangles with
the same cores of the arcs and the same tangent planes along them (read within the rectangle, as
in `Skein.KRel.IsReparam`): the transversal derivative of the second is nowhere a negative
multiple of that of the first, modulo the velocity of the core, because both point upwards at
the end `t = 0`. -/
theorem pos_of_range_eq_of_isTangleGerm [IsManifold I ∞ S] {X : Set S} {n m : ℕ}
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a') (j : Fin m)
    (hcore : ∀ t ∈ Icc (0 : ℝ) 1, a' j (t, 0) = a j (t, 0))
    (hrange : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) bandRect
        (t, 0)).toLinearMap =
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect
        (t, 0)).toLinearMap) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1) → 0 < β := by
  have key := forall_pos_or_forall_neg_of_mfderivWithin (J := I.prod 𝓘(ℝ, ℝ))
    (uniqueDiffOn_Icc zero_lt_one) isPreconnected_Icc (hg.contMDiffOn j) (hg'.contMDiffOn j)
    hcore (hg.injective_mfderivWithin j) (fun t ht => by
      rw [← mfderivWithin_bandRect_eq_strip, ← mfderivWithin_bandRect_eq_strip]
      exact hrange t ht)
  rcases key with hpos | hneg
  · exact hpos
  · exfalso
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h00 : ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨h0, mem_univ _⟩
    have hend : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
    set Lf : ℝ × ℝ →L[ℝ] E × ℝ := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j)
      (Icc (0 : ℝ) 1 ×ˢ univ) (0, 0) with hLf
    set Lg : ℝ × ℝ →L[ℝ] E × ℝ := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j)
      (Icc (0 : ℝ) 1 ×ˢ univ) (0, 0) with hLg
    have hv : Lf (0, 1) = (0, deriv (fun s => (a j (0, s)).2) 0) :=
      mfderivWithin_strip_apply_zero_one_of_vertical h0
        ((hg.contMDiffOn j).mdifferentiableOn (by simp) (0, 0) h00)
        fun s => (hg.end_vertical j 0 hend s).1
    have hw : Lg (0, 1) = (0, deriv (fun s => (a' j (0, s)).2) 0) :=
      mfderivWithin_strip_apply_zero_one_of_vertical h0
        ((hg'.contMDiffOn j).mdifferentiableOn (by simp) (0, 0) h00)
        fun s => (hg'.end_vertical j 0 hend s).1
    have hp := hg.end_upward j 0 hend
    have hp' := hg'.end_upward j 0 hend
    have heq : Lg (0, 1) = (0 : ℝ) • Lf (1, 0) +
        (deriv (fun s => (a' j (0, s)).2) 0 / deriv (fun s => (a j (0, s)).2) 0) • Lf (0, 1) := by
      rw [hv, hw, zero_smul, zero_add]
      ext
      · simp
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
    exact absurd (hneg 0 h0 0 _ heq) (not_lt.2 (div_pos hp' hp).le)

end Tangle

end Skein.KRel
