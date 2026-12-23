/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.GermWindow
import Canon.Lemmas.Skein.Fibred.StrandGraph
import Canon.Lemmas.Skein.Wall.VerticalPush
import Canon.Lemmas.Skein.Wall.WallChartChange

/-!
# The framing made vertical along an arc

Let the core of a component of a germ of a tangle run over the domain of a wall chart, with
immersed shadow, along a window of interior parameters.  The window surgery for germs of tangles
(`Skein.KRel.IsTangleGerm.exists_window_framingHomotopic`) replaces the framing along an inner
window by the vertical band over the core, within its class.

## Main results

* `Skein.KRel.exists_framingHomotopic_vertical_arc`: the germ is a framing in the class of a germ
  which along the inner window is the vertical band `(s, t) ↦ (x(s), z(s) + t)`.

The band is `ψ ∘ Sg`, where `ψ` is the wall chart and `Sg (s, t) = Q s + t e₂` for a smooth curve
`Q` of `ℝ³` equal near the window to the core read in the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- The differential at `(s, 0)` of the vertical band `(s, t) ↦ Q s + t e₂` over a smooth curve
`Q` of `ℝ³` is injective if the velocity of the shadow of `Q` at `s` does not vanish. -/
theorem injective_fderiv_add_smul_single {Q : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hQ : ContDiff ℝ ∞ Q) {s : ℝ} (hs : shadowL (deriv Q s) ≠ 0) :
    Injective (fderiv ℝ (fun x : ℝ × ℝ => Q x.1 + x.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (s, 0)) := by
  have hQd : HasDerivAt Q (deriv Q s) s :=
    (hQ.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => Q x.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv Q s)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      ((s, 0) : ℝ × ℝ) :=
    hQd.hasFDerivAt.comp ((s, 0) : ℝ × ℝ) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      ((s, 0) : ℝ × ℝ) :=
    hasFDerivAt_snd.smul_const _
  have h12 : HasFDerivAt
      (fun x : ℝ × ℝ => Q x.1 + x.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) _
      ((s, 0) : ℝ × ℝ) := h1.add h2
  rw [h12.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : v.1 • deriv Q s + v.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0 := by
    simpa using hv
  have hsh : v.1 • shadowL (deriv Q s) = 0 := by
    have := congrArg shadowL hv'
    simpa [shadowL_single_two] using this
  have hv1 : v.1 = 0 := (smul_eq_zero.1 hsh).resolve_right hs
  rw [hv1, zero_smul, zero_add] at hv'
  have hv2 : v.2 = 0 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hv'
    simpa using this
  exact Prod.ext hv1 hv2

/-- Let the core of the component `k` of a germ of a tangle run over the domain of
a wall chart, with immersed shadow, for the parameters of a window `[s₁, s₂]` of interior
parameters, shorter than a period.  Then the germ is a framing in the same class as a germ which,
for the parameters of the inner window `[α, β]` and `|t| ≤ w`, is the vertical band
`(s, t) ↦ (x(s), z(s) + t)` over the core, and which has not changed outside the window. -/
theorem exists_framingHomotopic_vertical_arc [T2Space S] {o : Manifold.Orientation I S}
    {W X : Set S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (k : Fin n ⊕ Fin m) {s₁ α β s₂ : ℝ} (h1 : s₁ < α) (hαβ : α ≤ β) (h2 : β < s₂)
    (hlt : s₂ - s₁ < 1) (hdom : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k))
    (hsrc : ∀ s ∈ Icc s₁ s₂, (core c a k s).1 ∈ e.source)
    (himm : ∀ s ∈ Icc s₁ s₂, deriv (fun s' => e (core c a k s').1) s ≠ 0) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (w : ℝ), 0 < w ∧
      FramingHomotopic I X c c' a a' ∧
      (∀ s ∈ Icc α β, ∀ t : ℝ, |t| ≤ w →
        Sum.elim c' a' k (s, t) = ((core c a k s).1, (core c a k s).2 + t)) ∧
      ∀ (k' : Fin n ⊕ Fin m) (s : ℝ), (k' ≠ k ∨ ∀ z : ℤ, s + (z : ℝ) ∉ Ioo s₁ s₂) →
        ∀ t, Sum.elim c' a' k' (s, t) = Sum.elim c a k' (s, t) := by
  have hF := hψ.isFibreChart
  -- the core read in the wall chart is smooth on an open set of parameters about the window
  set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => Fibred.fibreInv ψ (core c a k s) with hP
  set U : Set ℝ := {s | s ∈ interior (coreDom (n := n) (m := m) k) ∧ (core c a k s).1 ∈ e.source}
    with hUdef
  have hcoreAt : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (core c a k) s := fun s hs =>
    hψ.contMDiffAt_core hg (interior_subset hs.1) hs.2
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have hpre : (core c a k) ⁻¹' (Prod.fst ⁻¹' e.source) ∈ 𝓝 s :=
      (hcoreAt s hs).continuousAt.preimage_mem_nhds
        ((e.open_source.preimage continuous_fst).mem_nhds hs.2)
    filter_upwards [isOpen_interior.mem_nhds hs.1, hpre] with s' h1' h2'
    exact ⟨h1', h2'⟩
  have hsub : Icc s₁ s₂ ⊆ U := fun s hs => ⟨hdom hs, hsrc s hs⟩
  have hPs : ∀ s ∈ U, ContDiffAt ℝ ∞ P s := fun s hs =>
    contMDiffAt_iff_contDiffAt.1
      ((hF.contMDiffAt_fibreInv (hψ.mem_range_iff.2 hs.2)).comp s (hcoreAt s hs))
  obtain ⟨Q, hQ, hQP⟩ := Fibred.exists_contDiff_eventuallyEq_of_Icc_subset hU
    (h1.le.trans (hαβ.trans h2.le)) hsub hPs
  have hQeq : ∀ s ∈ Icc s₁ s₂, ψ (Q s) = core c a k s := fun s hs => by
    rw [(hQP s hs).eq_of_nhds]
    exact hF.apply_fibreInv (hψ.mem_range_iff.2 (hsrc s hs))
  -- the velocity of the shadow of the core in the chart
  have hvel : ∀ s ∈ Icc s₁ s₂, shadowL (deriv Q s) ≠ 0 := fun s hs => by
    have hev : (fun s' => e (core c a k s').1) =ᶠ[𝓝 s] fun s' => shadowL (Q s') := by
      filter_upwards [hQP s hs, hU.mem_nhds (hsub hs)] with s' h1' h2'
      rw [h1']
      exact hF.chart_proj_fibreInv (hψ.mem_range_iff.2 h2'.2)
    have hd : HasDerivAt (fun s' => shadowL (Q s')) (shadowL (deriv Q s)) s :=
      shadowL.hasFDerivAt.comp_hasDerivAt s
        (hQ.differentiable (by simp)).differentiableAt.hasDerivAt
    have := himm s hs
    rwa [hev.deriv_eq, hd.deriv] at this
  -- the window surgery with the vertical band over the core
  set Sg : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x => Q x.1 + x.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hSg
  have hS : ContDiff ℝ ∞ Sg := (hQ.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  obtain ⟨c', a', w, hw, hfr, hband, hout⟩ := hg.exists_window_framingHomotopic k
    hF.isLocalDiffeomorph hF.injective h1 hαβ h2 hlt hdom hS
    (fun s hs => by simpa [hSg] using hQeq s hs)
    (fun s hs => injective_fderiv_add_smul_single hQ (hvel s hs))
  refine ⟨c', a', w, hw, hfr, fun s hs t ht => ?_, hout⟩
  have hs' : s ∈ Icc s₁ s₂ := ⟨h1.le.trans hs.1, hs.2.trans h2.le⟩
  have hq := hQeq s hs'
  rw [hψ.apply_eq] at hq
  rw [hband s hs t ht, hψ.apply_eq, ← hq]
  simp [hSg]

end Skein.KRel
