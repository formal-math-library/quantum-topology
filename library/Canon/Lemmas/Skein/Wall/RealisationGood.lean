/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.StepWallPoints
import Canon.Lemmas.Skein.Wall.WallDisc
import Canon.Lemmas.Skein.Wall.WallHeights
import Canon.Lemmas.Skein.Wall.ThinWall

/-!
# Vertical transversality of the thin bands gives good position of the cores

A stated tangle which is vertically transverse to the wall (`Skein.IsVerticalCrossing`) has a
parametrisation whose bands cross `W × ℝ` vertically and transversally, with distinct heights.
The local analysis of the wall presentation reads the same position on the cores, in wall
charts (`Skein.KRel.IsCoreGood`).  This file passes from the first form to the second.

## Main results

* `Skein.KRel.IsWallChart.deriv_chart_zero_ne_zero_of_isTransverseAtB`: a curve which crosses the
  wall transversally, by a local equation of the wall, has nonzero derivative of its first
  coordinate in a wall chart.
* `Skein.KRel.IsTangleGerm.isCoreGood_of_thinBand`: a germ of a tangle whose thin bands cross
  the wall vertically and transversally, with distinct heights over each component of the wall,
  has its cores in good position.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **Transversality read in a wall chart.**  Let a curve `γ` of the surface cross the wall
transversally at the time `s`: near `γ s` the wall is the zero set of a smooth function `φ`, and
`φ ∘ γ` has nonzero derivative at `s`.  If `γ s` lies in the domain of a wall chart, in which
`γ` is differentiable at `s`, then the first coordinate of `γ` in the chart has nonzero
derivative at `s`.  (In the chart the wall is the line `x = 0`, so the differential of `φ`
kills the direction of that line.) -/
theorem IsWallChart.deriv_chart_zero_ne_zero_of_isTransverseAtB {o : Manifold.Orientation I S}
    {W : Set S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {γ : ℝ → S} {s : ℝ}
    (hsrc : γ s ∈ e.source) (hwall : e (γ s) 0 = 0) (hcont : ContinuousAt γ s)
    (hdiff : DifferentiableAt ℝ (fun s' => e (γ s')) s) (htr : IsTransverseAtB I W γ s) :
    deriv (fun s' => e (γ s') 0) s ≠ 0 := by
  obtain ⟨U, hU, φ, hφ, hWU, d, hd0, hder⟩ := htr
  intro h0
  set v₀ : EuclideanSpace ℝ (Fin 2) := e (γ s) with hv₀
  have hsymm : e.symm v₀ = γ s := e.left_inv hsrc
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := φ ∘ e.symm with hf
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  -- `f` is differentiable at `v₀`
  have hfd : DifferentiableAt ℝ f v₀ := by
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ f v₀ :=
      ContMDiffAt.comp (g := φ) v₀ (hφ.contMDiffAt (hsymm ▸ hU)) hψ.contMDiff_symm.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  -- `φ ∘ γ` is `f` after the chart near `s`
  have hfg : (φ ∘ γ) =ᶠ[𝓝 s] f ∘ fun s' => e (γ s') := by
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with s' hs'
    simp only [hf, Function.comp_apply]
    rw [e.left_inv hs']
  have hcomp : HasDerivAt (f ∘ fun s' => e (γ s')) (fderiv ℝ f v₀ (deriv (fun s' => e (γ s')) s))
      s := hfd.hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt
  have hd : d = fderiv ℝ f v₀ (deriv (fun s' => e (γ s')) s) :=
    (hder.congr_of_eventuallyEq hfg.symm).unique hcomp
  -- `f` vanishes on the line `x = 0` near `v₀`
  have hline : ∀ᶠ t : ℝ in 𝓝 0, f (v₀ + t • e₁) = 0 := by
    have hc : ContinuousAt (fun t : ℝ => e.symm (v₀ + t • e₁)) 0 :=
      hψ.contMDiff_symm.continuous.continuousAt.comp (by fun_prop)
    have hU' : U ∈ 𝓝 (e.symm (v₀ + (0 : ℝ) • e₁)) := by
      rw [zero_smul, add_zero, hsymm]
      exact hU
    filter_upwards [hc.preimage_mem_nhds hU'] with t ht
    have hw : e.symm (v₀ + t • e₁) ∈ W := by
      rw [hψ.symm_mem_wall_iff]
      simp [he₁, hwall]
    have : e.symm (v₀ + t • e₁) ∈ {z ∈ U | φ z = 0} := hWU ▸ ⟨hw, ht⟩
    exact this.2
  have hkill : fderiv ℝ f v₀ e₁ = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => v₀ + t • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add v₀
    have h2 : HasDerivAt (fun t : ℝ => f (v₀ + t • e₁)) (fderiv ℝ f v₀ e₁) 0 := by
      have h3 : HasFDerivAt f (fderiv ℝ f v₀) (v₀ + (0 : ℝ) • e₁) := by
        rw [zero_smul, add_zero]
        exact hfd.hasFDerivAt
      exact h3.comp_hasDerivAt 0 h1
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hline)
  -- the velocity in the chart is along the line
  have hzero : deriv (fun s' => e (γ s')) s 0 = 0 := by
    rw [← h0]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
      hdiff.hasDerivAt).deriv).symm
  have hvel : deriv (fun s' => e (γ s')) s = deriv (fun s' => e (γ s')) s 1 • e₁ := by
    ext i
    fin_cases i
    · simp [he₁, hzero]
    · simp [he₁]
  rw [hvel, map_smul, hkill, smul_zero] at hd
  exact hd0 hd

/-- A germ of a tangle whose thin bands of the width `w` cross `W × ℝ`
vertically and transversally, with distinct heights over each component of `W`, has its cores in
good position with respect to the wall. -/
theorem IsTangleGerm.isCoreGood_of_thinBand (o : Manifold.Orientation I S)
    {W : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) {w : ℝ}
    (hvert : (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w a j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w c) (thinBand w a),
        ∀ q ∈ bandSystemSet (thinBand w c) (thinBand w a), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q) :
    IsCoreGood o W c a := by
  obtain ⟨hC, hA, hH⟩ := hvert
  have hmem : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ bandSystemSet (thinBand w c) (thinBand w a) := by
    rintro (i | j) s hs
    · exact Or.inl ⟨i, s, 0, by simp, by simp [thinBand_apply]⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, ⟨(s, 0), ⟨hs, by simp⟩, by simp [thinBand_apply]⟩⟩)
  refine ⟨fun e ψ hψ k s hs hsrc hwall => ?_, fun k k' s hs s' hs' hW hW' hcomp hheight => ?_⟩
  · have hw : (core c a k s).1 ∈ W := (hψ.mem_wall_iff _ hsrc).2 hwall
    have htr : IsTransverseAtB I W (fun s' => (core c a k s').1) s := by
      rcases k with i | j
      · have h := (hC i (s, 0) (by simp) (by simpa [thinBand_apply] using hw)).2.2
        simpa [thinBand_apply] using h
      · have h := (hA j (s, 0) ⟨hs, by simp⟩ (by simpa [thinBand_apply] using hw)).2.2
        simpa [thinBand_apply] using h
    exact hψ.deriv_chart_zero_ne_zero_of_isTransverseAtB (γ := fun s' => (core c a k s').1)
      hsrc hwall (continuous_fst.continuousAt.comp (hψ.contMDiffAt_core hg hs hsrc).continuousAt)
      (hψ.differentiableAt_chart_core hg hs hsrc) htr
  · exact hg.sameParam_of_core_eq hs hs'
      (hH _ (hmem k s hs) _ (hmem k' s' hs') hW hW' hcomp hheight)

end Skein.KRel
