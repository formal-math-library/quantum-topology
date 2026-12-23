/-
The window move along the fibres and curves with a given regular shadow, at one parameter.
-/
import Canon.Lemmas.Skein.Fibred.Vertical
import Canon.Lemmas.Skein.RelFibred.Curves

/-!
# The window move at one parameter

For systems of closed curves the move of a curve along the fibres over a window of parameters
(`Skein.Fibred.windowMove`) and the fact that a curve with a regular shadow is immersed are
stated for curves which are smooth on the whole line (`Canon/Lemmas/Skein/Fibred/Vertical.lean`).
For systems with arcs the curves are smooth only near the parameters of their windows, so both
facts are needed at one parameter.

## Main results

* `Skein.Fibred.IsFibreChart.contMDiffAt_windowMove`: the window move is smooth in the time and
  the parameter at a parameter near which the weight vanishes or whose point lies over the
  domain of the base chart.
* `Skein.RelFibred.IsRegularOverOn.injective_mfderiv_of_proj_eq`: a curve which near a parameter
  of a window has the shadow of a curve of a system with regular shadows is immersed there.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {μ : ℝ → ℝ} {γ γ' : ℝ → M} {u s : ℝ}

/-- The window move is smooth in the time and the parameter at a parameter `s` near which the
curve `γ` is smooth and in the interior, when the weight vanishes near `s` or the point `γ s`
lies over the domain of the base chart. -/
theorem IsFibreChart.contMDiffAt_windowMove (h : IsFibreChart o p e ψ)
    (hpc : ContinuousAt p (γ s)) (hμ : ContDiffAt ℝ ∞ μ s)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s) (hγ' : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ' s)
    (hint : ∀ᶠ t in 𝓝 s, I.IsInteriorPoint (γ t)) (hint' : I.IsInteriorPoint (γ' s))
    (hproj : p (γ' s) = p (γ s)) (hs : (∀ᶠ t in 𝓝 s, μ t = 0) ∨ p (γ s) ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => windowMove p e ψ μ γ γ' q.1 q.2) (u, s) := by
  have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (u, s)) (𝓝 s) := continuous_snd.continuousAt
  rcases hs with hz | hsrc
  · -- near `s` nothing moves
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => γ q.2) (u, s) :=
      ContMDiffAt.comp (u, s) (f := fun q : ℝ × ℝ => q.2) hγ contDiffAt_snd.contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hsnd.eventually hz, hsnd.eventually hint] with q hq hq'
    exact h.windowMove_of_mul_eq_zero hq' (by rw [hq, mul_zero])
  · -- near `s` the curve lies in the fibre chart
    have hcont : ContinuousAt (fun q : ℝ × ℝ => p (γ q.2)) (u, s) :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => γ q.2) hpc
        (ContinuousAt.comp (f := fun q : ℝ × ℝ => q.2) hγ.continuousAt
          continuous_snd.continuousAt)
    have ha : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (γ q.2)) (u, s) :=
      ContDiffAt.comp (u, s) (f := fun q : ℝ × ℝ => q.2) (g := fun t => fibreInv ψ (γ t))
        (h.deriv_chart_shadow hγ (h.mem_range _ hint.self_of_nhds hsrc)).1 contDiffAt_snd
    have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (γ' q.2)) (u, s) :=
      ContDiffAt.comp (u, s) (f := fun q : ℝ × ℝ => q.2) (g := fun t => fibreInv ψ (γ' t))
        (h.deriv_chart_shadow hγ' (h.mem_range _ hint' (hproj ▸ hsrc))).1 contDiffAt_snd
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 * μ q.2) (u, s) :=
      contDiffAt_fst.mul (ContDiffAt.comp (u, s) (f := fun q : ℝ × ℝ => q.2) hμ contDiffAt_snd)
    have hG : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        (!₂[fibreInv ψ (γ q.2) 0, fibreInv ψ (γ q.2) 1,
          (1 - q.1 * μ q.2) * fibreInv ψ (γ q.2) 2 +
            q.1 * μ q.2 * fibreInv ψ (γ' q.2) 2] : EuclideanSpace ℝ (Fin 3))) (u, s) := by
      rw [contDiffAt_euclidean]
      intro k
      fin_cases k
      · exact contDiffAt_euclidean.1 ha 0
      · exact contDiffAt_euclidean.1 ha 1
      · exact ((contDiffAt_const.sub hw).mul (contDiffAt_euclidean.1 ha 2)).add
          (hw.mul (contDiffAt_euclidean.1 hb 2))
    have h2 := h.contMDiff.contMDiffAt.comp (u, s) hG.contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with q hq
    exact if_pos hq

end Skein.Fibred

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {N : ℕ} {c : Fin N → ℝ → M} {per : Fin N → Bool} {x : Fin N} {σ : ℝ} {γ : ℝ → M}

/-- A curve in the interior of `M` which, near a parameter `σ` of the window of the curve `c x`
of a system with regular shadows, is smooth and has the shadow of `c x`, is immersed at `σ`. -/
theorem IsRegularOverOn.injective_mfderiv_of_proj_eq (hp : IsFibred o p)
    (hreg : IsRegularOverOn o p c per univ) (hσ : σ ∈ window per x)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ σ) (hint : ∀ᶠ t in 𝓝 σ, I.IsInteriorPoint (γ t))
    (hproj : ∀ᶠ t in 𝓝 σ, p (γ t) = p (c x t)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ σ) := by
  have hintσ : I.IsInteriorPoint (γ σ) := hint.self_of_nhds
  obtain ⟨e, ψ, h, hpx⟩ := hp (γ σ) hintσ
  have hne := hreg.1 e ψ h x σ hσ trivial (hproj.self_of_nhds ▸ hpx)
  have hfun : (fun t => e (p (c x t))) =ᶠ[𝓝 σ] fun t => e (p (γ t)) := by
    filter_upwards [hproj] with t ht
    rw [ht]
  rw [hfun.deriv_eq] at hne
  have hg : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv ψ) (γ σ) :=
    h.contMDiffAt_fibreInv_of_mem_source hintσ hpx
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv ψ ∘ γ) σ :=
    hg.comp σ hγ
  have hev : (fun t => e (p (γ t))) =ᶠ[𝓝 σ] fun t =>
      (!₂[(fibreInv ψ ∘ γ) t 0, (fibreInv ψ ∘ γ) t 1] : EuclideanSpace ℝ (Fin 2)) := by
    have hcont : ContinuousAt (fun t => p (γ t)) σ :=
      ContinuousAt.comp (hp.continuousAt hintσ) hγ.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hpx), hint] with t ht ht'
    exact (h.vertical_fibreInv ht' ht).symm
  by_contra hinj
  have hzero : mfderiv 𝓘(ℝ, ℝ) I γ σ = 0 := eq_zero_of_not_injective _ hinj
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fibreInv ψ ∘ γ) σ =
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fibreInv ψ) (γ σ)).comp
        (mfderiv 𝓘(ℝ, ℝ) I γ σ) :=
    mfderiv_comp σ (hg.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  rw [hzero, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hd
  have hdiff : DifferentiableAt ℝ (fibreInv ψ ∘ γ) σ :=
    (contMDiffAt_iff_contDiffAt.1 hcomp).differentiableAt (by simp)
  have hderiv : deriv (fibreInv ψ ∘ γ) σ = 0 := by
    change fderiv ℝ (fibreInv ψ ∘ γ) σ 1 = 0
    rw [hd]
    rfl
  refine hne ?_
  rw [hev.deriv_eq]
  have h2 := ((contDiff_vertical.differentiable (by simp)).differentiableAt (x :=
    (fibreInv ψ ∘ γ) σ)).hasFDerivAt.comp_hasDerivAt σ hdiff.hasDerivAt
  rw [hderiv, map_zero] at h2
  exact h2.deriv

end Skein.RelFibred
