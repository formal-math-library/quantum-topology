/-
Spectral curves in exponential variables from those in affine ones.
-/
import Canon.Analysis.Complex.TopologicalRecursion.BergmanKernel
import Canon.Lemmas.StatementNotions.EynardOrantin.Separation
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The same curve with `x`, `y` and with `u = (log x) / d`, `v = log y`

A plane curve that is a spectral curve for its coordinates `x`, `y` is one for their logarithms if
`y` is not the zero function and has no zero at a branch point.

## Main result

* `Supplements.ExponentialCurve.nonempty_of_classical`: this claim.
-/

noncomputable section

open Filter TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace EynardOrantin

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- A spectral curve for `x` and `y` is one for `u = (log x) / d` and `v = log y`, if `y` is not the
zero function and has no zero at a branch point of `x` that is no zero of `x`. -/
theorem _root_.Supplements.ExponentialCurve.nonempty_of_classical (C : ClassicalSpectralCurve X)
    {d : ℕ} (hd : (d : ℂ) ≠ 0) (hAB : IsMarking A B)
    (hx : ∀ a, MeromorphicNFAt (C.x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (hy : ∀ a, IsBranchPoint C.x a → C.x a ≠ 0 → C.y a ≠ 0)
    (h₀ : ∃ a, AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ C.y a ≠ 0) :
    Nonempty (SpectralCurve C.x C.y A B d) := by
  refine (nonempty_spectralCurve_iff hAB (fun a => ⟨C.meromorphicAt_x a, C.meromorphicAt_y a⟩)
    C.exists_finite_injOn h₀).2 fun a ha => ?_
  set c := extChartAt 𝓘(ℂ) a a with hc
  set f := C.x ∘ (extChartAt 𝓘(ℂ) a).symm with hf
  have hdu : chartCoeff (fun p => dlog C.x p / d) a =ᶠ[𝓝 c] fun z => logDeriv f z / d :=
    chartCoeff_du C.x a
  have hord : meromorphicOrderAt f c ≠ ⊤ := fun h => by
    have h1 : f =ᶠ[𝓝 c] fun _ => 0 := (hx a).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      analyticAt_const.meromorphicNFAt |>.1 (meromorphicOrderAt_eq_top_iff.1 h)
    have h2 : deriv f =ᶠ[𝓝 c] fun _ => 0 := h1.deriv.trans (by simp)
    exact C.simple_branchPoint a ⟨analyticAt_const.congr h1.symm, h2.self_of_nhds⟩
      (by rw [h2.deriv_eq, deriv_const])
  have hlim := tendsto_zero_of_meromorphicOrderAt_pos ha
  obtain ⟨y, hy', hy0, hxy⟩ := exists_eq_of_logDeriv (hx a).meromorphicAt hord (by
    have h1 : Tendsto (fun z => (z - c) * (d * chartCoeff (fun p => dlog C.x p / d) a z)) (𝓝[≠] c)
        (𝓝 ((c - c) * (d * 0))) :=
      (((continuous_id.sub continuous_const).tendsto c).mono_left nhdsWithin_le_nhds).mul
        (tendsto_const_nhds.mul hlim)
    rw [sub_self, zero_mul] at h1
    refine h1.congr' (mem_nhdsWithin_of_mem_nhds (hdu.mono fun z hz => ?_))
    rw [hz, mul_div_cancel₀ _ hd])
  have hfy : f =ᶠ[𝓝 c] y := (hx a).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hy'.meromorphicNFAt |>.1 hxy
  have hfa : AnalyticAt ℂ f c := hy'.congr hfy.symm
  have hf0 : f c ≠ 0 := by rwa [hfy.self_of_nhds]
  have hdf : deriv f c = 0 := by
    have h1 := ((hfa.deriv.div hfa hf0).div analyticAt_const hd).congr
      (f := fun z => logDeriv f z / d) (g := chartCoeff (fun p => dlog C.x p / d) a) hdu.symm
    have h2 := (meromorphicOrderAt_pos_iff h1).1 ha
    rw [hdu.self_of_nhds] at h2
    simpa [logDeriv_apply, hf0, Nat.cast_ne_zero.1 hd] using h2
  have hb : IsBranchPoint C.x a := ⟨hfa, hdf⟩
  have hxa : C.x a ≠ 0 := by
    rwa [hf, hc, Function.comp_apply, extChartAt_to_inv] at hf0
  have hya : (C.y ∘ (extChartAt 𝓘(ℂ) a).symm) c ≠ 0 := by
    rw [hc, Function.comp_apply, extChartAt_to_inv]
    exact hy a hb hxa
  refine ⟨?_, C.analyticAt_y_of_isBranchPoint a hb, hy a hb hxa,
    div_ne_zero (C.deriv_y_ne_zero_of_isBranchPoint a hb) hya⟩
  have h3 : HasDerivAt (fun z => logDeriv f z / d)
      ((deriv (deriv f) c * f c - deriv f c * deriv f c) / f c ^ 2 / d) c :=
    (hfa.deriv.differentiableAt.hasDerivAt.div hfa.differentiableAt.hasDerivAt hf0).div_const _
  rw [hdu.deriv_eq, h3.deriv, hdf, zero_mul, sub_zero]
  exact div_ne_zero (div_ne_zero (mul_ne_zero (C.simple_branchPoint a hb) hf0) (pow_ne_zero 2 hf0))
    hd

/-- A spectral curve for `x` and `y` is one for `u = (log x) / 2` and `v = log y`, if `y` is not the
zero function and has no zero at a branch point of `x` that is no zero of `x`. -/
theorem nonempty_spectralCurve_of_classical (C : ClassicalSpectralCurve X) (hAB : IsMarking A B)
    (hx : ∀ a, MeromorphicNFAt (C.x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (hy : ∀ a, IsBranchPoint C.x a → C.x a ≠ 0 → C.y a ≠ 0)
    (h₀ : ∃ a, AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ C.y a ≠ 0) :
    Nonempty (SpectralCurve C.x C.y A B) :=
  Supplements.ExponentialCurve.nonempty_of_classical C two_ne_zero hAB hx hy h₀

end EynardOrantin

end
