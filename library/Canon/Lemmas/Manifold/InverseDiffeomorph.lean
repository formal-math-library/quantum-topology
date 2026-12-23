import Canon.Lemmas.Manifold.InverseFunction
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Bijective maps with bijective differential are diffeomorphisms

For manifolds modelled on complete normed spaces, without boundary:

* `OpenPartialHomeomorph.contMDiffAt_symm_of_bijective_mfderiv`: if a partial homeomorphism is
  `C^n` at a point with bijective differential there, its inverse is `C^n` at the image point
  (the easy half of the inverse function theorem, on manifolds);
* `Homeomorph.contMDiff_symm_of_bijective_mfderiv`: the inverse of a `C^n` homeomorphism whose
  differential is bijective at every point is `C^n`;
* `Manifold.exists_diffeomorph_of_bijective_mfderiv`: a bijective `C^n` map whose differential is
  bijective at every point is a `C^n` diffeomorphism.
-/

open scoped Manifold Topology ContDiff
open Function

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {n : WithTop ℕ∞}

/-- If a partial homeomorphism between manifolds without boundary is `C^n` at `e.symm y`, for
some `n ≠ 0`, and its differential there is bijective, then its inverse is `C^n` at `y`. -/
theorem _root_.OpenPartialHomeomorph.contMDiffAt_symm_of_bijective_mfderiv
    (e : OpenPartialHomeomorph M N) {y : N} (hy : y ∈ e.target) (hn : n ≠ 0)
    (he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n e (e.symm y))
    (hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e (e.symm y))) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) n e.symm y := by
  set x := e.symm y with hx
  have hex : e x = y := e.right_inv hy
  set φ := chartAt E x with hφ
  set ψ := chartAt F y with hψ
  have hxφ : x ∈ φ.source := mem_chart_source E x
  have hyψ : y ∈ ψ.source := mem_chart_source F y
  -- the map read in the charts, as a partial homeomorphism of the model spaces
  set G : OpenPartialHomeomorph E F := φ.symm.trans (e.trans ψ) with hG
  have hGcoe : ⇑G = ψ ∘ e ∘ φ.symm := rfl
  have hGsymm : ⇑G.symm = φ ∘ e.symm ∘ ψ.symm := rfl
  have ha : ψ y ∈ G.target := by
    simp only [hG, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
      Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, ψ.left_inv hyψ]
    exact ⟨⟨ψ.map_source hyψ, hy⟩, hxφ⟩
  have hGa : G.symm (ψ y) = φ x := by
    rw [hGsymm]
    simp only [Function.comp_apply, ψ.left_inv hyψ]
    rfl
  -- smoothness and the derivative of the map read in the charts
  have hgd : ContDiffAt ℝ n G (φ x) := by
    have h := (contMDiffAt_iff.1 he).2
    rw [hex] at h
    simpa [hGcoe, hφ, hψ, contDiffWithinAt_univ] using h
  have hmd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) e x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e x) :=
    (he.mdifferentiableAt hn).hasMFDerivAt
  have hfd : HasFDerivAt G (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e x) (φ x) := by
    have h := hmd.2
    rw [writtenInExtChartAt, hex] at h
    refine hasFDerivWithinAt_univ.1 ?_
    simp only [hGcoe, hφ, hψ, mfld_simps] at h ⊢
    exact h
  obtain ⟨f₀', hf₀'⟩ : ∃ f₀' : E ≃L[ℝ] F,
      (f₀' : E →L[ℝ] F) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e x :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
      (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  have hsymm : ContDiffAt ℝ n G.symm (ψ y) := by
    refine G.contDiffAt_symm (f₀' := f₀') ha ?_ ?_
    · rw [hGa, hf₀']
      exact hfd
    · rw [hGa]
      exact hgd
  -- back to the manifolds
  rw [contMDiffAt_iff]
  refine ⟨e.continuousAt_symm hy, ?_⟩
  simpa [hGsymm, hφ, hψ, hx, contDiffWithinAt_univ] using hsymm

/-- The inverse of a `C^n` homeomorphism between manifolds without boundary whose differential
is bijective at every point is `C^n`; here `n ≠ 0`. -/
theorem _root_.Homeomorph.contMDiff_symm_of_bijective_mfderiv (e : M ≃ₜ N) (hn : n ≠ 0)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n e)
    (hbij : ∀ x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e x)) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) n e.symm := by
  intro y
  exact e.toOpenPartialHomeomorph.contMDiffAt_symm_of_bijective_mfderiv (Set.mem_univ y) hn
    (he (e.symm y)) (hbij (e.symm y))

/-- A bijective `C^n` map between manifolds without boundary whose differential is bijective at
every point is a `C^n` diffeomorphism; here `n ≠ 0`. -/
theorem exists_diffeomorph_of_bijective_mfderiv {f : M → N} (hn : n ≠ 0)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n f) (hbij : Bijective f)
    (hd : ∀ x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    ∃ φ : M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N, ⇑φ = f := by
  have hopen : IsOpenMap f :=
    isOpenMap_of_bijective_mfderiv (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hd
  let e : M ≃ₜ N := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hf.continuous hopen
  have hsymm : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) n e.symm :=
    e.contMDiff_symm_of_bijective_mfderiv hn hf hd
  exact ⟨{ toEquiv := e.toEquiv
           contMDiff_toFun := hf
           contMDiff_invFun := hsymm }, rfl⟩

end Manifold
