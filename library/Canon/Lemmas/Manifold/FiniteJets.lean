/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ExistsMFDerivEq
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Small functions with given differentials at finitely many points

## Main results

* `Manifold.exists_contMDiff_mfderiv_eq_of_finite`: a small smooth function that vanishes at
  finitely many points and has given differentials there.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Finitely many covectors at different points are the differentials of a small smooth function
that vanishes at these points. -/
theorem exists_contMDiff_mfderiv_eq_of_finite {s : Set M} (hs : s.Finite)
    (α : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x, |φ x| < δ) ∧
      ∀ x ∈ s, φ x = 0 ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x = α x := by
  choose g hg using fun x => exists_contMDiffMap_mfderiv_eq x (α x)
  have hb (x : M) : ∃ f : SmoothBumpFunction 𝓘(ℝ, E) x, tsupport f ⊆ (s \ {x})ᶜ := by
    have h : (s \ {x})ᶜ ∈ 𝓝 x :=
      (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨f, -, h⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1 h
    exact ⟨f, h⟩
  choose f hf using hb
  let φ (y : M) : ℝ := ∑ x ∈ hs.toFinset, f x y * (g x y - g x x)
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiff_finsetSum fun x _ =>
      ContMDiff.mul (f x).contMDiff ((g x).contMDiff.sub contMDiff_const)
  have h₁ (y : M) (hy : y ∈ s) : φ =ᶠ[𝓝 y] fun z => g y z - g y y := by
    have h : ∀ x ∈ hs.toFinset, x ≠ y → f x =ᶠ[𝓝 y] 0 := fun x _ hx =>
      notMem_tsupport_iff_eventuallyEq.1 fun h => hf x h ⟨hy, hx.symm⟩
    have h' := (eventually_all_finset _).2 fun x hx => eventually_imp_distrib_left.2 (h x hx)
    filter_upwards [h', (f y).eventuallyEq_one] with z hz hz'
    refine (Finset.sum_eq_single y (fun x hx hxy => ?_) fun h =>
      (h (hs.mem_toFinset.2 hy)).elim).trans ?_
    · rw [hz x hx hxy, Pi.zero_apply, zero_mul]
    · rw [hz', Pi.one_apply, one_mul]
  let θ (t : ℝ) : ℝ := δ / 2 * Real.sin (2 / δ * t)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hθ₀ : HasDerivAt θ 1 0 := by
    have h := ((Real.hasDerivAt_sin (2 / δ * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 / δ))).const_mul (δ / 2)
    refine h.congr_deriv ?_
    rw [mul_zero, Real.cos_zero]
    field_simp
  refine ⟨θ ∘ φ, hθ.contMDiff.comp hφ, fun x => ?_, fun x hx => ?_⟩
  · have h := Real.abs_sin_le_one (2 / δ * φ x)
    change |δ / 2 * Real.sin (2 / δ * φ x)| < δ
    rw [abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith
  · have h₀ : φ x = 0 := (h₁ x hx).eq_of_nhds.trans (sub_self _)
    refine ⟨by simp [θ, h₀], ?_⟩
    have h := ((g x).contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
    rw [hg] at h
    have h₂ : HasDerivAt (fun t => θ (t - g x x)) 1 (g x x) :=
      HasDerivAt.comp_sub_const (g x x) (g x x) (by rwa [sub_self])
    have h₃ := (HasMFDerivAt.comp x h₂.hasFDerivAt.hasMFDerivAt h).congr_of_eventuallyEq
      ((h₁ x hx).fun_comp θ)
    exact h₃.mfderiv.trans (ContinuousLinearMap.ext fun v => mul_one (α x v))

end Manifold
