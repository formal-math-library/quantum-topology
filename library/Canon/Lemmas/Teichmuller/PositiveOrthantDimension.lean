/-
Diffeomorphisms between positive orthants: dimension, inverses and composites.
-/
import Canon.Teichmuller.PositiveDiffeomorphism
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Diffeomorphisms between positive orthants

A real-analytic diffeomorphism between positive orthants has as many coordinates at the source as
at the target, as the derivative at a point is a linear isomorphism; composites and inverses of
such diffeomorphisms are again such diffeomorphisms.

## Main results

* `Teichmuller.IsPositiveAnalyticDiffeomorphism.natCard_eq`.
* `Teichmuller.IsPositiveAnalyticDiffeomorphism.symm`,
  `Teichmuller.IsPositiveAnalyticDiffeomorphism.comp`.
-/

open scoped Topology

namespace Teichmuller

variable {σ τ ν : Type*}

/-- A composite of maps between orthants which extend analytically extends analytically. -/
theorem IsPositiveAnalytic.comp [Fintype σ] [Fintype τ] [Fintype ν]
    {F : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}}
    {F' : (τ → {r : ℝ // 0 < r}) → ν → {r : ℝ // 0 < r}} (hF' : IsPositiveAnalytic F')
    (hF : IsPositiveAnalytic F) : IsPositiveAnalytic (F' ∘ F) := by
  obtain ⟨G, hG, hGF⟩ := hF
  obtain ⟨G', hG', hGF'⟩ := hF'
  refine ⟨G' ∘ G, hG'.comp hG fun u hu c => ?_, fun f => ?_⟩
  · rw [show G u = fun c => (F (fun c => ⟨u c, hu c⟩) c : ℝ) from hGF fun c => ⟨u c, hu c⟩]
    exact (F _ c).2
  · rw [Function.comp_apply, hGF, hGF']
    rfl

/-- Analytic extensions of two maps inverse to one another have inverse derivatives. -/
theorem IsPositiveAnalytic.injective_fderiv [Fintype σ] [Fintype τ]
    {F : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}}
    {F' : (τ → {r : ℝ // 0 < r}) → σ → {r : ℝ // 0 < r}} (h : Function.LeftInverse F' F)
    (hF : IsPositiveAnalytic F) (hF' : IsPositiveAnalytic F') :
    ∃ L : (σ → ℝ) →L[ℝ] τ → ℝ, Function.Injective L := by
  obtain ⟨G, hG, hGF⟩ := hF
  obtain ⟨G', hG', hGF'⟩ := hF'
  have h1 : (fun _ => (1 : ℝ)) ∈ {u : σ → ℝ | ∀ c, 0 < u c} := fun _ => one_pos
  have hd := (hG _ h1).differentiableAt.hasFDerivAt
  have hd' : DifferentiableAt ℝ G' (G fun _ => 1) := by
    refine (hG' _ fun c => ?_).differentiableAt
    rw [show G (fun _ => 1) = fun c => (F (fun _ => ⟨1, one_pos⟩) c : ℝ) from
      hGF fun _ => ⟨1, one_pos⟩]
    exact (F _ c).2
  have heq : G' ∘ G =ᶠ[𝓝 fun _ => (1 : ℝ)] id := by
    filter_upwards [(isOpen_set_pi Set.finite_univ fun c _ => isOpen_Ioi).mem_nhds
      (show (fun _ => (1 : ℝ)) ∈ (Set.univ : Set σ).pi fun _ => Set.Ioi 0 from
        fun _ _ => Set.mem_Ioi.2 one_pos)] with u hu
    have hF := hGF fun c => ⟨u c, hu c (Set.mem_univ c)⟩
    have hF' := hGF' (F fun c => ⟨u c, hu c (Set.mem_univ c)⟩)
    rw [h] at hF'
    rw [Function.comp_apply, show G u = _ from hF, hF']
    rfl
  have hid := ((hd'.hasFDerivAt.comp _ hd).congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id _)
  exact ⟨_, Function.HasLeftInverse.injective
    ⟨_, fun v => DFunLike.congr_fun hid v⟩⟩

namespace IsPositiveAnalyticDiffeomorphism

variable {F : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}}

/-- **The two orthants have the same dimension.** -/
theorem natCard_eq (h : IsPositiveAnalyticDiffeomorphism F) : Nat.card σ = Nat.card τ := by
  obtain ⟨_, _, F', hl, hr, hF, hF'⟩ := h
  obtain ⟨L, hL⟩ := hF.injective_fderiv hl hF'
  obtain ⟨L', hL'⟩ := hF'.injective_fderiv hr hF
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hL
  have h2 := LinearMap.finrank_le_finrank_of_injective (f := L'.toLinearMap) hL'
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h1 h2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- The inverse of a diffeomorphism is a diffeomorphism. -/
theorem symm (h : IsPositiveAnalyticDiffeomorphism F)
    {F' : (τ → {r : ℝ // 0 < r}) → σ → {r : ℝ // 0 < r}} (hl : Function.LeftInverse F' F) :
    IsPositiveAnalyticDiffeomorphism F' := by
  obtain ⟨i, j, F₀, hl₀, hr₀, hF, hF₀⟩ := h
  obtain rfl : F' = F₀ := hl.eq_rightInverse hr₀
  exact ⟨j, i, F, hr₀, hl₀, hF₀, hF⟩

/-- A composite of two diffeomorphisms is a diffeomorphism. -/
theorem comp {F₂ : (τ → {r : ℝ // 0 < r}) → ν → {r : ℝ // 0 < r}}
    (h₂ : IsPositiveAnalyticDiffeomorphism F₂) (h : IsPositiveAnalyticDiffeomorphism F) :
    IsPositiveAnalyticDiffeomorphism (F₂ ∘ F) := by
  obtain ⟨_, j, F', hl, hr, hF, hF'⟩ := h
  obtain ⟨j', _, F₂', hl₂, hr₂, hF₂, hF₂'⟩ := h₂
  obtain rfl : j' = j := Subsingleton.elim _ _
  exact ⟨inferInstance, inferInstance, F' ∘ F₂', hl₂.comp hl, hr₂.comp hr, hF₂.comp hF,
    hF'.comp hF₂'⟩

end IsPositiveAnalyticDiffeomorphism

end Teichmuller
