/-
The boundary conditions of the primitive of a localised change of the propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PartsChart
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Existence
import Canon.Lemmas.StatementNotions.BVBFV.CovectorFunction
import Canon.Lemmas.StatementNotions.BVBFV.FirstPoint

/-!
# The conditions on the parts of a localised change

If adding `d (f θ)` to a propagator gives a propagator for every function `f` of the first point,
then `θ` itself satisfies the conditions on the parts of the boundary.

## Main results

* `StatementNotions.BVBFV.vanishesOnParts_of_localised`: **the conditions.**
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- A subspace of dimension above `m` has vectors independent of any `m` vectors. -/
theorem exists_mem_notMem_span {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {S : Submodule ℝ E} (hS : m < finrank ℝ S) (u : Fin m → E) :
    ∃ e ∈ S, e ∉ Submodule.span ℝ (range u) := by
  by_contra! h
  have h₁ := (Submodule.finrank_mono h).trans (finrank_range_le_card u)
  rw [Fintype.card_fin] at h₁
  omega

variable {m : ℕ} {P : PolarisedManifold (m + 1)}

/-- **The primitive of a change satisfies the conditions on the parts** if all localised changes
give propagators. -/
theorem vanishesOnParts_of_localised {W : ResidualSpace P} {θ : P.PairForm m}
    (hθ : IsSmoothOnTwoPoints P θ)
    (h : ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → ∃ U : ResidualSpace P,
      U.propagator = W.propagator + Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
        (fun x => f x.1 • θ x : P.PairForm m)) :
    VanishesOnParts P univ θ := by
  have hd : ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → VanishesOnParts P univ
      (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
        (fun x => f x.1 • θ x : P.PairForm m)) := fun f hf => by
    obtain ⟨U, hU⟩ := h f hf
    have hsub := (isAdmissible_propagator U).vanishes.sub (isAdmissible_propagator W).vanishes
    rwa [hU, add_sub_cancel_left] at hsub
  -- one pair of points, and a set `D` of pairs of tangent vectors there
  let E := EuclideanSpace ℝ (Fin (m + 1 + 1))
  have key : ∀ (x : P.M × P.M), x.1 ≠ x.2 → ∀ (D : Set (E × E)),
      (∀ u : Fin m → E, ∃ e ∈ D, e.1 ∉ Submodule.span ℝ (range u)) →
      (∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → ∀ v : Fin (m + 1) → E × E,
        (∀ i, v i ∈ D) → Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
          (fun x => f x.1 • θ x : P.PairForm m) x v = 0) →
      ∀ v : Fin m → E × E, (∀ i, v i ∈ D) → θ x v = 0 := by
    intro x hx D hD hf v hv
    refine eq_zero_of_sum_covector_smul (T := fun v : Fin m → E × E => θ x v) (p := Prod.fst) hD
      (fun φ v hv => ?_) hv
    obtain ⟨f, hfs, hfx, hφ⟩ := exists_contMDiff_mfderiv_eq (I := 𝓡∂ (m + 1 + 1)) x.1 φ
    have h0 := (extDeriv_fst_smul_apply hθ hfs hx v).symm.trans (hf f hfs v hv)
    rw [hfx, zero_mul, add_zero] at h0
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
    rw [smul_eq_mul, mul_assoc, ← hφ]
    rfl
  rw [vanishesOnParts_iff]
  refine ⟨fun z hz y hne _ v hv => ?_, fun z hz x hne _ v hv => ?_⟩
  · refine key _ hne {e | e.1 0 = 0} (fun u => ?_) (fun f hf v hv =>
      (vanishesOnParts_iff.1 (hd f hf)).1 z hz y hne (mem_univ _) v hv) v hv
    let π : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0 : E →L[ℝ] ℝ).toLinearMap
    have hS : m < finrank ℝ (LinearMap.ker π) := by
      have h₁ := LinearMap.finrank_range_add_finrank_ker π
      have h₂ := (Submodule.finrank_le (LinearMap.range π)).trans_eq (finrank_self ℝ)
      rw [finrank_euclideanSpace_fin] at h₁
      omega
    obtain ⟨e, he, hu⟩ := exists_mem_notMem_span hS u
    exact ⟨(e, 0), he, hu⟩
  · refine key (x, P.incl z) hne {e | e.2 0 = 0} (fun u => ?_) (fun f hf v hv =>
      (vanishesOnParts_iff.1 (hd f hf)).2 z hz x hne (mem_univ _) v hv) v hv
    have hS : m < finrank ℝ (⊤ : Submodule ℝ E) := by
      rw [finrank_top, finrank_euclideanSpace_fin]
      omega
    obtain ⟨e, -, hu⟩ := exists_mem_notMem_span hS u
    exact ⟨(e, 0), rfl, hu⟩

end StatementNotions.BVBFV
