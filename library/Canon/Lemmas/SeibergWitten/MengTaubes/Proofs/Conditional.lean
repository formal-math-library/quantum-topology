/-
The Meng-Taubes formula for a homology S¹ × S² from the glued counts.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.SeibergWitten.MengTaubes.GluedCount
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.ClassExists

/-!
# The formula from the glued counts

The statement for a homology `S¹ × S²` with a normalised Alexander polynomial is reduced to one
input for each such polynomial: a count in the positive chamber for each structure, given by its
coefficients.

## Main results

* `SeibergWitten.MengTaubes.formula_of_stretched`: the reduction.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial
open AlgebraicTopology CategoryTheory Set Module

noncomputable section

namespace SeibergWitten.MengTaubes

/-- **The formula from one count for each structure.**  If for every normalised Alexander
polynomial `Δ` there is a sign `ε` such that every structure of class `j t` has, in the positive
chamber of `t`, a datum with count `ε ∑ i a_{i-j}`, then the formula holds. -/
theorem formula_of_stretched
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    (hex : ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ)
    (hdata : ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ →
      ∃ ε : ℤˣ, ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
        IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
        HasStretchedCount o S t (ε * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j))) :
    (∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ → ∃ ε : ℤˣ, ∀ d : ℕ, 0 < d →
      (∃ S : SmoothEulerStructure (𝓡∂ 3) M,
        IsHalfChernClass o S (QuotientAddGroup.mk (d • t))) ∧
      ∀ S : SmoothEulerStructure (𝓡∂ 3) M, IsHalfChernClass o S (QuotientAddGroup.mk (d • t)) →
        ∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
        (∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) →
          SmoothEulerStructure.mk u hu = S → 2 ≤ k →
          η ∈ smallPerturbations he u k → IsSuitable he u k η →
          IsMonopoleCount he u η (ε * ∑ᶠ j : ℕ, (j : ℤ) * Δ.coeff ((d : ℤ) + j))) ∧
        ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
          SmoothEulerStructure.mk u hu = S ∧ 2 ≤ k ∧
          η ∈ smallPerturbations he u k ∧ IsSuitable he u k η := by
  refine ⟨hex, fun Δ hΔ => ?_⟩
  obtain ⟨ε, hε⟩ := hdata Δ hΔ
  exact ⟨ε, exists_count_eq_sum_alexander_coeff o t ht ht'
    (fun d _ => exists_isHalfChernClass o _) Δ ε (count_of_stretched o t ht ht' Δ ε hε)⟩

end SeibergWitten.MengTaubes
