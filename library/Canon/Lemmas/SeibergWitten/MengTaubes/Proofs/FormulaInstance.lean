/-
The Meng-Taubes formula from the monopole counts on data.
-/
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.FormulaFromCounts
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.Instance
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.ReadFromCounts

/-!
# The Alexander polynomial from the counts on data

The counts on a homology `S¹ × S²` are read from the Alexander polynomial, by the braid
system of the monopole counts on data.

## Main results

* `SeibergWitten.MengTaubes.formula_of_data`: the theorem.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial algebraMap Topology
open AlgebraicTopology Set Metric Module GroupRing Knot SingularHomology Filter AddMonoidAlgebra
open Braid Braid.BraidGroup Kirby.CrossingCircle

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold Cylinder

open OnData

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

/-- **The formula of Meng and Taubes from the rules of the monopoles on data.** -/
theorem formula_of_data
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0) :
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
  obtain ⟨B, hB, hunknot, hexterior, hglue, hpants, hinv⟩ :=
    exists_braidSystem
  have hb₀ := exists_cableBands B hglue hpants hinv hexterior
  have hK : comparison.Restricts :=
    Comparison.ofDegree_restricts_of_exists_data exists_data exists_fillSign
  have hrule := hasClosedSignRule_chosenSign
  exact formula_of_counts hK _ B hB hunknot hb₀ M o t ht ht' fun P hP Φ hΦ c hc d hd =>
    exists_sign_hasStretchedCount_level exists_data hrule ht ht' hP hΦ c hc d hd

end SeibergWitten.MengTaubes

end
