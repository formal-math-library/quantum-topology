/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.ArcVariable
import Canon.MarkedSurface.BandGraph.CurveElement

/-!
# The elements of the arcs of an unpunctured surface

By the expansion theorem the element of an arc is the cluster variable of the arc, and that of a
loop is its loop element.

## Main results

* `MarkedSurface.isCurveElement_inl`: the element of an arc is its cluster variable.
* `MarkedSurface.curveElement_spec`: both together.
-/

open Set Function Cluster ClusterAlgebra
open scoped Manifold ContDiff Classical

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- **The element of an arc is its cluster variable.** -/
theorem isCurveElement_inl (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}
    (hφ : IsClusterArcCorrespondence T S₀ φ) (z : {z : F // z ∈ S₀.clusterVariables}) :
    IsCurveElement R S₀ (Sum.inl (φ z).arc) z.1 := by
  obtain ⟨V, hV, hT, hsum⟩ := exists_arcElement hS R hB₀
  simp only [arcWeight_eq hbd R, arcCoefficient_eq hbd R] at hT hsum
  have hz := (hV φ hφ).1 z (TaggedArc.notched_eq_empty_of_boundary hbd _)
  refine ⟨hbd, ?_⟩
  by_cases hγ : (φ z).arc ∈ range T
  · obtain ⟨i, hi⟩ := hγ
    exact Or.inl ⟨i, hi, by rw [hz, ← hi, hT]⟩
  · obtain ⟨d, q, hq⟩ := exists_isCrossingSequence (R := R) hγ
    obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching (hq.one_le hγ)
    choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
      (q.existsUnique_isHeightSet hmin hQ).exists
    obtain ⟨s, hs, -, e⟩ := hsum _ hγ d q hq Pmin hmin J hJ
    exact Or.inr ⟨hγ, d, q, Pmin, J, s, hq, hmin, hJ, hs, hz ▸ e⟩

/-- **The elements of arcs and loops**: that of an arc is its cluster variable, that of a loop
its loop element. -/
theorem curveElement_spec (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hT : Injective T) (hTri : IsIdealTriangulation (range T)) (R : Realisation o T)
    (hB₀ : S₀.B = R.matrix) :
    (∀ φ, IsClusterArcCorrespondence T S₀ φ →
        ∀ z, curveElement hS hbd hT hTri R hB₀ (Sum.inl (φ z).arc) = z.1) ∧
      ∀ ℓ, ∃ ζ, ℓ.IsParametrisation ζ ∧
        IsLoopElement R S₀ ζ 0 (curveElement hS hbd hT hTri R hB₀ (Sum.inr ℓ)) := by
  have h := fun c => (existsUnique_isCurveElement hS hbd hT hTri R hB₀ c).exists.choose_spec
  exact ⟨fun φ hφ z => (existsUnique_isCurveElement hS hbd hT hTri R hB₀ _).unique (h _)
    (isCurveElement_inl hS hbd R hB₀ hφ z), fun ℓ => (h (Sum.inr ℓ)).2⟩

end MarkedSurface

end
