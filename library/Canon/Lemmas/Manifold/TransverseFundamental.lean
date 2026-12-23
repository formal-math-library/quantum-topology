/-
Fundamental chains of manifolds with boundary in general position.
-/
import Canon.Lemmas.Manifold.TransverseInterior

/-!
# Fundamental chains in general position

Let a map of an oriented manifold with boundary be transverse to a submanifold at interior points.
Then the manifold has a fundamental chain, with a given boundary, whose simplices are transverse to
the submanifold unless they lie near the boundary.

## Main results

* `Manifold.IsFundamentalChain.exists_transverse`.
-/

open AlgebraicTopology Function Set
open scoped ContDiff

noncomputable section

namespace Manifold

variable {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1 + 1)) W]
  [IsManifold (𝓡 (d + 1)) ∞ N] [IsManifold (𝓡∂ (d + 1 + 1)) ∞ W] [T2Space W] [SigmaCompactSpace W]
  {oN : Orientation (𝓡 (d + 1)) N} {oW : Orientation (𝓡∂ (d + 1 + 1)) W} {j : C(N, W)}
  {m : LocallyConstant W ℤ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F HM M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [SecondCountableTopology M]

/-- **Fundamental chains in general position.** Let the smooth map `Φ` of an oriented manifold with
boundary be transverse to `i` at interior points.  Every fundamental chain `y` of the boundary is
the boundary of a fundamental chain which is the sum of a chain in a given neighbourhood `O` of the
boundary and of a chain off the boundary whose simplices are transverse to `i`, after `Φ`, on all
their faces if they meet `i`. -/
theorem IsFundamentalChain.exists_transverse {y : locallyFiniteChains N (d + 1)}
    (hy : IsFundamentalChain oN (m ∘ j) y) (hj : ContMDiff (𝓡 (d + 1)) (𝓡∂ (d + 1 + 1)) ∞ j)
    (hbd : oN.IsBoundary j oW) (hjp : IsProperMap j) {Φ : W → X}
    (hΦ : ContMDiff (𝓡∂ (d + 1 + 1)) 𝓘(ℝ, E) ∞ Φ) {i : M → X} (hi : ContMDiff IM 𝓘(ℝ, E) ∞ i)
    (hΦi : ∀ x ∉ range j, ∀ m, Φ x = i m →
      Surjective (sumDeriv (𝓡∂ (d + 1 + 1)) IM 𝓘(ℝ, E) Φ i x m)) (hiL : IsClosed (range i))
    {O : Set W} (hO : IsOpen O) (hjO : range j ⊆ O) :
    ∃ c₁ ∈ locallyFiniteChainsIn O (d + 2), ∃ c₂ ∈ locallyFiniteChainsIn (range j)ᶜ (d + 2),
      IsFundamentalChain oW m (c₁ + c₂) ∧
      locallyFiniteBoundary (d + 1) (c₁ + c₂) = locallyFinitePush (d + 1) hjp y ∧
      ∀ s, c₂.1 s ≠ 0 → SimplexMeets s (Φ ⁻¹' range i) →
        IsTransverseSimplex E IM i (Φ ∘ SingularSimplex.toMap s) := by
  have hjW := hbd.2.2.1
  obtain ⟨c, hc, hcy⟩ := exists_isFundamentalChain_boundary_eq hj hbd hjp m hy
  obtain ⟨c₁, h₁, c₂, h₂, D, hD, hc₂⟩ := exists_transverse_add_add_boundary (k := d) hΦ hi
    (fun x hx => hΦi x (hjW ▸ (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx))
    hiL hO (hjW ▸ hjO) hc.1
  have h : c₁ + c₂ = c + locallyFiniteBoundary (d + 1 + 1) (-D) + 0 := by
    rw [hD, map_neg, add_zero, add_neg_cancel_right]
  refine ⟨c₁, h₁, c₂, hjW ▸ h₂, h ▸ hc.add_boundary_add (-D) (zero_mem _), ?_, hc₂⟩
  rw [h, add_zero, map_add, locallyFiniteBoundary_boundary, add_zero, hcy]

end Manifold
