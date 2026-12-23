import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Core
import Canon.Lemmas.Links3.Proofs.Manifold3.GeometricallyAtoroidal
import Canon.Published3.Manifold3.CyclicSlope

/-!
# The bound for the distance of cyclic slopes

The proof of the cyclic surgery theorem states its conclusion for the slopes of one torus, and the
case of atoroidal manifolds, in terms of fillings with cyclic fundamental groups. Both are
statements on the official cyclic slopes.

## Main results

* `Published3.Links.CyclicSlopeBound.boundsCyclicSlopes_iff`: the conclusion for one torus.
* `Published3.Links.CyclicSlopeBound.atoroidalBound_iff`: the atoroidal case.
-/

open Manifold3 Manifold3.CyclicSurgery Set
open scoped Manifold ContDiff

namespace Published3.Links.CyclicSlopeBound

/-- **The conclusion for one torus**: two cyclic slopes are at distance at most one, unless the
space has a Seifert fibration. -/
theorem boundsCyclicSlopes_iff (X : Type) [TopologicalSpace X] (τ : C(Circle × Circle, X)) :
    BoundsCyclicSlopes X τ ↔ ∀ r₁ r₂ : ℤ × ℤ, IsCoprime r₁.1 r₁.2 → IsCoprime r₂.1 r₂.2 →
      IsCyclicSlope (range τ) (fun u => τ (u ^ r₁.1, u ^ r₁.2)) →
      IsCyclicSlope (range τ) (fun u => τ (u ^ r₂.1, u ^ r₂.2)) →
      slopeDistance r₁ r₂ ≤ 1 ∨ Nonempty (SeifertFibration X) := by
  constructor
  · rintro h r₁ r₂ h₁ h₂ ⟨W₁, _, x₁, hW₁, hx₁⟩ ⟨W₂, _, x₂, hW₂, hx₂⟩
    exact h r₁ r₂ h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ x₂ hx₁ hx₂
  · intro h r₁ r₂ h₁ h₂ W₁ W₂ _ _ hW₁ hW₂ x₁ x₂ hx₁ hx₂
    exact h r₁ r₂ h₁ h₂ ⟨W₁, _, x₁, hW₁, hx₁⟩ ⟨W₂, _, x₂, hW₂, hx₂⟩

/-- **The atoroidal case**: on a compact, orientable, irreducible and geometrically atoroidal
3-manifold that is bounded by one torus and is not Seifert fibred, two cyclic slopes are at distance
at most one. -/
theorem atoroidalBound_iff : AtoroidalBound ↔
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M],
      Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M → IsEmpty (SeifertFibration M) →
      IsGeometricallyAtoroidal M → ∀ (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ),
        IsCoprime r₁.1 r₁.2 → IsCoprime r₂.1 r₂.2 →
        IsCyclicSlope (range (T.torus 0)) (T.curve 0 r₁.1 r₁.2) →
        IsCyclicSlope (range (T.torus 0)) (T.curve 0 r₂.1 r₂.2) → slopeDistance r₁ r₂ ≤ 1 := by
  simp only [AtoroidalBound, boundsCyclicSlopes_iff]
  refine forall_congr' fun M => forall₃_congr fun _ _ _ => forall₄_congr fun _ _ _ _ =>
    forall₃_congr fun _ _ hS => ?_
  rw [GeometricallyAtoroidal.isGeomAtoroidal_iff
    (TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩)]
  simp only [not_nonempty_iff.2 hS, or_false]
  rfl

end Published3.Links.CyclicSlopeBound
