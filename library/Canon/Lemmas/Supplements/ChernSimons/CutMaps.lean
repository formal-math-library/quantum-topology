/-
Maps on the bundle over the boundary of a cut.
-/
import Canon.ChernSimons.Classical.Operations

/-!
# Maps on the bundle over the boundary of a cut

A map on the bundle over the boundary of a cut manifold is given by its three restrictions: to the
bundle over the old boundary and to the two copies of the bundle over the surface.

## Main results

* `Supplements.ChernSimons.eq_cutBoundary_iff`
-/

open ChernSimons
open scoped Manifold ContDiff

namespace Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)

/-- A map on the bundle over the boundary of a cut consists of three given maps if and only if they
are its restrictions. -/
theorem eq_cutBoundary_iff {α : Type*} {f : C.cut.boundary.bundle.E → α}
    {f₀ : W.boundary.bundle.E → α} {f₁ : S.bundle.E → α} {f₂ : S.reverse.bundle.E → α} :
    f = Sum.elim f₀ (Sum.elim f₁ f₂) ∘ (cutBoundary C).symm ↔
      f₀ = f ∘ C.old.map ∧ f₁ = f ∘ C.plus.map ∧ f₂ = f ∘ C.minus.map := by
  rw [Equiv.eq_comp_symm, eq_comm]
  exact ⟨fun h => ⟨funext fun p => congrFun h (.inl p), funext fun p => congrFun h (.inr (.inl p)),
    funext fun p => congrFun h (.inr (.inr p))⟩, fun ⟨h₀, h₁, h₂⟩ => funext fun
      | .inl p => congrFun h₀ p
      | .inr (.inl p) => congrFun h₁ p
      | .inr (.inr p) => congrFun h₂ p⟩

end Supplements.ChernSimons
