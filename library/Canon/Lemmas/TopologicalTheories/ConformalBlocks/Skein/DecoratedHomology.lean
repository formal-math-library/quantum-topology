/-
The decorated surface of a marked surface, in the first homology.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.RealLagrangianHomology

/-!
# The decorated surface of a marked surface, in homology

The sources give a marked surface a Lagrangian subgroup of its first integral homology and a
decorated surface a Lagrangian subspace of its first real homology.  The library carries the
Poincaré duals of both.

## Main results

* `FarTopology.ConformalBlocks.SurfaceDecoration.map_lagrangian_decorate`
-/

open AlgebraicTopology BordismB Checks Set SingularHomology

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.SurfaceDecoration

variable {C : Type u} {S : MarkedSurface}

/-- **The decorated surface of a marked surface has the real span of its Lagrangian subgroup**: if
`Λ` is the Lagrangian subgroup of the first integral homology of the marked surface, the subspace of
the first real homology which Poincaré duality makes of the one of the decorated surface is spanned
by the real classes of `Λ`. -/
theorem map_lagrangian_decorate (δ : SurfaceDecoration S) (col : S.points → C)
    (kept : Set S.points)
    {D : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.surface.carrier}
    (hD : IsDuality S.surface D) {Λ : Set (integralH1 S.surface.carrier)}
    (hΛ : ∀ y, y ∈ Λ ↔ ∃ b ∈ S.lagrangian,
      @ClosedOrientedManifold.IsPoincareDual 1 1 S.surface b y) :
    (δ.decorate col kept).lagrangian.map D.toLinearMap =
      Submodule.span ℝ (integralH1.toReal '' Λ) := by
  show (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian)).map D.toLinearMap = _
  rw [Submodule.map_span]
  refine congrArg _ (Set.ext fun v => ?_)
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨y, h⟩ := ClosedOrientedManifold.exists_isPoincareDual (q := 1) (p := 1) S.surface b
    exact ⟨_, (hΛ _).2 ⟨b, hb, h⟩, (hD.apply_intClassMap h).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b, hb, h⟩ := (hΛ y).1 hy
    exact ⟨_, ⟨b, hb, rfl⟩, hD.apply_intClassMap h⟩

end FarTopology.ConformalBlocks.SurfaceDecoration
