/-
Marked surfaces as open and closed parts of others.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.DualLoop

/-!
# Parts of marked surfaces

A marked surface is a part of another when it is embedded in it as an open and closed piece,
with its marked points, its rays and, through dual loops, its Lagrangian subgroup.  The two
summands of a disjoint union are parts of it.

## Main definitions and results

* `FarTopology.ConformalBlocks.IsPiece`: open and closed parts of marked surfaces.
* `FarTopology.ConformalBlocks.isPiece_inl`, `FarTopology.ConformalBlocks.isPiece_inr`: the
  summands of a disjoint union.
-/

open Set Filter Topology BordismB AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The map `ι`, with the map `e` of marked points, exhibits `A` as an open and closed part of
`W`: it is a smooth open and closed embedding with the identity as differential, matches the
marked points in its range and their rays, and a loop dual to a class of the Lagrangian subgroup
of `A` is dual to one of that of `W`. -/
structure IsPiece {A W : MarkedSurface} (ι : A.surface.carrier → W.surface.carrier)
    (e : A.points → W.points) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding ι
  /-- Its range is closed. -/
  isClosed_range : IsClosed (range ι)
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 2) (𝓡 2) ∞ ι
  /-- A function and its restriction have the same differentials. -/
  mfderiv_comp : ∀ (f : W.surface.carrier → ℂ) x,
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (f ∘ ι) x = mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f (ι x)
  /-- A path and its image have the same velocities. -/
  mfderiv_path : ∀ (γ : ℝ → A.surface.carrier) t,
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (ι ∘ γ) t = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t
  /-- A function preserves the orientation exactly when its restriction does. -/
  preservesAt_comp : ∀ (f : W.surface.carrier → ℂ) x,
    A.surface.orientation.PreservesAt planeOrientation (f ∘ ι) x ↔
      W.surface.orientation.PreservesAt planeOrientation f (ι x)
  /-- The marked points go to marked points. -/
  coe_point : ∀ a, (e a : W.surface.carrier) = ι a
  /-- Every marked point in the range comes from one of the part. -/
  exists_point : ∀ p : W.points, (p : W.surface.carrier) ∈ range ι → ∃ a, e a = p
  /-- The rays are the same. -/
  ray_eq : ∀ a, (W.ray (e a) : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) = A.ray a
  /-- Dual loops of the Lagrangian subgroup stay dual loops of one. -/
  exists_dualLoop : ∀ a ∈ A.lagrangian, ∀ γ, IsDualLoop A.surface a γ →
    ∃ a' ∈ W.lagrangian, IsDualLoop W.surface a' (ι ∘ γ)

/-- The first summand is a part of a disjoint union. -/
theorem isPiece_inl (S T : MarkedSurface) :
    IsPiece (A := S) (W := S.union T) Sum.inl (MarkedSurface.sumInl S T) where
  isOpenEmbedding := IsOpenEmbedding.inl
  isClosed_range := isClosed_range_inl
  contMDiff := ContMDiff.inl
  mfderiv_comp f x := Manifold.mfderiv_comp_inl f x
  mfderiv_path γ t := Manifold.mfderiv_inl_comp γ t
  preservesAt_comp f x := Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ f x
  coe_point _ := rfl
  exists_point := by
    rintro ⟨_, h⟩ ⟨x, rfl⟩
    exact ⟨⟨x, Finset.inl_mem_disjSum.1 h⟩, rfl⟩
  ray_eq _ := rfl
  exists_dualLoop a ha γ hγ := by
    obtain ⟨c, hc₁, hc₂, hc⟩ := hγ.exists_inl (N := T.surface)
    refine ⟨c, ⟨?_, ?_⟩, hc⟩
    · exact Submodule.mem_comap.2 (hc₁.symm ▸ ha)
    · exact Submodule.mem_comap.2 (hc₂.symm ▸ zero_mem _)

/-- The second summand is a part of a disjoint union. -/
theorem isPiece_inr (S T : MarkedSurface) :
    IsPiece (A := T) (W := S.union T) Sum.inr (MarkedSurface.sumInr S T) where
  isOpenEmbedding := IsOpenEmbedding.inr
  isClosed_range := isClosed_range_inr
  contMDiff := ContMDiff.inr
  mfderiv_comp f x := Manifold.mfderiv_comp_inr f x
  mfderiv_path γ t := Manifold.mfderiv_inr_comp γ t
  preservesAt_comp f x := Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ f x
  coe_point _ := rfl
  exists_point := by
    rintro ⟨_, h⟩ ⟨x, rfl⟩
    exact ⟨⟨x, Finset.inr_mem_disjSum.1 h⟩, rfl⟩
  ray_eq _ := rfl
  exists_dualLoop a ha γ hγ := by
    obtain ⟨c, hc₁, hc₂, hc⟩ := hγ.exists_inr (M := S.surface)
    refine ⟨c, ⟨?_, ?_⟩, hc⟩
    · exact Submodule.mem_comap.2 (hc₁.symm ▸ zero_mem _)
    · exact Submodule.mem_comap.2 (hc₂.symm ▸ ha)

end FarTopology.ConformalBlocks

end
