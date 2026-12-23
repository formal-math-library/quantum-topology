/-
A ribbon graph in a closed connected manifold has one surgery invariant.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.Invariance

/-!
# Existence and uniqueness of the invariant of a ribbon graph

For a modular category the surgery formula gives every ribbon graph in a closed connected oriented
3-manifold one value, whatever the surgery presentation.

## Main results

* `ReshetikhinTuraev.existsUnique_isGraphInvariant`: there is exactly one value.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe v

namespace ReshetikhinTuraev

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Existence and uniqueness of the invariant**: for a modular category and a square root of its
dimension, a ribbon graph in a closed connected oriented manifold has exactly one invariant. -/
theorem existsUnique_isGraphInvariant (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (T : RibbonGraphB.InManifold C o) (n : ℤ) :
    ∃! z, IsGraphInvariant k θ D T n z := by
  obtain ⟨z, hz⟩ := DefectTQFT.RT.exists_isGraphInvariant hθ hD T
  refine ⟨_, SkeinStructure.IsGraphInvariant.iff_weightless.2 ⟨z, hz, rfl⟩, fun w hw => ?_⟩
  obtain ⟨w₀, hw₀, rfl⟩ := SkeinStructure.IsGraphInvariant.iff_weightless.1 hw
  exact congrArg _ (DefectTQFT.RT.eq_of_isPairDiffeomorphism hθ
    (f := Diffeomorph.refl (𝓡 3) M ∞) ⟨fun p => o.preservesAt_id p, T.carries_id⟩ hw₀ hz)

end ReshetikhinTuraev

end
