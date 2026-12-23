/-
The monopole homology of a sutured manifold.
-/
import Canon.InstantonFloer.Admissible.SuturedMonopole.Proofs.Closures

/-!
# The monopole homology of a sutured manifold

All closures of a balanced sutured manifold have the same monopole homology, so this is a group that
belongs to the sutured manifold.

## Main result

* `Sutured.SuturedManifold.exists_isMonopoleHomology_iff`
-/

open scoped Manifold ContDiff

namespace Sutured.SuturedManifold

open InstantonFloer.Admissible

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The monopole homology of a sutured manifold** is one group for all its closures. -/
theorem exists_isMonopoleHomology_iff (hγ : γ.IsBalanced) : ∃ V : ModuleCat.{0} ℤ,
    ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
      (C : γ.Closure oY), 2 ≤ C.genus → C.HasNonseparatingCurve →
        ∀ W : ModuleCat.{0} ℤ, C.IsMonopoleHomology W ↔ Nonempty (W ≃ₗ[ℤ] V) := by
  obtain ⟨⟨Z, _, _, _, _, _, oZ, D, -, hD, hD', -⟩, h⟩ := nonempty_linearEquiv_closures_proved γ hγ
  obtain ⟨V, hV⟩ := (h Z Z oZ oZ D D hD hD' hD hD').2.1
  refine ⟨V, fun {Y} _ _ _ _ _ oY C hC hC' W => ?_⟩
  obtain ⟨⟨W', hW'⟩, h⟩ := (h Y Z oY oZ C D hC hC' hD hD').2
  refine ⟨fun hW => h W V hW hV, fun ⟨e⟩ => ?_⟩
  obtain ⟨e'⟩ := h W' V hW' hV
  obtain ⟨h₁, h₂, A, hA, ⟨f⟩⟩ := hW'
  exact ⟨h₁, h₂, A, hA, ⟨f.trans (e'.trans e.symm)⟩⟩

end Sutured.SuturedManifold
