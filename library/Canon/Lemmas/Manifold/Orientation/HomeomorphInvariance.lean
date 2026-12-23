/-
Orientability of closed smooth manifolds is a property of the homeomorphism type.
-/
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Manifold.SmallOrientedModel

/-!
# Orientability is invariant under homeomorphisms

* `Manifold.IsOrientableB.of_homeomorph`: a smooth manifold homeomorphic to a compact orientable
  one of the same positive dimension is orientable, in any universe.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A smooth manifold homeomorphic to a compact orientable one is orientable. -/
theorem IsOrientableB.of_homeomorph {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (hor : IsOrientableB (𝓡 n) M)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] (e : M ≃ₜ N) : IsOrientableB (𝓡 n) N := by
  obtain ⟨o⟩ := hor
  obtain ⟨M₀, tM, cs, hm, o₀, Φ, -⟩ := exists_type_zero_diffeomorph o
  have : T2Space M₀ := Φ.toHomeomorph.symm.t2Space
  have hm1 : IsManifold (𝓡 n) 1 M₀ := IsManifold.of_le (n := ∞) (by simp)
  let h₀ : M₀ ≃ₜ N := Φ.toHomeomorph.trans e
  let cs' : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀ := h₀.chartedSpacePullback
  have hm' : IsManifold (𝓡 n) ∞ M₀ := h₀.isManifold_pullback (𝓡 n) ∞
  have hm1' : IsManifold (𝓡 n) 1 M₀ := IsManifold.of_le (n := ∞) (by simp)
  have hor₀ : IsOrientableB (𝓡 n) M₀ :=
    @Manifold.isOrientable_of_isOrientable M₀ _ _ (EuclideanSpace ℝ (Fin n)) _ _ _
      (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) cs hm1 (EuclideanSpace ℝ (Fin n)) _ _ _
      (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) cs' hm1' (by simpa using NeZero.ne n) rfl ⟨o₀⟩
  exact hor₀.of_diffeomorph (by simp) (h₀.diffeomorphPullback (𝓡 n) ∞)

end Manifold
