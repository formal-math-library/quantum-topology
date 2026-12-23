/-
The monopole homology of a surface in a three-manifold.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Proofs.Groups
import Canon.Lemmas.MonopoleFloer.Unique

/-!
# The monopole homology of a surface

The homology `HM(Y | R)` of a surface in a closed connected three-manifold exists and is unique.

## Main result

* `MonopoleFloer.exists_isCheckHomologySum_iff`
-/

open scoped ContDiff DirectSum Manifold Polynomial

namespace MonopoleFloer

open InstantonFloer.Admissible (FibreSurface)

/-- **The homology of a surface** of genus at least two in a closed connected three-manifold exists
and is unique up to isomorphism. -/
theorem exists_isCheckHomologySum_iff {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {R : FibreSurface (𝓡 3) Y}
    (hR : IsConnected R.carrier) (hg : 1 < R.genus) :
    ∃ V : ModuleCat.{0} ℤ, ∀ W, IsCheckHomologySum o R W ↔ Nonempty (W ≃ₗ[ℤ] V) := by
  choose A hA using fun s => (exists_isCheckHomology_isHatCohomology o s).1
  refine ⟨.of ℤ (⨁ s : spincStructures o R, A s), fun W => ⟨fun ⟨_, _, B, hB, ⟨f⟩⟩ => ?_,
    fun ⟨f⟩ => ⟨hR, hg, fun s => A s, fun s => hA s, ⟨f.symm⟩⟩⟩⟩
  have e (s : spincStructures o R) := (nonempty_linearEquiv_of_isCheckHomology (hB s) (hA s)).some
  exact ⟨f.symm.trans (DFinsupp.mapRange.linearEquiv fun s =>
    (e s).toAddEquiv.toIntLinearEquiv)⟩

end MonopoleFloer
