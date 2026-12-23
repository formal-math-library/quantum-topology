/-
Spheres separate when the fundamental group is finite.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Lemmas.Riemannian.Elliptisation.InfiniteGroup

/-!
# Spheres separate when the fundamental group is finite

A bicollared sphere in a closed three-manifold with finite fundamental group separates.

* `Manifold3.not_isPreconnected_compl_of_finite`: finite fundamental group makes spheres separate.
-/

open Set Topology Metric

namespace Manifold3

/-- In a connected three-manifold with finite fundamental group every bicollared sphere
separates. -/
theorem not_isPreconnected_compl_of_finite {P : Type*} [TopologicalSpace P] [T2Space P]
    [ConnectedSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → P} (hc : IsOpenEmbedding c) (x : P)
    (hx : Finite (FundamentalGroup P x)) : ¬ IsPreconnected (range fun v => c (v, 0))ᶜ := by
  intro hpre
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) P
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hopen : IsOpen (range fun v => c (v, 0))ᶜ :=
    (KneserMilnor.isCompact_range_middle hc.continuous).isClosed.isOpen_compl
  have hmem : ∀ t : ℝ, t ≠ 0 → c (v, t) ∈ (range fun v => c (v, 0))ᶜ := fun t ht =>
    KneserMilnor.bicollar_notMem_middle hc.injective ht
  have hpc : IsPathConnected (range fun v => c (v, 0))ᶜ :=
    hopen.isConnected_iff_isPathConnected.1 ⟨⟨_, hmem 1 one_ne_zero⟩, hpre⟩
  have hrange : c '' univ ×ˢ {(0 : ℝ)} = range fun v => c (v, 0) := by
    rw [Set.prod_singleton, image_image, image_univ]
  have hinf := FundamentalGroup.infinite_of_nonseparating_collar hc (s := v) (by
    rw [hrange]
    exact hpc.joinedIn _ (hmem 1 one_ne_zero) _ (hmem (-1) (by norm_num)))
  have := Finite.of_injective _
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (c (v, -1)) x).injective
  exact not_finite (FundamentalGroup P (c (v, -1)))

end Manifold3
