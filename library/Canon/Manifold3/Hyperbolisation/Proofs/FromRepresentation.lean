/-
Hyperbolic structures from discrete faithful representations.
-/
import Canon.Bridge.Proofs.Hyperbolic.Endgame
import Canon.Bridge.Proofs.TorusTheorem.Homology.Groups
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Separation

/-!
# Hyperbolisation from discrete faithful representations

The group of a manifold as in the hyperbolisation theorem has no torsion, so a discrete group of
isometries isomorphic to it acts freely.  So a manifold with no boundary group of finite index is
hyperbolic once its group has a discrete faithful representation by orientation-preserving
isometries of hyperbolic 3-space.

## Main results

* `Manifold3.carriesFiniteVolumeStructure_of_discreteFaithful`
-/

open Set Function
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

noncomputable section

namespace Manifold3

/-- A discrete faithful representation by orientation-preserving isometries hyperbolises a
manifold as in the hyperbolisation theorem with no boundary group of finite index. -/
theorem carriesFiniteVolumeStructure_of_discreteFaithful {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (hnv : ¬ IsVirtuallyBoundary M)
    (ρ : FundamentalGroup M x →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (hρ : Injective ρ) (hρo : ρ.range ≤ Hyperbolic.orientationPreserving)
    (hfin : ∀ (p : Hyperbolic.UpperHalfSpace) (r : ℝ), {z | dist (ρ z p) p ≤ r}.Finite) :
    Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ := by
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  refine carriesFiniteVolumeStructure_of_representation hor hirr htori hne hinj x hperiph
    (fun a c γ γ' h => ?_) ρ hρ hρo (fun c r => ?_) ?_
  · obtain ⟨⟨l⟩, heq⟩ := NormalSurfaces.TorusUniqueness.joined_and_eq_of_peripheralSubgroupB_le hX
      hnv (TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1).boundary_eq_other
        γ γ' h
    exact ⟨(isPreconnected_range l.continuous).subset_connectedComponent l.source_mem_range
      l.target_mem_range, heq⟩
  · refine ((hfin c (r + r)).image ρ).subset ?_
    rintro _ ⟨⟨z, rfl⟩, q, ⟨p, hp, rfl⟩, hq⟩
    refine ⟨z, ?_, rfl⟩
    calc dist (ρ z c) c ≤ dist (ρ z c) (ρ z p) + dist (ρ z p) c := dist_triangle _ _ _
      _ ≤ r + r := add_le_add (by rw [IsometryEquiv.dist_eq, dist_comm]; exact hp) hq
  · rintro _ ⟨z, rfl⟩ q hq
    have hz : IsOfFinOrder z := finite_powers.1 ((hfin q 0).subset fun w hw => by
      obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hw
      have hk : (ρ z ^ k) q = q := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, IsometryEquiv.mul_apply, hq]
          exact ih (Submonoid.pow_mem _ (Submonoid.mem_powers z) k)
      show dist (ρ (z ^ k) q) q ≤ 0
      rw [map_pow, hk, dist_self])
    by_contra hne'
    exact TorusTheorem.not_isOfFinOrder hX (fun h => hne' (by rw [h, map_one])) hz

end Manifold3

end
