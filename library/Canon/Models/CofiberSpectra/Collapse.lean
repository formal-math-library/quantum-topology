import Canon.Lemmas.AlgebraicTopology.MappingConeWeakHausdorff
import Canon.Models.CofiberSpectra.Claims

namespace SuspensionCarrierCGWH

open Topology unitInterval

universe u

/-- The level statement with its cone clause split off: it holds as soon as the mapping cone of
every map between compactly generated weak Hausdorff spaces is weak Hausdorff. -/
theorem levelCGWH_of_mappingCone_wh
    (hcone : ∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
      [CompactlyGeneratedSpace A] [CompactlyGeneratedSpace B] [WeakHausdorffSpace.{u} A]
      [WeakHausdorffSpace.{u} B] (f : C(A, B)) (a₀ : A),
      WeakHausdorffSpace.{u} (ContinuousMap.ReducedCone f a₀)) :
    CofiberSpectra.LevelCGWHStatement.{u} := by
  intro A B _ _ _ _ _ _ f a₀
  exact ⟨suspCarrier_cgwh a₀,
    CompactlyGeneratedCarriers.compactlyGeneratedSpace_mappingCone f a₀, hcone A B f a₀⟩

end SuspensionCarrierCGWH
