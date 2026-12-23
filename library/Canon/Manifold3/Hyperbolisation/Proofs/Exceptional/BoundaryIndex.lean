/-
Pieces with a boundary group of finite index.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.TorusDecomposition.Proofs.IndexTwo
import Canon.Manifold3.TorusDecomposition.Proofs.Slope

/-!
# The boundary groups of a piece that is virtually boundary

A toral piece with a boundary group of finite index is the product of the torus with the interval,
or its boundary is connected with a group of index two at each point.

* `NormalSurfaces.TorusUniqueness.IsVirtuallyBoundary.product_or_index_eq_two`.

This file contains auxiliary lemmas only.
-/

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- **A piece that is virtually boundary is the product of the torus with the interval or has a
connected boundary whose group has index two.** -/
theorem IsVirtuallyBoundary.product_or_index_eq_two (hX : IsToralPiece X)
    (h : IsVirtuallyBoundary X) :
    Nonempty (X ≃ₜ (Circle × Circle) × I) ∨
      IsConnected (Canon.manifoldBoundary 3 X) ∧
        ∀ a, (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Canon.manifoldBoundary 3 X, X)) a).range.index = 2 := by
  refine (h.product_or_connected hX).symm.imp_right fun hconn => ⟨hconn, ?_⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := hX.isOrientableManifold.1
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set Bd := Canon.manifoldBoundary 3 X
  let ι : C(Bd, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have : ConnectedSpace Bd := isConnected_iff_connectedSpace.1 hconn
  have : LocallyPathConnectedSpace Bd :=
    (hM.isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : PathConnectedSpace Bd := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hsph : IsEmpty (Bd ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    obtain ⟨x, hx⟩ := hX.boundary_nonempty
    obtain ⟨e⟩ := hX.nonempty_torus x hx
    refine ⟨fun s => Canon.isEmpty_sphere_homeomorph_torus.false
      (((Homeomorph.setCongr
        (hconn.isPreconnected.connectedComponentIn hx).symm).trans e).symm.trans s)⟩
  intro a
  obtain ⟨b, hb⟩ := h
  have hfin : (FundamentalGroup.map ι a).range.FiniteIndex := by
    let l : Path b a := PathConnectedSpace.somePath b a
    have hr : (FundamentalGroup.map ι a).range = (FundamentalGroup.map ι b).range.map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (l.map ι.continuous)).toMonoidHom := by
      ext g
      simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨v, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath l).surjective u
        exact ⟨_, ⟨v, rfl⟩, (FundamentalGroup.map_fundamentalGroupMulEquivOfPath ι l v).symm⟩
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨_, FundamentalGroup.map_fundamentalGroupMulEquivOfPath ι l v⟩
    refine ⟨?_⟩
    rw [hr]
    let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath (l.map ι.continuous)
    rw [show ((FundamentalGroup.map ι b).range.map Φ.toMonoidHom).index = _ from
      Subgroup.index_map_equiv _ Φ]
    exact Subgroup.FiniteIndex.index_ne_zero (H := (FundamentalGroup.map ι b).range)
  refine TorusFamily.index_eq_two_of_finiteIndex hM
    (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
      hX.boundary_nonempty) (ι := ι) IsEmbedding.subtypeVal Subtype.range_val
    (hX.isPi1Injective a) fun htop => ?_
  exact hM.not_bijective_map_of_connected_boundary (ι := ι) IsEmbedding.subtypeVal
    Subtype.range_val hsph a ⟨hX.isPi1Injective a, MonoidHom.range_eq_top.1 htop⟩

end NormalSurfaces.TorusUniqueness
