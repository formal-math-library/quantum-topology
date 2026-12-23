/-
The exceptional manifolds of the hyperbolisation theorem.
-/
import Canon.Lemmas.Topology.IBundleFundamentalGroup
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.KleinBase
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Separation
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.TwistedBundle
import Canon.Surface.Nonorientable

/-!
# The exceptional case of hyperbolisation

Let a manifold as in the hyperbolisation theorem have a boundary group of finite index.  Then it
is `T² × [0, 1]` or the twisted interval bundle over the Klein bottle.

* `Manifold3.product_or_kleinBundle_of_isVirtuallyBoundary`

This file contains auxiliary lemmas only.
-/

open Set Function Topology
open scoped unitInterval Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **The exceptional case.**  A manifold as in the hyperbolisation theorem with a boundary group
of finite index is the product of the torus with the interval or the twisted interval bundle over
the Klein bottle. -/
theorem product_or_kleinBundle_of_isVirtuallyBoundary (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (htori : HasToroidalBoundary M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (h : IsVirtuallyBoundary M) :
    Nonempty (M ≃ₜ (Circle × Circle) × I) ∨
      ∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p := by
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  refine (h.product_or_index_eq_two hX).imp_right ?_
  rintro ⟨hconn, hidx⟩
  obtain ⟨F, _, hF, p, hp⟩ := hX.isIntervalBundleOverSurface hconn hidx
  have hp : IsIBundle p := hp
  refine ⟨F, inferInstance, p, ?_, hp⟩
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have hbd := hM.boundary_eq_other
  rw [← hbd] at hconn hidx
  have := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set A := TopManifold.boundary 3 M
  obtain ⟨a, ha⟩ := hne
  let γ : Path a x := PathConnectedSpace.somePath a x
  set P := FundamentalGroup.peripheralSubgroupB A ⟨a, ha⟩ γ
  let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  let G := (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) ⟨a, ha⟩).range
  have h2 : P.index = 2 := by
    show (G.map Φ.toMonoidHom).index = 2
    rw [show (G.map Φ.toMonoidHom).index = G.index from Subgroup.index_map_equiv G Φ]
    exact hidx ⟨a, ha⟩
  obtain ⟨e⟩ := hX.nonempty_mulEquiv_peripheralSubgroupB hbd ⟨a, ha⟩ γ
  have : P.Normal := Subgroup.normal_of_index_eq_two h2
  have hLPC : LocallyPathConnectedSpace A := by
    rw [show A = _ from hbd]
    exact (hM.toOther.isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hconn
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hmax : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) → H ≤ P := by
    intro H hH
    obtain ⟨C, ⟨b, γ', rfl⟩, K, hK, hHK⟩ := hperiph H hH
    rw [← FundamentalGroup.setOf_conj_peripheralSubgroup_of_joined A
      (PathConnectedSpace.somePath (⟨a, ha⟩ : A) b) γ γ'] at hK
    obtain ⟨g, rfl⟩ := hK
    exact hHK.trans_eq ((Subgroup.normal_iff_map_conj_eq).1 ‹P.Normal› g)
  -- the base has the same group
  have hsurj : Surjective p := fun b => by
    obtain ⟨T, hT⟩ := hp b
    exact ⟨T.toOpenPartialHomeomorph.symm (b, 0), T.proj_symm_apply' hT⟩
  have : CompactSpace F := hsurj.compactSpace hp.continuous_proj
  have : ConnectedSpace F := hsurj.connectedSpace hp.continuous_proj
  let φ := MulEquiv.ofBijective _ (hp.bijective_fundamentalGroup_map x)
  refine Canon.isNonorientableOfGenus_two_of_index_eq_two hF (p x)
    (P := P.map φ.toMonoidHom) ((P.equivMapOfInjective _ φ.injective).symm.trans e)
    ((Subgroup.index_map_equiv _ φ).trans h2) fun H hH => ?_
  rw [← Subgroup.map_comap_eq_self_of_surjective φ.surjective H]
  refine Subgroup.map_mono (hmax _ ?_)
  obtain ⟨f⟩ := hH
  exact ⟨((H.comap φ.toMonoidHom).equivMapOfInjective _ φ.injective).trans
    ((MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective φ.surjective H)).trans f)⟩

end Manifold3
