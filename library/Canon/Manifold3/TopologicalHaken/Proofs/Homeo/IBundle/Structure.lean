/-
Manifolds with a boundary group of finite index.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.LowDimensionalTopology.IBundle.Code
import Canon.Lemmas.Topology.IBundleFundamentalGroup
import Canon.Manifold3.Fibration.Proofs.SurfaceTorsion
import Canon.Manifold3.TorusDecomposition.Proofs.Commensurable
import Canon.Manifold3.TorusDecomposition.Proofs.IndexTwo
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.NotFree
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SurfaceSubgroup
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Transport
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.HakenBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ModelTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle

/-!
# Manifolds with a boundary group of finite index

Let a boundary component of a compact connected orientable irreducible 3-manifold with injective
boundary without spheres have a group of finite index.  If there is another component there are
two, each with the whole group.  If not, the index is two and the manifold is an interval bundle
over a closed surface, whose group is its fundamental group.

## Main definitions

* `LowDimensionalTopology.IBundle.HasFiniteIndexBoundary`: the kind.

## Main results

* `LowDimensionalTopology.IBundle.exists_surfaceGroup_of_component`: the group of a component.
* `LowDimensionalTopology.IBundle.bijective_of_disconnected`: two components.
* `LowDimensionalTopology.IBundle.index_eq_two_of_connected`, `exists_surfaceGroup_of_index_two`: one.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Canon (IsIrreducible IsOrientableManifold IsPi1Injective manifoldBoundary)

namespace LowDimensionalTopology.IBundle

/-- The inclusion of the boundary. -/
abbrev boundaryIncl (M : Type) [TopologicalSpace M] : C(manifoldBoundary 3 M, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Some boundary component has a group of finite index. -/
def HasFiniteIndexBoundary (M : Type) [TopologicalSpace M] : Prop :=
  ∃ a : manifoldBoundary 3 M, (FundamentalGroup.map (boundaryIncl M) a).range.FiniteIndex

/-- The surface group without handles is trivial. -/
theorem subsingleton_orientableGroup_zero :
    Subsingleton (PresentedGroup {Port.SurfaceWord.orientableWord 0}) := by
  refine ⟨fun u v => ?_⟩
  induction u using QuotientGroup.induction_on with | H u => ?_
  induction v using QuotientGroup.induction_on with | H v => ?_
  rw [Subsingleton.elim u v]

/-- An orientable surface group of positive genus is infinite. -/
theorem infinite_orientableGroup {g : ℕ} (hg : g ≠ 0) :
    Infinite (PresentedGroup {Port.SurfaceWord.orientableWord g}) := by
  let x₀ : Fin g × Fin 2 := (⟨0, Nat.pos_of_ne_zero hg⟩, 0)
  let F : PresentedGroup {Port.SurfaceWord.orientableWord g} →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun x => Multiplicative.ofAdd (if x = x₀ then 1 else 0))
      fun r hr => by
        rw [Set.mem_singleton_iff.1 hr, Port.SurfaceWord.orientableWord, map_list_prod,
          List.map_ofFn]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        rw [Function.comp_apply, map_commutatorElement,
          commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective _ (Multiplicative.ofAdd (α := ℤ)).injective
  exact Infinite.of_surjective F fun z => ⟨PresentedGroup.of x₀ ^ z.toAdd, by
    simp [F, ← ofAdd_zsmul]⟩

/-- The groups at two points of one boundary component have one index. -/
theorem index_range_eq_of_path {M : Type} [TopologicalSpace M] {a q : manifoldBoundary 3 M}
    (l : Path a q) : (FundamentalGroup.map (boundaryIncl M) q).range.index =
      (FundamentalGroup.map (boundaryIncl M) a).range.index := by
  let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath (l.map (boundaryIncl M).continuous)
  have hr : (FundamentalGroup.map (boundaryIncl M) q).range =
      (FundamentalGroup.map (boundaryIncl M) a).range.map Φ.toMonoidHom := by
    ext g
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath l).surjective u
      exact ⟨_, ⟨v, rfl⟩,
        (FundamentalGroup.map_fundamentalGroupMulEquivOfPath (boundaryIncl M) l v).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨_, FundamentalGroup.map_fundamentalGroupMulEquivOfPath (boundaryIncl M) l v⟩
  rw [hr]
  exact Subgroup.index_map_equiv _ Φ

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

/-- **The group of a boundary component is an orientable surface group of positive genus.** -/
theorem exists_surfaceGroup_of_component (hMo : IsOrientableManifold 3 M)
    (hns : ∀ a : manifoldBoundary 3 M,
      IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (a : manifoldBoundary 3 M) :
    ∃ g, g ≠ 0 ∧ Nonempty (FundamentalGroup (manifoldBoundary 3 M) a ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g}) := by
  have := hMo.1.t2Space
  have : ConnectedSpace (connectedComponent a) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have hC := hMo.isClosedTopologicalManifold_boundaryComponent a
  have := hC.compactSpace
  let z : connectedComponent a := ⟨a, mem_connectedComponent⟩
  obtain ⟨g, -, hg⟩ :=
    (hMo.isOrientableManifold_boundaryComponent a).exists_surfaceGroup hC.interior_eq_univ
  obtain ⟨e⟩ := hg z
  have := Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hC (hns a) z
  refine ⟨g, ?_, ⟨(MulEquiv.ofBijective _ (Canon.bijective_map_val_of_connectedComponent_subset
    (L := connectedComponent a) (x := a) mem_connectedComponent Subset.rfl)).symm.trans e⟩⟩
  rintro rfl
  exact not_subsingleton (FundamentalGroup (connectedComponent a) z)
    (@Equiv.subsingleton _ _ e.toEquiv subsingleton_orientableGroup_zero)

variable [ConnectedSpace M] (hMo : IsOrientableManifold 3 M) (hM : IsIrreducible M)
  (hMi : IsPi1Injective (manifoldBoundary 3 M))
  (hns : ∀ a : manifoldBoundary 3 M,
    IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  {a : manifoldBoundary 3 M}
  (hfin : (FundamentalGroup.map (boundaryIncl M) a).range.FiniteIndex)

include hMo hM hMi hns hfin in
/-- **With another component there are exactly two, and both carry the whole group.** -/
theorem bijective_of_disconnected {c : manifoldBoundary 3 M} (hc : c ∉ connectedComponent a) :
    Bijective (FundamentalGroup.map (boundaryIncl M) a) ∧
      Bijective (FundamentalGroup.map (boundaryIncl M) c) ∧
      ∀ z, z ∈ connectedComponent a ∨ z ∈ connectedComponent c := by
  have := hMo.1.t2Space
  have := hMo.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hπ := hM.subsingleton_piTwo_of_manifoldBoundary_nonempty hMo ⟨a, a.2⟩
  have step : ∀ a c : manifoldBoundary 3 M,
      (FundamentalGroup.map (boundaryIncl M) a).range.FiniteIndex → c ∉ connectedComponent a →
      (FundamentalGroup.map (boundaryIncl M) a).range = ⊤ ∧
        ∀ z, z ∈ connectedComponent a ∨ z ∈ connectedComponent c := fun a c hfin hc => by
    let γ : Path (a : M) (c : M) := PathConnectedSpace.somePath _ _
    let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    let G := (FundamentalGroup.map (boundaryIncl M) a).range
    let H : Subgroup (FundamentalGroup M (c : M)) := G.map Φ.toMonoidHom
    have : H.FiniteIndex := ⟨by
      rw [show H.index = G.index from Subgroup.index_map_equiv _ Φ]
      exact hfin.index_ne_zero⟩
    let K : Subgroup (FundamentalGroup (manifoldBoundary 3 M) c) :=
      H.comap (FundamentalGroup.map (boundaryIncl M) c)
    have : K.FiniteIndex := ⟨by
      rw [Subgroup.index_comap]
      exact fun h => Subgroup.FiniteIndex.index_ne_zero (H := H)
        (Subgroup.index_eq_zero_of_relIndex_eq_zero h)⟩
    refine (NormalSurfaces.TorusFamily.finiteIndex_range_of_commensurable_boundary_groups
      hMo.1 hπ (ι := boundaryIncl M) IsEmbedding.subtypeVal Subtype.range_val (hMi a)
      (Path.Homotopic.Quotient.mk γ) (fun η _ => hc ?_) K fun β hβ => ?_).2 hc
    · induction η using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact (isPreconnected_range l.continuous).subset_connectedComponent ⟨0, l.source⟩
        ⟨1, l.target⟩
    · obtain ⟨_, ⟨α, rfl⟩, hα⟩ := hβ
      refine ⟨α, ?_⟩
      change (Path.Homotopic.Quotient.mk γ).symm.trans
        (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.map α (boundaryIncl M)) (.mk γ)) = _
          at hα
      change _ = (Path.Homotopic.Quotient.mk γ).trans
        (Path.Homotopic.Quotient.map β (boundaryIncl M))
      rw [← show _ = Path.Homotopic.Quotient.map β (boundaryIncl M) from hα,
        ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨htop, hall⟩ := step a c hfin hc
  have hba : Bijective (FundamentalGroup.map (boundaryIncl M) a) :=
    ⟨hMi a, MonoidHom.range_eq_top.1 htop⟩
  refine ⟨hba, ?_, hall⟩
  -- the group of the other component lies with finite index in a closed surface group
  have : ConnectedSpace (connectedComponent a) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have : ConnectedSpace (connectedComponent c) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have hA := hMo.isClosedTopologicalManifold_boundaryComponent a
  have hC := hMo.isClosedTopologicalManifold_boundaryComponent c
  let za : connectedComponent a := ⟨a, mem_connectedComponent⟩
  let zc : connectedComponent c := ⟨c, mem_connectedComponent⟩
  have := Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hC (hns c) zc
  let iA := MulEquiv.ofBijective _ (Canon.bijective_map_val_of_connectedComponent_subset
    (L := connectedComponent a) (x := a) mem_connectedComponent Subset.rfl)
  let iC := MulEquiv.ofBijective _ (Canon.bijective_map_val_of_connectedComponent_subset
    (L := connectedComponent c) (x := c) mem_connectedComponent Subset.rfl)
  let Ψ : FundamentalGroup M (c : M) ≃* FundamentalGroup (connectedComponent a) za :=
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (c : M) (a : M))).trans (MulEquiv.ofBijective _ hba).symm).trans
        iA.symm
  let f : FundamentalGroup (connectedComponent c) zc →*
      FundamentalGroup (connectedComponent a) za :=
    (Ψ.toMonoidHom.comp (FundamentalGroup.map (boundaryIncl M) c)).comp iC.toMonoidHom
  have hf : Injective f := Ψ.injective.comp ((hMi c).comp iC.injective)
  have := Canon.finiteIndex_range_of_isClosedTopologicalManifold_two hC hA f hf
  have hfc : (FundamentalGroup.map (boundaryIncl M) c).range.FiniteIndex := ⟨by
    rw [← Subgroup.index_map_equiv _ Ψ]
    refine fun h => Subgroup.FiniteIndex.index_ne_zero (H := f.range) ?_
    have hr : f.range =
        ((FundamentalGroup.map (boundaryIncl M) c).range).map Ψ.toMonoidHom := by
      rw [← MonoidHom.range_comp]
      show ((Ψ.toMonoidHom.comp _).comp iC.toMonoidHom).range = _
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact ⟨iC v, rfl⟩
      · rintro _ ⟨w, rfl⟩
        obtain ⟨v, rfl⟩ := iC.surjective w
        exact ⟨v, rfl⟩
    exact (congrArg Subgroup.index hr).trans h⟩
  exact ⟨hMi c, MonoidHom.range_eq_top.1 (step c a hfc fun h => hc (by
    rw [← connectedComponent_eq h]; exact mem_connectedComponent)).1⟩

include hMo hM hMi hns hfin in
/-- **With one component the index is two.** -/
theorem index_eq_two_of_connected (hconn : IsConnected (manifoldBoundary 3 M)) :
    (FundamentalGroup.map (boundaryIncl M) a).range.index = 2 := by
  have := hMo.1.t2Space
  have := hMo.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace (manifoldBoundary 3 M) := isConnected_iff_connectedSpace.1 hconn
  have := (hMo.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : PathConnectedSpace (manifoldBoundary 3 M) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hsph : IsEmpty (manifoldBoundary 3 M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun s => (hns a).false (((Homeomorph.setCongr
      (PreconnectedSpace.connectedComponent_eq_univ a)).trans (Homeomorph.Set.univ _)).trans s)⟩
  refine NormalSurfaces.TorusFamily.index_eq_two_of_finiteIndex hMo.1
    (hM.subsingleton_piTwo_of_manifoldBoundary_nonempty hMo ⟨a, a.2⟩) IsEmbedding.subtypeVal
    Subtype.range_val (hMi a) fun htop => ?_
  exact hMo.1.not_bijective_map_of_connected_boundary (ι := boundaryIncl M) IsEmbedding.subtypeVal
    Subtype.range_val hsph a ⟨hMi a, MonoidHom.range_eq_top.1 htop⟩

include hMo hM hMi hns hfin in
/-- **With one component the manifold is an interval bundle over a surface.** -/
theorem isIntervalBundleOverSurface_of_connected (hconn : IsConnected (manifoldBoundary 3 M)) :
    Canon.IsIntervalBundleOverSurface M := by
  have := hMo.1.t2Space
  have := hMo.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace (manifoldBoundary 3 M) := isConnected_iff_connectedSpace.1 hconn
  have := (hMo.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : PathConnectedSpace (manifoldBoundary 3 M) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hidx : ∀ q : manifoldBoundary 3 M,
      (FundamentalGroup.map (boundaryIncl M) q).range.index = 2 := fun q => by
    have hfq : (FundamentalGroup.map (boundaryIncl M) q).range.FiniteIndex := ⟨by
      rw [index_range_eq_of_path (PathConnectedSpace.somePath a q)]
      exact hfin.index_ne_zero⟩
    exact index_eq_two_of_connected hMo hM hMi hns hfq hconn
  obtain ⟨P, _, _, _, _, _, _, o, g, hg, hb, -, -, -, e, he⟩ :=
    hM.exists_sideModel hMo ⟨a, a.2⟩
  have : ConnectedSpace {x // 0 ≤ g x} := e.surjective.connectedSpace e.continuous
  -- the boundary as the zero set
  let r : manifoldBoundary 3 M ≃ₜ {z // g z = 0} :=
    { toFun := fun q => ⟨(e q).1, (he q).2 q.2⟩
      invFun := fun z => ⟨e.symm ⟨z.1, z.2.ge⟩, (he _).1 (by rw [e.apply_symm_apply]; exact z.2)⟩
      left_inv := fun q => Subtype.ext (e.symm_apply_apply q)
      right_inv := fun z => Subtype.ext
        (congrArg (fun w : {x // 0 ≤ g x} => (w : P)) (e.apply_symm_apply ⟨z.1, z.2.ge⟩))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : ConnectedSpace {z // g z = 0} := r.surjective.connectedSpace r.continuous
  have hbd : manifoldBoundary 3 {x // 0 ≤ g x} = {x | g x.1 = 0} :=
    Canon.manifoldBoundary_eq_of_homeomorph e he
  refine Canon.IsIntervalBundleOverSurface.of_homeomorph e
    (hg.isIntervalBundleOverSurface o hb (fun x hx => ⟨fun s => (hns a).false ?_⟩) ?_ fun z => ?_)
  · exact (((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ a)).trans
      (Homeomorph.Set.univ _)).trans (r.trans (Homeomorph.setCongr
      ((isConnected_iff_connectedSpace.2
        ‹ConnectedSpace {z // g z = 0}›).isPreconnected.connectedComponentIn hx).symm))).trans s
  · have h₁ := hMi.image e
    rw [Canon.image_manifoldBoundary e] at h₁
    exact hbd ▸ h₁
  · obtain ⟨q, rfl⟩ := r.surjective z
    let E := MulEquiv.ofBijective _
      (Canon.fundamentalGroup_map_bijective_of_homeomorph e (q : M))
    let R := MulEquiv.ofBijective _ (Canon.fundamentalGroup_map_bijective_of_homeomorph r q)
    refine Eq.trans ?_ ((Subgroup.index_map_equiv _ E).trans (hidx q))
    refine congrArg Subgroup.index (le_antisymm ?_ ?_)
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, rfl⟩ := R.surjective v
      refine ⟨_, ⟨w, rfl⟩, ?_⟩
      induction w using Path.Homotopic.Quotient.ind with | mk l => rfl
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨R w, ?_⟩
      induction w using Path.Homotopic.Quotient.ind with | mk l => rfl

include hMo hM hMi hns hfin in
/-- **With one component the fundamental group is a closed surface group**, of two crosscaps at
least in the nonorientable case. -/
theorem exists_surfaceGroup_of_index_two (hconn : IsConnected (manifoldBoundary 3 M)) :
    (∃ g, g ≠ 0 ∧ Nonempty (FundamentalGroup M (a : M) ≃*
        PresentedGroup {Port.SurfaceWord.orientableWord g})) ∨
      ∃ k, 2 ≤ k ∧ Nonempty (FundamentalGroup M (a : M) ≃*
        PresentedGroup {Port.SurfaceWord.squaresWord k}) := by
  obtain ⟨B, _, hB, p, hp⟩ := isIntervalBundleOverSurface_of_connected hMo hM hMi hns hfin hconn
  have hp' : IsIBundle p := hp
  have hsurj : Surjective p := fun b => by
    obtain ⟨e, he⟩ := hp b
    exact ⟨e.toOpenPartialHomeomorph.symm (b, 0),
      e.proj_symm_apply (e.mem_target.2 he)⟩
  have := hB.t2Space
  have : CompactSpace B :=
    ⟨hsurj.range_eq ▸ isCompact_range hp'.continuous_proj⟩
  have : ConnectedSpace B := hsurj.connectedSpace hp'.continuous_proj
  obtain ⟨g₀, hg₀, ⟨e₀⟩⟩ := exists_surfaceGroup_of_component hMo hns a
  let φ := MulEquiv.ofBijective _ (hp'.bijective_fundamentalGroup_map (a : M))
  let i : FundamentalGroup (manifoldBoundary 3 M) a →* FundamentalGroup B (p a) :=
    φ.toMonoidHom.comp (FundamentalGroup.map (boundaryIncl M) a)
  have hi : Injective i := φ.injective.comp (hMi a)
  have hbdB : manifoldBoundary 2 B = ∅ := by
    by_contra hne
    have := hB.isFreeGroup_of_manifoldBoundary_nonempty (nonempty_iff_ne_empty.2 hne) (p a)
    have : IsFreeGroup i.range := subgroupIsFreeOfIsFree i.range
    exact hg₀ (Canon.SurfaceWord.eq_zero_of_mulEquiv_orientableWord
      ((MonoidHom.ofInjective hi).symm.trans e₀))
  obtain ⟨cs, hsm⟩ :=
    Canon.exists_chartedSpace_isManifold_of_surface (Canon.manifoldBoundary_eq_empty_iff.1 hbdB)
  have hint : ∀ y : B, y ∈ (𝓡 2).interior B := fun y => by
    simp [ModelWithCorners.interior_eq_univ]
  rcases (Canon.SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2)
    finrank_euclideanSpace_fin hint (p a)).1 with ⟨g, ⟨f⟩⟩ | ⟨k, hk, ⟨f⟩⟩
  · refine Or.inl ⟨g, fun hg => ?_, ⟨φ.trans f⟩⟩
    subst hg
    have : Subsingleton (FundamentalGroup B (p a)) :=
      @Equiv.subsingleton _ _ f.toEquiv subsingleton_orientableGroup_zero
    have : Subsingleton (FundamentalGroup (manifoldBoundary 3 M) a) := hi.subsingleton
    have := e₀.symm.toEquiv.subsingleton
    exact (infinite_orientableGroup hg₀).not_finite inferInstance
  · refine Or.inr ⟨k, ?_, ⟨φ.trans f⟩⟩
    by_contra hk2
    obtain rfl : k = 1 := by omega
    obtain ⟨c⟩ := Canon.nonempty_mulEquiv_squaresWord_one
    have : Finite (FundamentalGroup B (p a)) := Finite.of_equiv _ (f.trans c).symm.toEquiv
    have : Finite (FundamentalGroup (manifoldBoundary 3 M) a) := Finite.of_injective i hi
    have := Finite.of_equiv _ e₀.toEquiv
    exact (infinite_orientableGroup hg₀).not_finite inferInstance

end LowDimensionalTopology.IBundle

end
