/-
Every compact piece of an oriented manifold has exactly one boundary class.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.FundamentalClassUnique
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.Lemmas.Topology.EquivariantMap
import Canon.TopManifold.BoundaryClass

/-!
# Existence and uniqueness of boundary classes

A compact subset `U` of an oriented manifold `M` which is, with its subspace topology, a manifold of
the same dimension has exactly one boundary class: by invariance of domain the points of `U` off its
boundary form an open subset of `M`, so `U` is oriented by `M`, and the boundary class is the image
of the relative fundamental class of `U` under the connecting map.

## Main results

* `TopManifold.existsUnique_isBoundaryClass`: existence and uniqueness.
-/

open AlgebraicTopology CategoryTheory Set Topology

universe u

namespace TopManifold

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {U : Set M}

/-- The points of a piece of a manifold off the boundary of the piece form an open subset of the
interior of the manifold, by invariance of domain. -/
private theorem isOpenEmbedding_piece (hM : IsTopologicalManifold (n + 1) M)
    (hU : IsTopologicalManifold (n + 1) U) :
    IsOpenEmbedding (fun y : ↥(manifoldBoundary (n + 1) U)ᶜ => (y.1.1 : M)) ∧
      ∀ y : ↥(manifoldBoundary (n + 1) U)ᶜ, (y.1.1 : M) ∈ manifoldInterior (n + 1) M := by
  have hY : IsOpen (manifoldBoundary (n + 1) U)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart fun x => hU.exists_halfSpace_chart x).isOpen_compl
  have key : ∀ (y : ↥(manifoldBoundary (n + 1) U)ᶜ) (N : Set ↥(manifoldBoundary (n + 1) U)ᶜ),
      IsOpen N → y ∈ N → ∃ O ⊆ (fun y : ↥(manifoldBoundary (n + 1) U)ᶜ => (y.1.1 : M)) '' N,
        IsOpen O ∧ (y.1.1 : M) ∈ O ∧ O ⊆ manifoldInterior (n + 1) M := by
    intro y N hN hy
    obtain ⟨Φ, hΦ⟩ := (hU.exists_chart y.1).resolve_right y.2
    have hN' : IsOpen (Subtype.val '' N : Set U) := hY.isOpenMap_subtype_val N hN
    have hW : IsOpen (Φ.target ∩ Φ.symm ⁻¹' (Subtype.val '' N)) := Φ.isOpen_inter_preimage_symm hN'
    obtain ⟨ho, hc⟩ := isOpen_image_and_exists_chart_of_injOn hM hW
      (f := fun v => (Φ.symm v : M))
      (continuous_subtype_val.comp_continuousOn (Φ.continuousOn_symm.mono inter_subset_left))
      fun a ha b hb h => Φ.symm.injOn ha.1 hb.1 (Subtype.ext h)
    refine ⟨_, ?_, ho, ⟨Φ y.1, ⟨Φ.map_source hΦ, ?_⟩, ?_⟩, fun x hx => ?_⟩
    · rintro _ ⟨v, ⟨-, w, hw, hwv⟩, rfl⟩
      exact ⟨w, hw, congrArg Subtype.val hwv⟩
    · exact ⟨y, hy, (Φ.left_inv hΦ).symm⟩
    · exact congrArg Subtype.val (Φ.left_inv hΦ)
    · obtain ⟨ψ, hψ⟩ := hc x hx
      exact notMem_boundary_of_mem_source ψ hψ
  refine ⟨.of_continuous_injective_isOpenMap (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) fun N hN => isOpen_iff_mem_nhds.2 ?_,
    fun y => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨O, hON, hO, hyO, -⟩ := key y N hN hy
    exact Filter.mem_of_superset (hO.mem_nhds hyO) hON
  · obtain ⟨O, -, -, hyO, hO⟩ := key y univ isOpen_univ (mem_univ y)
    exact hO hyO

/-- The points of a piece off its boundary form an open subset of the piece. -/
private theorem isOpen_piece (hU : IsTopologicalManifold (n + 1) U) :
    IsOpen (manifoldBoundary (n + 1) U)ᶜ :=
  (isClosed_boundary_of_forall_exists_chart fun x => hU.exists_halfSpace_chart x).isOpen_compl

/-- The interior of a manifold is open. -/
private theorem isOpen_interior (hM : IsTopologicalManifold (n + 1) M) :
    IsOpen (manifoldInterior (n + 1) M) := by
  have h : manifoldInterior (n + 1) M = (boundary (n + 1) M)ᶜ := Set.ext fun _ =>
    ⟨fun h => h, fun h _ => h⟩
  exact h ▸ (isClosed_boundary_of_forall_exists_chart fun x =>
    hM.exists_halfSpace_chart x).isOpen_compl

/-- The map `H_{n+1}(U | y) → H_{n+1}(M | y)` at a point `y` of a piece `U` off its boundary. -/
private noncomputable abbrev pieceMap (y : ↥(manifoldBoundary (n + 1) U)ᶜ) :=
  homologyAlong.map ℤ (Subtype.val : U → M) continuous_subtype_val Subtype.val_injective y.1 (n + 1)

/-- The manifold orients its pieces. -/
private theorem exists_rOrientation_piece (o : Orientation (n + 1) M)
    (hM : IsTopologicalManifold (n + 1) M) (hU : IsTopologicalManifold (n + 1) U) :
    ∃ μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) U)ᶜ,
      ∀ (y : ↥(manifoldBoundary (n + 1) U)ᶜ) (hy : (y.1.1 : M) ∈ manifoldInterior (n + 1) M),
        (pieceMap y).hom ((homologyAlong.map ℤ
          (Subtype.val : ↥(manifoldBoundary (n + 1) U)ᶜ → U) continuous_subtype_val
            Subtype.val_injective y (n + 1)).hom (μ.toFun y).val) =
        (homologyAlong.map ℤ (Subtype.val : ↥(manifoldInterior (n + 1) M) → M)
          continuous_subtype_val Subtype.val_injective ⟨y.1.1, hy⟩ (n + 1)).hom
            (o.toFun ⟨y.1.1, hy⟩).val := by
  obtain ⟨hj, hji⟩ := isOpenEmbedding_piece hM hU
  have := hM.t2Space
  have := hM.normalSpace
  let ν : ROrientation ℤ (n + 1) ↥(manifoldInterior (n + 1) M) :=
    { toFun := o.toFun
      locally_consistent := fun x => by
        obtain ⟨e, hx, ht, r, hr, μB, -, hμB⟩ := o.locally_consistent x
        refine ⟨e.symm '' Metric.ball (e x) r, e.symm.isOpen_image_of_subset_source
          Metric.isOpen_ball (by rw [e.symm_source, ht]; exact subset_univ _),
          ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB, fun y hy => ?_, hμB⟩
        rw [hμB y hy]
        exact (o.toFun y).span_eq_top }
  let j : ↥(manifoldBoundary (n + 1) U)ᶜ → ↥(manifoldInterior (n + 1) M) :=
    fun y => ⟨y.1.1, hji y⟩
  have hj' : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j (isOpen_interior hM).isOpenEmbedding_subtypeVal hj
  obtain ⟨μ, hμ⟩ := ROrientation.exists_map_eq j hj' ν
  refine ⟨μ, fun y hy => ?_⟩
  have h1 := homologyAlong.map_map ℤ (Subtype.val : ↥(manifoldBoundary (n + 1) U)ᶜ → U)
    continuous_subtype_val Subtype.val_injective (Subtype.val : U → M) continuous_subtype_val
    Subtype.val_injective y (n + 1) (μ.toFun y).val
  have h2 := homologyAlong.map_map ℤ j hj'.continuous hj'.injective
    (Subtype.val : ↥(manifoldInterior (n + 1) M) → M) continuous_subtype_val
    Subtype.val_injective y (n + 1) (μ.toFun y).val
  rw [hμ y] at h2
  exact h1.trans h2.symm

/-- At a point of a piece off its boundary the local homology of the piece embeds into that of the
manifold. -/
private theorem injective_piece (hM : IsTopologicalManifold (n + 1) M)
    (hU : IsTopologicalManifold (n + 1) U) (y : ↥(manifoldBoundary (n + 1) U)ᶜ) :
    Function.Injective (pieceMap y).hom := fun a b hab => by
  have := hM.t2Space
  have hY := (isOpen_piece hU).isOpenEmbedding_subtypeVal
  obtain ⟨a, rfl⟩ := (homologyAlong.bijective_map ℤ _ hY y _).2 a
  obtain ⟨b, rfl⟩ := (homologyAlong.bijective_map ℤ _ hY y _).2 b
  have h := fun c => homologyAlong.map_map ℤ (Subtype.val : ↥(manifoldBoundary (n + 1) U)ᶜ → U)
    continuous_subtype_val Subtype.val_injective (Subtype.val : U → M) continuous_subtype_val
    Subtype.val_injective y (n + 1) c
  exact congrArg _ ((homologyAlong.bijective_map ℤ _ (isOpenEmbedding_piece hM hU).1 y _).1
    ((h a).symm.trans (hab.trans (h b))))

/-- **The boundary class of a compact piece exists and is unique.** Let `M` be an oriented manifold
and `U` a compact subset which is, with its subspace topology, a manifold of the same dimension.
Exactly one class of the boundary of `U` is its boundary class. -/
theorem existsUnique_isBoundaryClass (o : Orientation (n + 1) M)
    (hM : IsTopologicalManifold (n + 1) M) (hUc : IsCompact U)
    (hU : IsTopologicalManifold (n + 1) U) :
    ∃! s, IsBoundaryClass o U (Subtype.val '' boundary (n + 1) U) s := by
  have := isCompact_iff_compactSpace.1 hUc
  obtain ⟨μ, hμ⟩ := exists_rOrientation_piece o hM hU
  obtain ⟨w, hw⟩ := exists_isRelativeFundamentalClass hU μ
  -- the piece and its boundary as a pair of subsets of the manifold
  have hS : Subtype.val '' boundary (n + 1) U ⊆ U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  let v : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hv : MapsTo v (manifoldBoundary (n + 1) U) (Subtype.val '' boundary (n + 1) U) :=
    fun y hy => ⟨y, hy, rfl⟩
  let F := relativeHomology.map ℤ v (subset_univ (manifoldBoundary (n + 1) U)) hS
    (fun x _ => x.2) hv (n + 1)
  have hiso : IsIso F :=
    relativeHomology.isIso_map_of_quasiIso ℤ v _ _ _ _
      (quasiIso_singularChainMap_of_homotopyEquiv ℤ _
        (Homeomorph.Set.univ U).toHomotopyEquiv fun _ => rfl)
      (quasiIso_singularChainMap_of_homotopyEquiv ℤ _
        (IsEmbedding.subtypeVal.homeomorphImage (manifoldBoundary (n + 1) U)).toHomotopyEquiv
          fun _ => rfl) (n + 1)
  have hres : ∀ (y : ↥(manifoldBoundary (n + 1) U)ᶜ)
      (a : relativeHomology ℤ (univ : Set U) (manifoldBoundary (n + 1) U) (subset_univ _) (n + 1))
      (hyS : (y.1.1 : M) ∉ Subtype.val '' boundary (n + 1) U),
      (relativeHomology.map ℤ (ContinuousMap.id M) hS (subset_univ ({(y.1.1 : M)}ᶜ : Set M))
        (mapsTo_univ _ _) (fun _ hx h => hyS (mem_singleton_iff.1 h ▸ hx)) (n + 1)).hom
          (F.hom a) =
      (pieceMap y).hom ((relativeHomology.map ℤ (ContinuousMap.id U)
          (subset_univ (manifoldBoundary (n + 1) U)) (subset_univ ({(y : U)}ᶜ : Set U))
          (mapsTo_univ _ _) (fun _ hx h => y.2 (mem_singleton_iff.1 h ▸ hx)) (n + 1)).hom a) :=
    fun y a hyS => relativeHomology.map_map_eq_map_map ℤ v (ContinuousMap.id M)
      (ContinuousMap.id U) v rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨_, ⟨hUc, hU, rfl, hS, F.hom w, rfl, fun x hxU hxS => ?_⟩, ?_⟩
  · have hy : (⟨x, hxU⟩ : U) ∉ manifoldBoundary (n + 1) U := fun h => hxS ⟨_, h, rfl⟩
    exact (hres ⟨_, hy⟩ w hxS).trans ((congrArg (pieceMap ⟨_, hy⟩).hom (hw ⟨_, hy⟩)).trans
      (hμ ⟨_, hy⟩ x.2))
  · rintro _ ⟨-, -, -, h', z', rfl, hz'⟩
    obtain ⟨w', rfl⟩ := (ConcreteCategory.bijective_of_isIso F).2 z'
    have hw' : IsRelativeFundamentalClass μ w' := fun y => injective_piece hM hU y <| by
      have hyS : (y.1.1 : M) ∉ Subtype.val '' boundary (n + 1) U := by
        rintro ⟨y', hy', h⟩
        exact y.2 (Subtype.ext h ▸ hy')
      have hyI := (isOpenEmbedding_piece hM hU).2 y
      exact (hres y w' hyS).symm.trans ((hz' ⟨_, hyI⟩ y.1.2 hyS).trans (hμ y hyI).symm)
    rw [ComparisonTheorems.ThurstonNorm.eq_of_isRelativeFundamentalClass hU hw' hw]

end TopManifold
