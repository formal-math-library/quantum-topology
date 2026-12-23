/-
JSJ decompositions by the compact pieces of the manifold cut along the tori.
-/
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Manifold3.GeometricDecomposition.Proofs.BandPieces
import Canon.Manifold3.GeometricDecomposition.Proofs.SeifertPiece
import Canon.Manifold3.GeometricDecomposition.Proofs.SmoothFamily
import Canon.Manifold3.GeometricDecomposition.Proofs.Transfer
import Canon.Manifold3.JSJDecomposition

/-!
# JSJ decompositions and compact pieces

The pieces of a JSJ decomposition are the components of the complement of the tori.  Here they are
compared with the compact pieces, the components of the manifold cut along an open product
neighbourhood of the tori: in a compact, orientable, irreducible 3-manifold a component of the
complement is Seifert fibred exactly when the compact piece is, and off the boundary it is the
interior of the compact piece.

## Main results

* `Manifold3.isGeometricDecomposition_iff_compactPieces`: the compact pieces of a geometric
  decomposition are Seifert fibred or hyperbolic.
* `Manifold3.isJSJDecomposition_iff_compactPieces`: a JSJ decomposition is a minimal finite family
  of disjoint incompressible tori whose compact pieces are Seifert fibred or hyperbolic.
-/

open Set Topology Function
open scoped Manifold ENNReal

namespace Manifold3

open NormalSurfaces.TorusUniqueness (TopBandFamily IsBorderedPiece)

namespace JSJPieces

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]

/-- A compact piece is Seifert fibred if it is so without its ends. -/
theorem nonempty_seifertFibration_piece (F : TopBandFamily M)
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M) {y : M}
    (hy : y ∈ F.cut) (S : SeifertFibration ↥(F.piece y \ F.ends)) :
    Nonempty (SeifertFibration ↥(F.piece y)) := by
  rcases (F.piece y ∩ F.ends).eq_empty_or_nonempty with he | ⟨z, hz, hze⟩
  · exact ⟨S.map (Homeomorph.setCongr (sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 he)))⟩
  obtain ⟨g, hg, hzg, hge, -, hgi⟩ := GeometricDecompositionTransfer.exists_end_torus F hze
  have hgK : ∀ k, g k ∈ F.piece y := fun k => by
    have h : range g ⊆ F.piece z := (isPreconnected_range g.continuous).subset_connectedComponentIn
      hzg (hge.trans F.ends_subset_cut)
    rw [TopBandFamily.piece, connectedComponentIn_eq hz]
    exact h (mem_range_self k)
  let E : Set ↥(F.piece y) := Subtype.val ⁻¹' F.ends
  have hEb : E ⊆ Canon.manifoldBoundary 3 ↥(F.piece y) := fun w hw => by
    rw [F.manifoldBoundary_piece hy]
    exact .inl hw
  have hX : IsBorderedPiece ↥(F.piece y) := by
    refine ⟨isCompact_iff_compactSpace.1 (F.isClosed_piece hy).isCompact,
      isConnected_iff_connectedSpace.1 ⟨⟨y, F.mem_piece hy⟩, F.isPreconnected_piece y⟩,
      F.isOrientableManifold_piece hy hor, F.isIrreducible_piece hy hirr, ?_⟩
    let f : C(Circle × Circle, ↥(F.piece y)) :=
      ⟨fun k => ⟨g k, hgK k⟩, g.continuous.subtype_mk _⟩
    exact ⟨f, .of_comp f.continuous continuous_subtype_val hg,
      fun k => hEb (hge (mem_range_self k)), fun k => Canon.fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(F.piece y), M))) (hgi k)⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  exact SeifertInterior.nonempty_seifertFibration_of_compl hX
    (F.isClosed_ends.preimage continuous_subtype_val : IsClosed E) hEb (S.map
    { toFun := fun w => ⟨⟨w, w.2.1⟩, w.2.2⟩
      invFun := fun w => ⟨w.1.1, w.1.2, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop })

/-- The components of the complement of the middles are Seifert fibred or hyperbolic exactly when
the compact pieces are. -/
theorem forall_component_iff_forall_piece (F : TopBandFamily M)
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M) (Φ : ℝ≥0∞ → Prop) :
    (∀ x ∉ F.middle, Nonempty (SeifertFibration ↥(connectedComponentIn F.middleᶜ x)) ∨
      ∃ H : Hyperbolic.CompleteStructure
        ↥(connectedComponentIn F.middleᶜ x \ TopManifold.boundary 3 M), Φ H.volume) ↔
    ∀ y ∈ F.cut, Nonempty (SeifertFibration ↥(F.piece y)) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥(F.piece y))ᶜ, Φ H.volume := by
  obtain ⟨c, hc, h0, hcut, hends, hint⟩ := F.exists_collar
  have hcut' : (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = F.cut := hcut
  have hd : Disjoint (range c) (TopManifold.boundary 3 M) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← Canon.manifoldBoundary_eq_boundary]
    exact disjoint_left.2 fun z hz hb => hb (hint hz)
  constructor
  · intro h y hy
    obtain ⟨x, hx, e, he⟩ := exists_component_homeomorph F.isCompact_middle hc h0
      (hcut'.symm ▸ hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    refine (h x hx).imp (fun ⟨S⟩ => ?_) fun ⟨H, hH⟩ => ?_
    · rw [hcut', hends] at e
      exact nonempty_seifertFibration_piece F hor hirr hy (S.map e)
    · obtain ⟨e'⟩ := GeometricDecompositionTransfer.nonempty_homeomorph_interior
        F.isCompact_middle hc F.manifoldInterior_middle hd (hcut'.symm ▸ hy) e he
      rw [hcut'] at e'
      exact ⟨{ H with homeomorph := e'.symm.trans H.homeomorph }, hH⟩
  · intro h x hx
    refine GeometricDecompositionTransfer.component_of_pieces F.isCompact_middle hc
      F.manifoldInterior_middle hd h0 Φ (fun y hy => ?_) hx
    rw [hcut'] at hy ⊢
    exact h y hy

omit [SecondCountableTopology M] [CompactSpace M] in
/-- Disjoint two-sided incompressible tori are the middles of disjoint bands. -/
theorem exists_bandFamily {𝒮 : Set (Set M)} (hfin : 𝒮.Finite) (hdis : 𝒮.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒮, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) :
    ∃ F : TopBandFamily M, F.middle = ⋃₀ 𝒮 := by
  have : Finite 𝒮 := hfin.to_subtype
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin 𝒮
  let T : Fin m → Set M := fun i => σ.symm i
  have hT : ∀ i, T i ∈ 𝒮 := fun i => (σ.symm i).2
  let φ : ∀ i, T i ≃ₜ Circle × Circle := fun i => (htori _ (hT i)).1.some
  have hc : ∀ i, IsCompact (T i) := fun i =>
    have := (φ i).symm.compactSpace
    isCompact_iff_compactSpace.2 this
  have hnhds : Pairwise (Disjoint on fun i => 𝓝ˢ (T i)) := fun i j hij =>
    (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j)
      (hdis (hT i) (hT j) fun h => hij (σ.symm.injective (Subtype.ext h)))).disjoint_nhdsSet
  obtain ⟨W, hW, hWdis⟩ := hnhds.exists_mem_filter_of_disjoint
  choose U hU hTU hUW using fun i => mem_nhdsSet_iff_exists.1 (hW i)
  choose d hd hdU hd0 using fun i =>
    GeometricDecompositionSmoothing.exists_collar (φ i) (htori _ (hT i)).2.1 (hU i) (hTU i)
  refine ⟨{
    n := m
    band := d
    isOpenEmbedding := hd
    pairwise_disjoint := fun i j hij => (hWdis hij).mono
      (((hdU i).trans inter_subset_left).trans (hUW i))
      (((hdU j).trans inter_subset_left).trans (hUW j))
    range_subset_interior := fun i => ?_
    isPi1Injective := fun i => ?_ }, ?_⟩
  · rw [TopManifold.other_manifoldInterior_eq_modelInterior]
    exact (hdU i).trans inter_subset_right
  · obtain ⟨-, h2, hinc⟩ := htori _ (hT i)
    rw [hd0]
    exact (hinc.toOther h2 (isConnected_iff_connectedSpace.2
      ((φ i).symm.surjective.connectedSpace (φ i).symm.continuous))).isPi1Injective
  · show ⋃₀ range (fun i => range fun k => d i (k, 0)) = _
    rw [funext hd0]
    exact congrArg sUnion (Subset.antisymm (range_subset_iff.2 hT) fun R hR =>
      ⟨σ ⟨R, hR⟩, congrArg Subtype.val (σ.symm_apply_apply _)⟩)

omit [CompactSpace M] in
/-- A tubular neighbourhood of disjoint incompressible tori consists of disjoint bands. -/
theorem exists_bandFamily_of_isOpenEmbedding {𝒮 : Set (Set M)} (hfin : 𝒮.Finite)
    (hdis : 𝒮.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒮, Nonempty (T ≃ₜ Circle × Circle) ∧ IsIncompressible T)
    {c : ↥(⋃₀ 𝒮) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) :
    (∀ T ∈ 𝒮, IsTwoSided T) ∧ ∃ F : TopBandFamily M, F.middle = ⋃₀ 𝒮 ∧
      F.cut = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  let φ : ∀ T : 𝒮, ↥(T : Set M) ≃ₜ Circle × Circle := fun T => (htori T T.2).1.some
  have hcpt : ∀ T : 𝒮, IsCompact (T : Set M) := fun T =>
    have := (φ T).symm.compactSpace
    isCompact_iff_compactSpace.2 this
  let ι : ∀ T : 𝒮, ↥(T : Set M) → ↥(⋃₀ 𝒮) := fun T => inclusion (subset_sUnion_of_mem T.2)
  have hι : ∀ T, IsOpenEmbedding (ι T) := fun T => by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    have hcl : IsClosed (⋃₀ (𝒮 \ {(T : Set M)})) :=
      ((hfin.subset sdiff_subset).isCompact_sUnion fun R hR => hcpt ⟨R, hR.1⟩).isClosed
    convert hcl.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ ⋃₀ 𝒮))) using 1
    ext ⟨x, R, hR, hxR⟩
    rw [range_inclusion]
    refine ⟨fun hx ⟨R', hR', hx'⟩ => disjoint_left.1 (hdis hR'.1 T.2 hR'.2) hx' hx, fun hx => ?_⟩
    obtain rfl : R = T := by_contra fun hne => hx ⟨R, ⟨hR, hne⟩, hxR⟩
    exact hxR
  let b : 𝒮 → (Circle × Circle) × ℝ → M := fun T p => c (ι T ((φ T).symm p.1), p.2)
  have hb : ∀ T, IsOpenEmbedding (b T) := fun T =>
    hc.comp (((hι T).comp (φ T).symm.isOpenEmbedding).prodMap .id)
  have hb0 : ∀ T : 𝒮, (range fun k => b T (k, 0)) = T := fun T => by
    rw [show (fun k => b T (k, 0)) = Subtype.val ∘ (φ T).symm from funext fun k => h0 _,
      (φ T).symm.surjective.range_comp, Subtype.range_coe]
  have h2 : ∀ T ∈ 𝒮, IsTwoSided T := fun T hT => by
    have := isTwoSided_range_of_isOpenEmbedding_real (hb ⟨T, hT⟩)
    rwa [hb0] at this
  have : Finite 𝒮 := hfin.to_subtype
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin 𝒮
  refine ⟨h2, {
    n := m
    band := fun i => b (σ.symm i)
    isOpenEmbedding := fun i => hb _
    pairwise_disjoint := fun i j hij => disjoint_left.2 ?_
    range_subset_interior := fun i => ?_
    isPi1Injective := fun i => ?_ }, ?_, congrArg compl ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hpq : (ι _ ((φ (σ.symm j)).symm q.1) : M) = ι _ ((φ (σ.symm i)).symm p.1) :=
      congrArg (fun z : ↥(⋃₀ 𝒮) × ℝ => (z.1 : M)) (hc.injective hq)
    exact disjoint_left.1 (hdis (σ.symm i).2 (σ.symm j).2 fun h =>
      hij (σ.symm.injective (Subtype.ext h))) ((φ (σ.symm i)).symm p.1).2
      (hpq ▸ ((φ (σ.symm j)).symm q.1).2)
  · rw [← image_univ]
    exact (NormalSurfaces.TorusFamily.isOpen_image_and_subset_interior_torusLine
      Canon.isTopologicalManifoldWithBoundary_of_chartedSpace isOpen_univ
      (hb _).continuous.continuousOn (hb _).injective.injOn).2
  · rw [hb0]
    exact ((htori _ (σ.symm i).2).2.toOther (h2 _ (σ.symm i).2) (isConnected_iff_connectedSpace.2
      ((φ _).symm.surjective.connectedSpace (φ _).symm.continuous))).isPi1Injective
  · show ⋃₀ range (fun i => range fun k => b (σ.symm i) (k, 0)) = _
    simp only [hb0]
    exact congrArg sUnion ((σ.symm.surjective.range_comp fun T : 𝒮 => (T : Set M)).trans
      Subtype.range_coe)
  · ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
    · rintro ⟨⟨⟨x, T, hT, hx⟩, t⟩, ht, rfl⟩
      refine ⟨σ ⟨T, hT⟩, (φ ⟨T, hT⟩ ⟨x, hx⟩, t), ht, ?_⟩
      simp [b, ι]

end JSJPieces

/-- **The geometric decomposition by compact pieces.**  In a compact, orientable, irreducible
3-manifold whose boundary components are tori, a geometric decomposition is a finite family of
disjoint incompressible tori that cut the manifold into compact pieces each of which is Seifert
fibred or has an interior with a complete hyperbolic structure of finite volume.  The compact pieces
are the components of the manifold `X` left by an open tubular neighbourhood of the tori. -/
theorem isGeometricDecomposition_iff_compactPieces {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htor : ∀ x ∈ TopManifold.boundary 3 M,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} :
    IsGeometricDecomposition 𝒯 ↔ 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsIncompressible T) ∧
      ∃ (c : ↥(⋃₀ 𝒯) × ℝ → M) (X : Set M), IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
        X = (c '' {p | |p.2| < 1})ᶜ ∧ ∀ x ∈ X,
          Nonempty (SeifertFibration ↥(connectedComponentIn X x)) ∨
          ∃ H : Hyperbolic.CompleteStructure
            ↥(TopManifold.boundary 3 ↥(connectedComponentIn X x))ᶜ, H.volume < ⊤ := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 3) // 0 ≤ v 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hirr' : Canon.IsIrreducible M := hirr.toOther .of_chartedSpace
  have hset : {p : ↥(⋃₀ 𝒯) × ℝ | |p.2| < 1} = {p | p.2 ∈ Ioo (-1 : ℝ) 1} :=
    Set.ext fun p => abs_lt (a := p.2)
  rw [hset]
  constructor
  · rintro ⟨hfin, hdis, htori, hgeo⟩
    obtain ⟨F, hF⟩ := JSJPieces.exists_bandFamily hfin hdis htori
    rw [← hF] at hgeo ⊢
    obtain ⟨c, hc, h0, hcut, -, -⟩ := F.exists_collar
    refine ⟨hfin, hdis, fun T hT => ⟨(htori T hT).1, (htori T hT).2.2⟩, c, F.cut, hc, h0,
      hcut.symm, (JSJPieces.forall_component_iff_forall_piece F hor hirr' (· < ⊤)).1 ?_⟩
    refine fun x hx => (hgeo x hx).imp_right fun ⟨H, hH⟩ => ⟨H, hH.resolve_right ?_⟩
    rintro ⟨-, y, hy, he⟩
    exact he.elim (htor y hy).some
  · rintro ⟨hfin, hdis, htori, c, X, hc, h0, hX, hgeo⟩
    obtain ⟨h2, F, hF, hcut⟩ := JSJPieces.exists_bandFamily_of_isOpenEmbedding hfin hdis htori hc h0
    obtain rfl := hX.trans hcut.symm
    refine ⟨hfin, hdis, fun T hT => ⟨(htori T hT).1, h2 T hT, (htori T hT).2⟩, fun x hx => ?_⟩
    have := (JSJPieces.forall_component_iff_forall_piece F hor hirr' (· < ⊤)).2 hgeo
    rw [hF] at this
    exact (this x hx).imp_right fun ⟨H, hH⟩ => ⟨H, .inl hH⟩

/-- **The JSJ decomposition by compact pieces.**  In a compact, orientable, irreducible 3-manifold
whose boundary components are tori, a JSJ decomposition is a minimal finite family of disjoint
incompressible tori that cut the manifold into compact pieces each of which is Seifert fibred or
has an interior with a complete hyperbolic structure of finite volume.  The compact pieces are the
components of the manifold `X` left by an open tubular neighbourhood of the tori. -/
theorem isJSJDecomposition_iff_compactPieces {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htor : ∀ x ∈ TopManifold.boundary 3 M,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} :
    IsJSJDecomposition 𝒯 ↔ Minimal (fun 𝒮 : Set (Set M) =>
      𝒮.Finite ∧ 𝒮.PairwiseDisjoint id ∧
        (∀ T ∈ 𝒮, Nonempty (T ≃ₜ Circle × Circle) ∧ IsIncompressible T) ∧
        ∃ (c : ↥(⋃₀ 𝒮) × ℝ → M) (X : Set M), IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
          X = (c '' {p | |p.2| < 1})ᶜ ∧ ∀ x ∈ X,
            Nonempty (SeifertFibration ↥(connectedComponentIn X x)) ∨
            ∃ H : Hyperbolic.CompleteStructure
              ↥(TopManifold.boundary 3 ↥(connectedComponentIn X x))ᶜ, H.volume < ⊤) 𝒯 := by
  rw [IsJSJDecomposition, ← minimal_iff_forall_lt (P := IsGeometricDecomposition)]
  exact iff_of_eq (congrArg (Minimal · 𝒯) (funext fun 𝒮 => propext
    (isGeometricDecomposition_iff_compactPieces hM hirr htor)))

end Manifold3
