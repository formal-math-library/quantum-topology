/-
The vertices of the tree of a decomposition, seen in their pieces.
-/
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Hyperbolic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceStar
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.VertexFibre
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PieceCusps
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PieceLattice
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic

/-!
# Vertices and pieces of a decomposition

In the tree of a decomposition of a closed manifold the vertices whose stabilisers have commuting
squares are those of the pieces that are virtually boundary, if no stabiliser is commutative.  At
another vertex the piece is Seifert fibred, with a fibre at the vertex, or hyperbolic, where no
element other than one fixes two edges.

## Main results

* `LowDimensionalTopology.Chambers.smul_eq_one_of_two_planes`
* `LowDimensionalTopology.Chambers.mem_smallVertices_iff`
* `LowDimensionalTopology.Chambers.exists_hyperbolic_or_fibre`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary IsGeomAtoroidal cutSet)

namespace LowDimensionalTopology.Chambers

/-- The vertices at which the squares of the stabiliser commute. -/
def smallVertices {M : Type} [TopologicalSpace M] (C : TwoSidedCut M) (x₀ : M) :
    Set (Piece x₀ C.surfaceᶜ) :=
  {v | ∀ g k : FundamentalGroup M x₀, g • v = v → k • v = v → Commute (g * g) (k * k)}

/-- The stabiliser of a plane is a boundary group. -/
theorem stabilizer_eq_peripheral {X : Type} [TopologicalSpace X] {x₀ z : X}
    (hz : z ∈ manifoldBoundary 3 X) (γ : Path x₀ z) :
    stabilizer (FundamentalGroup X x₀) (Piece.of hz (qmk γ)) =
      FundamentalGroup.peripheralSubgroupB (manifoldBoundary 3 X) ⟨z, hz⟩ γ.symm := by
  have hsymm : fundamentalGroupMulEquivOfPath γ.symm = (fundamentalGroupMulEquivOfPath γ).symm :=
    MulEquiv.ext fun a => by
      conv_lhs => rw [← (fundamentalGroupMulEquivOfPath γ).apply_symm_apply a]
      exact FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply γ _
  refine Subgroup.ext fun g => ?_
  rw [mem_stabilizer_iff, Piece.smul_mk_eq_iff]
  unfold Canon.CharacterVariety.pi1Image FundamentalGroup.peripheralSubgroupB
  rw [MonoidHom.range_comp]
  exact iff_of_eq (congrArg
    (fun e : FundamentalGroup X z ≃* FundamentalGroup X x₀ => g ∈ Subgroup.map e.toMonoidHom
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X))
        ⟨z, hz⟩).range) hsymm.symm)

/-- **In a hyperbolic piece no element other than one fixes two planes.** -/
theorem smul_eq_one_of_two_planes {X : Type} [TopologicalSpace X] {x₀ : X} (hX : IsToralPiece X)
    (hvb : ¬ IsVirtuallyBoundary X) (H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ)
    (hH : H.volume < ⊤) {u w : Piece x₀ (manifoldBoundary 3 X)} (huw : u ≠ w)
    {g : FundamentalGroup X x₀} (hu : g • u = u) (hw : g • w = w) : g = 1 := by
  by_contra hg
  obtain ⟨z, hz, p, rfl⟩ := u.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨z', hz', p', rfl⟩ := w.exists_of
  obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective p'
  obtain ⟨ρ, hρ, hΓ, htrans⟩ := exists_latticeRep_toralPiece hX H hH x₀
  rw [← mem_stabilizer_iff, stabilizer_eq_peripheral] at hu hw
  refine huw (TorusTheorem.eq_of_relIndex_stabilizer_ne_zero hX hvb _ _ ?_)
  rw [stabilizer_eq_peripheral, stabilizer_eq_peripheral,
    (peripheral_eq_of_mem_inter (A := manifoldBoundary 3 X) (a := ⟨z, hz⟩) (c := ⟨z', hz'⟩)
      hX hvb hρ hΓ htrans rfl γ.symm γ'.symm hu hw hg).2,
    Subgroup.relIndex_self]
  exact one_ne_zero

/-- The inverse of a fibre is one. -/
theorem IsFibreElement.inv {X : Type} [TopologicalSpace X] {x₀ : X} {t : FundamentalGroup X x₀}
    (h : IsFibreElement x₀ t) : IsFibreElement x₀ t⁻¹ where
  not_isOfFinOrder hf := h.not_isOfFinOrder (isOfFinOrder_inv_iff.1 hf)
  conj_eq g := by
    rcases h.conj_eq g with e | e
    · exact .inl (by rw [show g * t⁻¹ * g⁻¹ = (g * t * g⁻¹)⁻¹ by group, e])
    · exact .inr (by rw [show g * t⁻¹ * g⁻¹ = (g * t * g⁻¹)⁻¹ by group, e])
  power_fixes w := by
    obtain ⟨m, hm, hw⟩ := h.power_fixes w
    exact ⟨-m, neg_ne_zero.2 hm, by rwa [inv_zpow', neg_neg]⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M} {F : FibrationChoice M}
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] in
/-- Loops near each point of a manifold are null-homotopic. -/
theorem exists_nhds_loops_null (x : M) :
    ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) :=
  Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x

include hM hirr hbdM h hne hC

/-- The group of a piece maps injectively to the stabiliser of its vertex. -/
theorem pieceHom_injective {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x) :
    Injective (pieceHom hx γ) :=
  (fundamentalGroupMulEquivOfPath γ).symm.injective.comp
    ((piece_facts hM hirr hbdM h hne hC hx).2.2.2.2 _)

/-- The planes of the piece at a name of a vertex are its neighbours. -/
theorem exists_planes_of_rep {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x) :
    ∃ f : Piece (pieceBase hx) (manifoldBoundary 3 ↥(piece C x)) → Piece x₀ C.surfaceᶜ,
      (∀ w, (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) (f w)) ∧
      Injective f ∧
      (∀ a, (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) a → ∃ w, f w = a) ∧
      ∀ g w, f (g • w) = pieceHom hx γ g • f w := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨-, -, -, hbd, hinj⟩ := piece_facts hM hirr hbdM h hne hC hx
  exact exists_planes hx exists_nhds_loops_null hbd hinj γ

omit hM hirr hbdM h hne hC [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- An element fixes the vertex of a name exactly when it comes from the piece. -/
theorem exists_pieceHom_eq {x : M} (hx : x ∈ cutSet C.collar) {γ : Path x₀ x}
    {g : FundamentalGroup M x₀}
    (hg : g • Piece.of (cutSet_subset_compl C hx) (qmk γ) =
      Piece.of (cutSet_subset_compl C hx) (qmk γ)) :
    ∃ g', pieceHom hx γ g' = g :=
  ((range_pieceHom hx γ).symm ▸ mem_stabilizer_iff.2 hg : g ∈ (pieceHom hx γ).range)

omit hM hirr hbdM h hne hC [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- What comes from the piece fixes the vertex. -/
theorem pieceHom_smul {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (g : FundamentalGroup ↥(piece C x) (pieceBase hx)) :
    pieceHom hx γ g • Piece.of (cutSet_subset_compl C hx) (qmk γ) =
      Piece.of (cutSet_subset_compl C hx) (qmk γ) :=
  mem_stabilizer_iff.1 (range_pieceHom hx γ ▸ ⟨g, rfl⟩)

/-- A fibre at a vertex, read in the piece of a name of it. -/
theorem IsVertexFibre.exists_isFibreElement {x : M} (hx : x ∈ cutSet C.collar) {γ : Path x₀ x}
    {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F (Piece.of (cutSet_subset_compl C hx) (qmk γ)) t) :
    ∃ u, IsFibreElement (pieceBase hx) u ∧ pieceHom hx γ u = t := by
  obtain ⟨x', hx', γ', hP', u', hv, hu', hτ⟩ := id ht
  obtain ⟨e, -⟩ := exists_link hx hx' hv
  have hP : Nonempty (Manifold3.SeifertFibration ↥(piece C x)) := e.symm ▸ hP'
  obtain ⟨u, hu, hfe⟩ := LowDimensionalTopology.Chambers.exists_isFibreElement
    (piece_facts hM hirr hbdM h hne hC hx).1 (F _ hP) (pieceBase hx)
  rcases ht.eq_or_inv hM hirr hbdM h hne hC (t' := pieceHom hx γ u)
    ⟨x, hx, γ, hP, u, rfl, hu, rfl⟩ with e' | e'
  · exact ⟨u, hfe, e'⟩
  · exact ⟨u⁻¹, hfe.inv, by rw [map_inv, e', inv_inv]⟩

/-- A fibre has infinite order. -/
theorem IsVertexFibre.zpow_eq_one {v : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) {m : ℤ} (hm : t ^ m = 1) : m = 0 := by
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  obtain ⟨u, hu, rfl⟩ := ht.exists_isFibreElement hM hirr hbdM h hne hC hx
  by_contra h0
  rw [← map_zpow, ← map_one (pieceHom hx γ)] at hm
  exact hu.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.2
    ⟨m, h0, pieceHom_injective hM hirr hbdM h hne hC hx γ hm⟩)

/-- A fibre fixes its vertex. -/
theorem IsVertexFibre.smul_self {v : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) : t • v = v := by
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  obtain ⟨u, -, rfl⟩ := ht.exists_isFibreElement hM hirr hbdM h hne hC hx
  exact pieceHom_smul hx γ u

/-- A power of a fibre fixes each edge at its vertex. -/
theorem IsVertexFibre.exists_zpow_fix {v a : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) (ha : (C.graph x₀).Adj v a) : ∃ m : ℤ, m ≠ 0 ∧ t ^ m • a = a := by
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  obtain ⟨u, hu, rfl⟩ := ht.exists_isFibreElement hM hirr hbdM h hne hC hx
  obtain ⟨f, -, -, hsurj, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  obtain ⟨w, rfl⟩ := hsurj a ha
  obtain ⟨m, hm, hw⟩ := hu.power_fixes w
  exact ⟨m, hm, by rw [← map_zpow, ← hequiv, hw]⟩

/-- A piece that is not virtually boundary has two squares that do not commute. -/
theorem exists_not_commute_sq_piece {x : M} (hx : x ∈ cutSet C.collar)
    (hvb : ¬ IsVirtuallyBoundary ↥(piece C x)) :
    ∃ a b : FundamentalGroup ↥(piece C x) (pieceBase hx), ¬ Commute (a * a) (b * b) := by
  obtain ⟨hX, hor, hkind, -, -⟩ := piece_facts hM hirr hbdM h hne hC hx
  by_cases hS : Nonempty (Manifold3.SeifertFibration ↥(piece C x))
  · obtain ⟨S⟩ := hS
    obtain ⟨t, -, ht⟩ := exists_isFibreElement hX S (pieceBase hx)
    have := hX.connectedSpace
    have := hX.isOrientableManifold.1.locallyPathConnectedSpace
    have : PathConnectedSpace ↥(piece C x) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨z, hz⟩ := hX.boundary_nonempty
    obtain ⟨g, hg⟩ := exists_ne_plane hvb
      (Piece.of hz (qmk (PathConnectedSpace.somePath (pieceBase hx) z)))
    exact exists_not_commute_sq hX hvb ht hg
  · have := hX.compactSpace
    have := hX.connectedSpace
    obtain ⟨H, hH⟩ := (Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hX
      (hkind.resolve_left hS)).resolve_left hS
    exact (isRigid_toralPiece hX H hH _).1

/-- **The small vertices are those of the pieces that are virtually boundary**, when no
stabiliser is commutative. -/
theorem mem_smallVertices_iff
    (hnc : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g k : FundamentalGroup M x₀,
      g • v = v ∧ k • v = v ∧ ¬ Commute g k) {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x) :
    Piece.of (cutSet_subset_compl C hx) (qmk γ) ∈ smallVertices C x₀ ↔
      IsVirtuallyBoundary ↥(piece C x) := by
  refine ⟨fun hs => ?_, fun hvb g k hg hk => ?_⟩
  · by_contra hvb
    obtain ⟨a, b, hab⟩ := exists_not_commute_sq_piece hM hirr hbdM h hne hC hx hvb
    refine hab (pieceHom_injective hM hirr hbdM h hne hC hx γ ?_)
    simpa only [map_mul] using (hs _ _ (pieceHom_smul hx γ a) (pieceHom_smul hx γ b)).eq
  · obtain ⟨g, rfl⟩ := exists_pieceHom_eq hx hg
    obtain ⟨k, rfl⟩ := exists_pieceHom_eq hx hk
    obtain ⟨a, b, ha, hb, hab⟩ := hnc (Piece.of (cutSet_subset_compl C hx) (qmk γ))
    obtain ⟨a, rfl⟩ := exists_pieceHom_eq hx ha
    obtain ⟨b, rfl⟩ := exists_pieceHom_eq hx hb
    obtain ⟨-, -, -, -, -, hsq⟩ := exists_two_planes (piece_facts hM hirr hbdM h hne hC hx).1 hvb
      ⟨a, b, fun hc => hab (hc.map (pieceHom hx γ))⟩
    simpa only [map_mul] using (hsq g k).map (pieceHom hx γ)

/-- **A piece that is not virtually boundary is Seifert fibred or hyperbolic**, and then no
element other than one fixes two planes. -/
theorem exists_hyperbolic_or_fibre {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x) :
    (∃ t, IsVertexFibre C F (Piece.of (cutSet_subset_compl C hx) (qmk γ)) t) ∨
      (∀ t, ¬ IsVertexFibre C F (Piece.of (cutSet_subset_compl C hx) (qmk γ)) t) ∧
        ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥(piece C x))ᶜ,
          H.volume < ⊤ := by
  obtain ⟨hX, -, hkind, -, -⟩ := piece_facts hM hirr hbdM h hne hC hx
  by_cases hS : Nonempty (Manifold3.SeifertFibration ↥(piece C x))
  · obtain ⟨u, hu⟩ := NormalSurfaces.TorusUniqueness.exists_isOrbitClass (F _ hS) (pieceBase hx)
    exact .inl ⟨_, x, hx, γ, hS, u, rfl, hu, rfl⟩
  refine .inr ⟨fun t ⟨x', hx', γ', hP, _, hv, _⟩ => hS ((exists_link hx hx' hv).1.symm ▸ hP), ?_⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  exact (Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hX
    (hkind.resolve_left hS)).resolve_left hS

end LowDimensionalTopology.Chambers

end
