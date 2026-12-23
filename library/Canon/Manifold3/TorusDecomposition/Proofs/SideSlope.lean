/-
The slope of a piece beside a torus that another family does not have.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryPiece
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Manifold3.TorusDecomposition.Proofs.PieceParallel
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeHomotopy
import Canon.Manifold3.TorusDecomposition.Proofs.SubfamilyPiece
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.FibreAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SlopeOfAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.CommonCollar
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeFibre
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus
import Canon.Manifold3.TorusDecomposition.Proofs.ProductAnnulus

/-!
# The slope beside a torus that another family does not have

Let a torus of one decomposition lie inside a Seifert piece of another one, no two of all the
tori being parallel.  Then each piece of the first decomposition at the torus has a fibration
with the slope, on the torus, of the fibre of that Seifert piece.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_hasSlope_beside`
-/

noncomputable section

open Set Function Topology Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

variable {𝒰 : Set (Set M)} {c : ↥(⋃₀ 𝒰) × ℝ → M}

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- Two loops of a torus inside a Seifert piece that are fibres there up to powers give a piece at
the torus the same slope. -/
theorem hasSlope_transfer (hcc : Continuous c) {T : Set M} {Y : Set M} (hY : IsToralPiece ↥Y)
    (hinner : IsInnerTorus (Subtype.val ⁻¹' T : Set ↥Y)) (hTY : T ⊆ Y) (hTU : T ⊆ ⋃₀ 𝒰)
    (S : SeifertFibration ↥Y) {P : Set M} {s : ℝ}
    (hP : ∀ q : ↥(⋃₀ 𝒰), (q : M) ∈ T → c (q, s) ∈ P)
    (hPb : ∀ (q : ↥(⋃₀ 𝒰)) (hq : (q : M) ∈ T),
      (⟨c (q, s), hP q hq⟩ : ↥P) ∈ Canon.manifoldBoundary 3 ↥P)
    (S' : SeifertFibration ↥P) (δ δ' : C(Circle, ↥(⋃₀ 𝒰))) (hδ : Injective δ)
    (hδ' : Injective δ') (hδT : ∀ z, (δ z : M) ∈ T) (hδT' : ∀ z, (δ' z : M) ∈ T)
    (hfl : ∀ l : C(Circle, ↥Y), (∀ z, (l z : M) = δ z) → IsFibreLike S l)
    (hfl' : ∀ l : C(Circle, ↥Y), (∀ z, (l z : M) = δ' z) → IsFibreLike S l)
    (f' : Circle → ↥P) (hf' : ∀ z, (f' z : M) = c (δ' z, s)) (hs : HasSlope S' f')
    (f : Circle → ↥P) (hf : ∀ z, (f z : M) = c (δ z, s)) : HasSlope S' f := by
  let k : C(Circle, (Subtype.val ⁻¹' T : Set ↥Y)) := ⟨fun z => ⟨⟨δ z, hTY (hδT z)⟩, hδT z⟩,
    ((continuous_subtype_val.comp δ.continuous).subtype_mk _).subtype_mk _⟩
  let k' : C(Circle, (Subtype.val ⁻¹' T : Set ↥Y)) := ⟨fun z => ⟨⟨δ' z, hTY (hδT' z)⟩, hδT' z⟩,
    ((continuous_subtype_val.comp δ'.continuous).subtype_mk _).subtype_mk _⟩
  let D : Set ↥P := {w | ∃ (q : ↥(⋃₀ 𝒰)) (_ : (q : M) ∈ T), (w : M) = c (q, s)}
  have hD : D ⊆ Canon.manifoldBoundary 3 ↥P := fun w ⟨q, hq, e⟩ =>
    (show (⟨c (q, s), hP q hq⟩ : ↥P) = w from Subtype.ext e.symm) ▸ hPb q hq
  let g : C((Subtype.val ⁻¹' T : Set ↥Y), ↥D) :=
    ⟨fun p => ⟨⟨c (⟨((p : ↥Y) : M), hTU p.2⟩, s), hP _ p.2⟩,
        ⟨⟨((p : ↥Y) : M), hTU p.2⟩, p.2, rfl⟩⟩,
      ((hcc.comp (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk
        continuous_const)).subtype_mk _).subtype_mk _⟩
  have hk := homotopic_or_of_isFibreLike hY S hinner k k'
    (fun a b h => hδ (Subtype.ext (congrArg (fun p => ((Subtype.val p : ↥Y) : M)) h :)))
    (fun a b h => hδ' (Subtype.ext (congrArg (fun p => ((Subtype.val p : ↥Y) : M)) h :)))
    (hfl _ fun _ => rfl) (hfl' _ fun _ => rfl)
  rw [show f = fun z => ((g.comp k z : ↥D) : ↥P) from funext fun z => Subtype.ext (hf z)]
  refine HasSlope.of_homotopic hD (g.comp k) (g.comp k') ?_ ?_
  · exact hk.imp (fun h => .comp (.refl g) h) fun h => by
      rw [ContinuousMap.comp_assoc]
      exact .comp (.refl g) h
  · rwa [show (fun z => ((g.comp k' z : ↥D) : ↥P)) = f' from
      funext fun z => Subtype.ext (hf' z).symm]

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A connected part of the tori at an end of the band lies in one component of a larger set. -/
theorem collar_end_mem (hc : IsOpenEmbedding c) {T : Set M} (hTc : IsPreconnected T)
    (hTU : T ⊆ ⋃₀ 𝒰) {Z : Set M} (hZ : cutSet c ⊆ Z) {x : ↥(⋃₀ 𝒰)} (hxT : (x : M) ∈ T) {y : M}
    {t : ℝ} (ht : t = 1 ∨ t = -1) (htN : c (x, t) ∈ connectedComponentIn Z y) (q : ↥(⋃₀ 𝒰))
    (hq : (q : M) ∈ T) : c (q, t) ∈ connectedComponentIn Z y := by
  have hpre : IsPreconnected (Subtype.val ⁻¹' T : Set ↥(⋃₀ 𝒰)) := by
    rwa [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hTU]
  rw [connectedComponentIn_eq htN]
  refine ((hpre.prod (isPreconnected_singleton (x := t))).image c hc.continuous.continuousOn)
    |>.subset_connectedComponentIn ⟨(x, t), ⟨hxT, rfl⟩, rfl⟩ ?_ ⟨(q, t), ⟨hq, rfl⟩, rfl⟩
  rintro _ ⟨⟨u, _⟩, ⟨-, rfl⟩, rfl⟩
  exact hZ (mem_cutSet_end hc u ht)

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A fine piece that meets no further torus, at an end over a torus of the second family, is the
whole piece of that family. -/
theorem piece_eq_of_forall_notMem (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F) (hc : IsOpenEmbedding c) {𝒯' : Set (Set M)}
    (hsub' : 𝒯' ⊆ 𝒰) (x : ↥(⋃₀ 𝒰)) {t : ℝ} (ht : t = 1 ∨ t = -1) {y : M}
    (htN : c (x, t) ∈ connectedComponentIn (cutSet (collarOf hsub' c)) y)
    (hno : ∀ (q : ↥(⋃₀ 𝒰)) (t' : ℝ), (t' = 1 ∨ t' = -1) → (q : M) ∉ ⋃₀ 𝒯' →
      c (q, t') ∉ connectedComponentIn (cutSet c) (c (x, t))) :
    connectedComponentIn (cutSet c) (c (x, t)) =
      connectedComponentIn (cutSet (collarOf hsub' c)) y := by
  rw [connectedComponentIn_eq htN]
  exact piece_eq_of_forall hfin hd hinc hc hsub' (mem_cutSet_end hc x ht) hno

/-- Unless the piece of the second family is Seifert fibred and no fine piece in it at the torus
has the group of its boundary of finite index, one of these fine pieces is all of it and is
geometrically atoroidal. -/
theorem exists_piece_eq_of_not (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯' : Set (Set M)} (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯') (hsub' : 𝒯' ⊆ 𝒰)
    (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F)
    (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M)
    (hnp : ∀ (A G W : Set M), A ∈ 𝒰 → ((G ∈ 𝒰 ∧ G ≠ A) ∨
      ∃ x ∈ (𝓡∂ 3).boundary M, G = connectedComponentIn ((𝓡∂ 3).boundary M) x) →
        ¬ IsParallelBy A G W)
    {T : Set M} (hT : T ∈ 𝒯') (x : ↥(⋃₀ 𝒰)) (hxT : (x : M) ∈ T) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hN : IsBorderedPiece ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s))))
    (hNSA : Nonempty (SeifertFibration
        ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)))) ∨
      IsAtoroidal ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s))))
    (hnot : ¬ (Nonempty (SeifertFibration
        ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)))) ∧
      ∀ t, (t = 1 ∨ t = -1) →
        c (x, t) ∈ connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)) →
          ¬ IsVirtuallyBoundary ↥(connectedComponentIn (cutSet c) (c (x, t))))) :
    ∃ t, (t = 1 ∨ t = -1) ∧
      c (x, t) ∈ connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)) ∧
      connectedComponentIn (cutSet c) (c (x, t)) =
        connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)) ∧
      IsGeomAtoroidal ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s))) := by
  have hcomp : ∀ F ∈ 𝒰, IsCompact F := fun F hF => TorusFamily.isCompact (hinc F hF)
  have hSU : IsCompact (⋃₀ 𝒰) := hfin.isCompact_sUnion hcomp
  have hTU : T ∈ 𝒰 := hsub' hT
  have hTx : connectedComponentIn (⋃₀ 𝒰) x = T := TorusFamily.connectedComponentIn_sUnion hfin hd
    (fun G hG => (hcomp G hG).isClosed) hTU (TorusFamily.isConnected (hinc T hTU)).isPreconnected
      hxT
  have hcut := cutSet_subset_cutSet_collarOf hsub' c
  have hxN := mem_connectedComponentIn (hcut (mem_cutSet_end hc x hs))
  by_cases hA : IsAtoroidal ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)))
  · have hgeo := hN.isGeomAtoroidal hA
    refine ⟨s, hs, hxN, piece_eq_of_forall_notMem hfin hd hinc hc hsub' x hs hxN
      fun q t' ht' hq hqQ => ?_, hgeo⟩
    obtain ⟨F, hF, hqF⟩ := q.2
    have hF' : F ∉ 𝒯' := fun e => hq ⟨F, e, hqF⟩
    have hqN := connectedComponentIn_mono _ hcut hqQ
    have hFN : (F ∩ connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s))).Nonempty := by
      refine ⟨q, hqF, ?_⟩
      rw [connectedComponentIn_eq hqN]
      refine (isPreconnected_range (f := fun u : ℝ => c (q, u)) (hc.continuous.comp
        (continuous_const.prodMk continuous_id))).subset_connectedComponentIn ⟨t', rfl⟩ ?_
          ⟨0, h0 q⟩
      rintro _ ⟨u, rfl⟩ ⟨p, -, he⟩
      obtain ⟨R, hR, hpR⟩ := p.1.2
      have e : (p.1 : M) = q :=
        congrArg (fun v : ↥(⋃₀ 𝒰) × ℝ => (v.1 : M)) (hc.injective he)
      exact hq ⟨R, hR, e ▸ hpR⟩
    obtain ⟨hFline, hFi⟩ := isInnerTorus_preimage_piece hfin hd hinc hc hsub' h0 hint hF hF'
      (y := c (x, s)) hFN
    obtain ⟨z, hz, W, hW⟩ := hgeo _ hFi
    obtain ⟨G, W', hG, hW'⟩ := exists_isParallelBy_of_piece (TorusFamily.finite h')
      (TorusFamily.pairwiseDisjoint h') (fun R => TorusFamily.isIncompressibleTorus_of_mem h')
      (isOpenEmbedding_collar_restrict hc (sUnion_mono hsub')
        (isOpen_preimage_sUnion_subfamily hfin hd hcomp hsub'))
      (fun v => h0 _) ((range_comp_subset_range _ c).trans hint) (hcut (mem_cutSet_end hc x hs))
      (fun v hv => hFline ⟨(⟨v, F, hF, hv⟩, 0), hv, h0 _⟩) hz hW
    exact hnp F G W' hF (hG.imp (fun hG' => ⟨hsub' hG', fun e => hF' (e ▸ hG')⟩) id) hW'
  · obtain ⟨t, ht, htN, hvb⟩ : ∃ t, (t = 1 ∨ t = -1) ∧
        c (x, t) ∈ connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)) ∧
        IsVirtuallyBoundary ↥(connectedComponentIn (cutSet c) (c (x, t))) := by
      by_contra hno
      exact hnot ⟨hNSA.resolve_right hA, fun t ht htN hv => hno ⟨t, ht, htN, hv⟩⟩
    obtain ⟨SN⟩ := hNSA.resolve_right hA
    have hQt := isToralPiece_piece_of_subset hM hirr hfin hd hinc hc h0 hint hsub'
      (hN.isToralPiece_of_seifertFibration SN) ⟨T, hTU⟩ (mem_cutSet_end hc x ht)
      ((connectedComponentIn_mono _ hcut).trans (connectedComponentIn_eq htN).superset)
    have hQb : ∀ (q : ↥(⋃₀ 𝒰)) (t' : ℝ), (t' = 1 ∨ t' = -1) →
        ∀ hq : c (q, t') ∈ connectedComponentIn (cutSet c) (c (x, t)),
          (⟨c (q, t'), hq⟩ : ↥(connectedComponentIn (cutSet c) (c (x, t)))) ∈
            Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) (c (x, t))) :=
      fun q t' ht' hq => by
        rw [manifoldBoundary_piece hSU hc (mem_cutSet_end hc x ht)]
        exact .inl ⟨(q, t'), ht', rfl⟩
    have hQeq : connectedComponentIn (cutSet c) (c (x, t)) =
        connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s)) := by
      refine piece_eq_of_forall_notMem hfin hd hinc hc hsub' x ht htN fun q t' ht' hq hqQ => ?_
      obtain ⟨p, hp, he⟩ : ∃ p : ↥(⋃₀ 𝒰) × ℝ, (p.1 : M) ∈ T ∧ c p = c (q, t') := by
        rcases hvb.product_or_connected hQt with hcon | ⟨⟨e⟩⟩
        · have hmem := hcon.isPreconnected.subset_connectedComponentIn
            (hQb x t ht (mem_connectedComponentIn (mem_cutSet_end hc x ht))) subset_rfl
            (hQb q t' ht' hqQ)
          rw [connectedComponentIn_boundary_piece hSU hc hint x ht, hTx] at hmem
          obtain ⟨p, ⟨hp, -⟩, he⟩ := hmem
          exact ⟨p, hp, he⟩
        · obtain ⟨p, ⟨hp, -⟩, he⟩ := ((exists_isParallelBy_or_ends_of_product hfin hd hinc hc h0
            hint hTU x hxT ht e).resolve_left fun ⟨G, W, hG, hW⟩ => hnp T G W hTU hG hW)
              ⟨_, hqQ⟩ (hQb q t' ht' hqQ)
          exact ⟨p, hp, he⟩
      have e : (p.1 : M) = q := congrArg (fun v : ↥(⋃₀ 𝒰) × ℝ => (v.1 : M)) (hc.injective he)
      exact hq ⟨T, hT, e ▸ hp⟩
    exact ⟨t, ht, htN, hQeq, hQeq ▸ isGeomAtoroidal_of_isVirtuallyBoundary hQt hvb⟩

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A loop of a torus whose collar lines are in a piece is a fibre up to powers there when its
copy at some height is. -/
theorem isFibreLike_middle (hcc : Continuous c) (h0 : ∀ x, c (x, 0) = x) {T Y : Set M}
    (hline : c '' {p | (p.1 : M) ∈ T} ⊆ Y) (S : SeifertFibration ↥Y) (δ : C(Circle, ↥(⋃₀ 𝒰)))
    (hδ : ∀ z, (δ z : M) ∈ T) {t : ℝ} (l : C(Circle, ↥Y)) (hl : ∀ z, (l z : M) = c (δ z, t))
    (hfl : IsFibreLike S l) (l' : C(Circle, ↥Y)) (hl' : ∀ z, (l' z : M) = δ z) :
    IsFibreLike S l' :=
  hfl.of_homotopic S (homotopic_collar hcc δ (fun z u => hline ⟨(δ z, u), hδ z, rfl⟩) l l' hl
    fun z => (hl' z).trans (h0 _).symm)

/-- A geometrically atoroidal fine piece at a torus inside a Seifert piece has one fibration with,
at each of its ends over the torus, the slope of a loop that is a fibre up to powers in the
Seifert piece. -/
theorem exists_hasSlope_fine (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F) (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M) {𝒯 : Set (Set M)}
    (hsub : 𝒯 ⊆ 𝒰) {y : M}
    (hY : IsToralPiece ↥(connectedComponentIn (cutSet (collarOf hsub c)) y))
    (S : SeifertFibration ↥(connectedComponentIn (cutSet (collarOf hsub c)) y)) {T : Set M}
    (hTU : T ∈ 𝒰) (hT' : T ∉ 𝒯) (x : ↥(⋃₀ 𝒰)) (hxT : (x : M) ∈ T)
    (hxy : (x : M) ∈ connectedComponentIn (cutSet (collarOf hsub c)) y) {t : ℝ}
    (ht : t = 1 ∨ t = -1) (hgeo : IsGeomAtoroidal ↥(connectedComponentIn (cutSet c) (c (x, t)))) :
    ∃ S' : SeifertFibration ↥(connectedComponentIn (cutSet c) (c (x, t))),
      ∀ t', (t' = 1 ∨ t' = -1) → c (x, t') ∈ connectedComponentIn (cutSet c) (c (x, t)) →
        ∃ δ : C(Circle, ↥(⋃₀ 𝒰)), Injective δ ∧ (∀ z, (δ z : M) ∈ T) ∧
          (∀ l : C(Circle, ↥(connectedComponentIn (cutSet (collarOf hsub c)) y)),
            (∀ z, (l z : M) = δ z) → IsFibreLike S l) ∧
          ∃ f : Circle → ↥(connectedComponentIn (cutSet c) (c (x, t))),
            (∀ z, (f z : M) = c (δ z, t')) ∧ HasSlope S' f := by
  have hcomp : ∀ F ∈ 𝒰, IsCompact F := fun F hF => TorusFamily.isCompact (hinc F hF)
  have hSU : IsCompact (⋃₀ 𝒰) := hfin.isCompact_sUnion hcomp
  have hTc := (TorusFamily.isConnected (hinc T hTU)).isPreconnected
  have hTx : connectedComponentIn (⋃₀ 𝒰) x = T := TorusFamily.connectedComponentIn_sUnion hfin hd
    (fun G hG => (hcomp G hG).isClosed) hTU hTc hxT
  obtain ⟨hline, hinner⟩ := isInnerTorus_preimage_piece hfin hd hinc hc hsub h0 hint hTU hT'
    ⟨x, hxT, hxy⟩
  let Y := connectedComponentIn (cutSet (collarOf hsub c)) y
  set Q := connectedComponentIn (cutSet c) (c (x, t))
  have hxQ : c (x, t) ∈ Q := mem_connectedComponentIn (mem_cutSet_end hc x ht)
  have hQb : ∀ (q : ↥(⋃₀ 𝒰)) (t' : ℝ), (t' = 1 ∨ t' = -1) → ∀ hq : c (q, t') ∈ Q,
      (⟨c (q, t'), hq⟩ : ↥Q) ∈ Canon.manifoldBoundary 3 ↥Q := fun q t' ht' hq => by
    rw [manifoldBoundary_piece hSU hc (mem_cutSet_end hc x ht)]
    exact .inl ⟨(q, t'), ht', rfl⟩
  obtain ⟨hQY, a, δ, ha, hδi, hδ, hδT, hfa⟩ :=
    exists_fibre_annulus hM hirr hfin hd hinc hc h0 hint hsub hY S hTU hT' x hxT hxy ht
  have hQt : IsToralPiece ↥Q :=
    isToralPiece_piece_of_subset hM hirr hfin hd hinc hc h0 hint hsub hY ⟨T, hTU⟩
      (mem_cutSet_end hc x ht) hQY
  obtain ⟨S', hS0, hS1⟩ := exists_hasSlope_of_isGeomAtoroidal hQt
    (manifold3IsOrientable_piece_tori hM hfin hd hinc hc (mem_cutSet_end hc x ht)) hgeo a ha
  refine ⟨S', fun t' ht' ht'Q => ?_⟩
  by_cases hteq : t' = t
  · subst hteq
    exact ⟨δ, hδi, hδT, isFibreLike_middle hc.continuous h0 hline S δ hδT _ (fun z => hδ z) hfa,
      rim a 0, hδ, hS0⟩
  obtain ⟨hQY', a', δ', ha', hδi', hδ', hδT', hfa'⟩ :=
    exists_fibre_annulus hM hirr hfin hd hinc hc h0 hint hsub hY S hTU hT' x hxT hxy ht'
  revert hQY' a'
  rw [show connectedComponentIn (cutSet c) (c (x, t')) = Q from (connectedComponentIn_eq ht'Q).symm]
  intro hQY' a' ha' hδ' hfa'
  have hflδ' := isFibreLike_middle hc.continuous h0 hline S δ' hδT' _ (fun z => hδ' z) hfa'
  refine ⟨δ', hδi', hδT', hflδ', rim a' 0, hδ', ?_⟩
  rcases hasSlope_or_isVirtuallyBoundary hQt S' a' ha' with hsl | hvb
  · exact hsl.1
  -- a product: the far rim of the first annulus is beside the second one
  have hne : (⟨c (x, t'), ht'Q⟩ : ↥Q) ∉
      connectedComponentIn (Canon.manifoldBoundary 3 ↥Q) ⟨c (x, t), hxQ⟩ := by
    rw [connectedComponentIn_boundary_piece hSU hc hint x ht]
    rintro ⟨p, ⟨-, hp⟩, he⟩
    rw [hc.injective he] at hp
    exact hteq hp
  rcases hvb.product_or_connected hQt with hcon | ⟨⟨e⟩⟩
  · exact absurd (hcon.isPreconnected.subset_connectedComponentIn (hQb x t ht hxQ) subset_rfl
      (hQb x t' ht' ht'Q)) hne
  have ha0 : a (1, 0) ∈ connectedComponentIn (Canon.manifoldBoundary 3 ↥Q) ⟨c (x, t), hxQ⟩ := by
    rw [connectedComponentIn_boundary_piece hSU hc hint x ht, hTx]
    exact ⟨(δ 1, t), ⟨hδT 1, rfl⟩, (hδ 1).symm⟩
  obtain ⟨δ₁, hδ₁i, hδ₁, hδ₁T⟩ := exists_rim_eq_collar hSU hc hint x ht' ht'Q a ha (.inr rfl)
    (ha.mem_connectedComponentIn_of_product e (hQb x t ht hxQ) (hQb x t' ht' ht'Q) hne ha0)
  rw [hTx] at hδ₁T
  refine hasSlope_transfer hc.continuous hY hinner
    (fun v hv => hline ⟨(⟨v, T, hTU, hv⟩, 0), hv, h0 _⟩) (subset_sUnion_of_mem hTU) S
    (fun q hq => collar_end_mem hc hTc (subset_sUnion_of_mem hTU) subset_rfl hxT ht' ht'Q q hq)
    (fun q hq => hQb q t' ht' _) S' δ' δ₁ hδi' hδ₁i hδT' hδ₁T hflδ' ?_ (rim a 1) hδ₁ hS1 _ hδ'
  refine isFibreLike_middle hc.continuous h0 hline S δ₁ hδ₁T
    ((⟨inclusion hQY, continuous_inclusion hQY⟩ : C(↥Q, ↥Y)).comp (rim a 1)) hδ₁ ?_
  exact hfa.of_homotopic S (.comp (.refl _) (homotopic_rim a))

/-- **The slope beside a torus.** -/
theorem exists_hasSlope_beside (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯') (hsub : 𝒯 ⊆ 𝒰) (hsub' : 𝒯' ⊆ 𝒰)
    (hcov : 𝒰 ⊆ 𝒯 ∪ 𝒯') (hd : 𝒰.PairwiseDisjoint id)
    (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M)
    (hnp : ∀ (A G W : Set M), A ∈ 𝒰 → ((G ∈ 𝒰 ∧ G ≠ A) ∨
      ∃ x ∈ (𝓡∂ 3).boundary M, G = connectedComponentIn ((𝓡∂ 3).boundary M) x) →
        ¬ IsParallelBy A G W)
    (hne : 𝒯.Nonempty) {T : Set M} (hT : T ∈ 𝒯') (hT' : T ∉ 𝒯)
    (γ : C(Circle, ↥(⋃₀ 𝒰))) (hγ : Injective γ)
    (hγT : ∀ z, (γ z : M) ∈ T) {y : M}
    (hy : y ∈ cutSet (collarOf hsub c))
    (hγy : (γ 1 : M) ∈ connectedComponentIn (cutSet (collarOf hsub c)) y)
    (S : SeifertFibration ↥(connectedComponentIn (cutSet (collarOf hsub c)) y))
    (hfl : ∀ l : C(Circle, ↥(connectedComponentIn (cutSet (collarOf hsub c)) y)),
      (∀ z, (l z : M) = γ z) → IsFibreLike S l)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ S' : SeifertFibration ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (γ 1, s))),
      ∀ s' : ℝ, (s' = 1 ∨ s' = -1) →
        c (γ 1, s') ∈ connectedComponentIn (cutSet (collarOf hsub' c)) (c (γ 1, s)) →
        ∀ f : Circle → ↥(connectedComponentIn (cutSet (collarOf hsub' c)) (c (γ 1, s))),
          (∀ z, (f z : M) = c (γ z, s')) → HasSlope S' f := by
  have hfin : 𝒰.Finite := ((TorusFamily.finite h).union (TorusFamily.finite h')).subset hcov
  have hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F := fun F hF => (hcov hF).elim
    (TorusFamily.isIncompressibleTorus_of_mem h) (TorusFamily.isIncompressibleTorus_of_mem h')
  have hcomp : ∀ F ∈ 𝒰, IsCompact F := fun F hF => TorusFamily.isCompact (hinc F hF)
  have hopen : ∀ {𝒮 : Set (Set M)} (hs : 𝒮 ⊆ 𝒰), IsOpenEmbedding (collarOf hs c) := fun hs =>
    isOpenEmbedding_collar_restrict hc (sUnion_mono hs)
      (isOpen_preimage_sUnion_subfamily hfin hd hcomp hs)
  set x : ↥(⋃₀ 𝒰) := γ 1
  have hxT : (x : M) ∈ T := hγT 1
  have hTU : T ∈ 𝒰 := hsub' hT
  have hcut := cutSet_subset_cutSet_collarOf hsub' c
  -- the torus inside the Seifert piece
  obtain ⟨hline, hinner⟩ := isInnerTorus_preimage_piece hfin hd hinc hc hsub h0 hint hTU hT'
    ⟨x, hxT, hγy⟩
  let Y := connectedComponentIn (cutSet (collarOf hsub c)) y
  have hY : IsToralPiece ↥Y := (borderedPiece_of_collar hM hirr h hne (hopen hsub) (fun q => h0 _)
    ((range_comp_subset_range _ c).trans hint) hy).1.isToralPiece_of_seifertFibration S
  -- the piece of the second family
  set N := connectedComponentIn (cutSet (collarOf hsub' c)) (c (x, s))
  have hxN : c (x, s) ∈ cutSet (collarOf hsub' c) := hcut (mem_cutSet_end hc x hs)
  obtain ⟨hN, hNSA⟩ : IsBorderedPiece ↥N ∧ (Nonempty (SeifertFibration ↥N) ∨ IsAtoroidal ↥N) :=
    borderedPiece_of_collar hM hirr h' ⟨T, hT⟩ (hopen hsub') (fun q => h0 _)
      ((range_comp_subset_range _ c).trans hint) hxN
  have hNline : ∀ t, (t = 1 ∨ t = -1) → c (x, t) ∈ N →
      ∀ q : ↥(⋃₀ 𝒰), (q : M) ∈ T → c (q, t) ∈ N := fun t ht htN q hq =>
    collar_end_mem hc (TorusFamily.isConnected (hinc T hTU)).isPreconnected
      (subset_sUnion_of_mem hTU) hcut hxT ht htN q hq
  have hNb : ∀ t, (t = 1 ∨ t = -1) → ∀ (q : ↥(⋃₀ 𝒰)), (q : M) ∈ T → ∀ hq : c (q, t) ∈ N,
      (⟨c (q, t), hq⟩ : ↥N) ∈ Canon.manifoldBoundary 3 ↥N := fun t ht q hq hqN => by
    rw [manifoldBoundary_piece ((TorusFamily.finite h').isCompact_sUnion
      fun F hF => hcomp F (hsub' hF)) (hopen hsub') hxN]
    exact .inl ⟨(⟨q, T, hT, hq⟩, t), ht, rfl⟩
  -- transfer to the given loop
  suffices key : ∃ S' : SeifertFibration ↥N, ∀ s', (s' = 1 ∨ s' = -1) → c (x, s') ∈ N →
      ∃ δ : C(Circle, ↥(⋃₀ 𝒰)), Injective δ ∧ (∀ z, (δ z : M) ∈ T) ∧
        (∀ l : C(Circle, ↥Y), (∀ z, (l z : M) = δ z) → IsFibreLike S l) ∧
        ∃ f : Circle → ↥N, (∀ z, (f z : M) = c (δ z, s')) ∧ HasSlope S' f by
    obtain ⟨S', hS'⟩ := key
    refine ⟨S', fun s' hs' hm f hf => ?_⟩
    obtain ⟨δ, hδi, hδT, hδf, f', hf', hsl⟩ := hS' s' hs' hm
    exact hasSlope_transfer hc.continuous hY hinner
      (fun v hv => hline ⟨(⟨v, T, hTU, hv⟩, 0), hv, h0 _⟩) (subset_sUnion_of_mem hTU) S
      (hNline s' hs' hm) (fun q hq => hNb s' hs' q hq _) S' γ δ hγ hδi hγT hδT hfl hδf f' hf'
      hsl f hf
  by_cases heasy : Nonempty (SeifertFibration ↥N) ∧ ∀ t, (t = 1 ∨ t = -1) → c (x, t) ∈ N →
      ¬ IsVirtuallyBoundary ↥(connectedComponentIn (cutSet c) (c (x, t)))
  · -- every fine piece takes the fibre to its annulus
    obtain ⟨⟨S'⟩, hvb⟩ := heasy
    have hNt := hN.isToralPiece_of_seifertFibration S'
    refine ⟨S', fun t ht htN => ?_⟩
    obtain ⟨hQY, a, δ, ha, hδi, hδ, hδT, hfa⟩ :=
      exists_fibre_annulus hM hirr hfin hd hinc hc h0 hint hsub hY S hTU hT' x hxT hγy ht
    have hQN : connectedComponentIn (cutSet c) (c (x, t)) ⊆ N :=
      (connectedComponentIn_mono _ hcut).trans (connectedComponentIn_eq htN).superset
    let j : C(↥(connectedComponentIn (cutSet c) (c (x, t))), ↥N) :=
      ⟨inclusion hQN, continuous_inclusion hQN⟩
    have hj : ∀ q, Injective (FundamentalGroup.map j q) := fun q =>
      Canon.fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥N, M)))
        (isPi1Injective_piece hfin hd hinc hc h0 _ q)
    have hfib := (isFibreLike_or_isVirtuallyBoundary_of_injective hNt S'
      (isToralPiece_piece_of_subset hM hirr hfin hd hinc hc h0 hint hsub hY ⟨T, hTU⟩
        (mem_cutSet_end hc x ht) hQY)
      j hj a ha).resolve_right (hvb t ht htN)
    refine ⟨δ, hδi, hδT, isFibreLike_middle hc.continuous h0 hline S δ hδT _ (fun z => hδ z) hfa,
      j.comp (rim a 0), hδ, ?_⟩
    refine hasSlope_of_isFibreLike hNt S' _ (fun u v huv => hδi ?_) (fun z => ?_) hfib
    · have h1 : c (δ u, t) = c (δ v, t) := by
        rw [← hδ, ← hδ]
        exact congrArg (fun w : ↥N => (w : M)) huv
      exact (Prod.ext_iff.1 (hc.injective h1)).1
    · convert hNb t ht (δ z) (hδT z) (hNline t ht htN _ (hδT z)) using 1
      exact Subtype.ext (hδ z)
  -- otherwise a fine piece is the whole piece and atoroidal
  obtain ⟨t, ht, -, hQeq, hgeo⟩ := exists_piece_eq_of_not hM hirr h' hsub' hfin hd hinc hc
    h0 hint hnp hT x hxT hs hN hNSA heasy
  replace hQeq : connectedComponentIn (cutSet c) (c (x, t)) = N := hQeq
  replace hgeo : IsGeomAtoroidal ↥N := hgeo
  rw [← hQeq] at hgeo ⊢
  exact exists_hasSlope_fine hM hirr hfin hd hinc hc h0 hint hsub hY S hTU hT' x hxT hγy ht
    hgeo

end NormalSurfaces.TorusUniqueness

end
