/-
Annuli with the slope of a fibre beside a torus inside a Seifert piece.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryPiece
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Manifold3.TorusDecomposition.Proofs.SubfamilyPiece
import Canon.Manifold3.TorusDecomposition.Proofs.EssentialAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.Torus

/-!
# An annulus with the slope of a fibre beside a torus in a Seifert piece

Let the manifold be cut along a family of tori and, less finely, along a part of it.  On either
side of a torus that is not in the part, inside a Seifert piece of the coarse cut, the fine piece
has an essential annulus that leaves the torus along a loop which is a fibre up to powers in the
coarse piece.

## Main results

* `NormalSurfaces.TorusUniqueness.collarOf`: the collar of a subfamily.
* `NormalSurfaces.TorusUniqueness.isToralPiece_piece_of_subset`
* `NormalSurfaces.TorusUniqueness.exists_fibre_annulus`
* `NormalSurfaces.TorusUniqueness.homotopic_collar`
-/

noncomputable section

open Set Function Topology Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]
  {𝒰 𝒮 : Set (Set M)}

/-- The collar of a subfamily. -/
abbrev collarOf {X : Type*} {𝒰 𝒮 : Set (Set X)} (hsub : 𝒮 ⊆ 𝒰) (c : ↥(⋃₀ 𝒰) × ℝ → X) :
    ↥(⋃₀ 𝒮) × ℝ → X :=
  fun p => c (inclusion (sUnion_mono hsub) p.1, p.2)

/-- A smaller family leaves more of the manifold. -/
theorem cutSet_subset_cutSet_collarOf {X : Type*} {𝒰 𝒮 : Set (Set X)}
    (hsub : 𝒮 ⊆ 𝒰) (c : ↥(⋃₀ 𝒰) × ℝ → X) : cutSet c ⊆ cutSet (collarOf hsub c) :=
  fun _ hz ⟨_, hp, e⟩ => hz ⟨_, hp, e⟩

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- The lines of a collar move a loop of it to any height, in every set that holds them. -/
theorem homotopic_collar {A Y : Set M} {c : ↥A × ℝ → M} (hc : Continuous c)
    (δ : C(Circle, ↥A)) (hY : ∀ z t, c (δ z, t) ∈ Y) {s t : ℝ} (l l' : C(Circle, ↥Y))
    (hl : ∀ z, (l z : M) = c (δ z, s)) (hl' : ∀ z, (l' z : M) = c (δ z, t)) :
    l.Homotopic l' :=
  ⟨{ toFun := fun p => ⟨c (δ p.2, (1 - (p.1 : ℝ)) * s + (p.1 : ℝ) * t), hY _ _⟩
     continuous_toFun := (hc.comp ((δ.continuous.comp continuous_snd).prodMk (by fun_prop))
       ).subtype_mk _
     map_zero_left := fun z => Subtype.ext (by simp [hl])
     map_one_left := fun z => Subtype.ext (by simp [hl']) }⟩

/-- A fine piece inside a toral piece of the cut along a subfamily is a toral piece. -/
theorem isToralPiece_piece_of_subset (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F)
    {c : ↥(⋃₀ 𝒰) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hint : range c ⊆ (𝓡∂ 3).interior M) (hsub : 𝒮 ⊆ 𝒰) {y : M}
    (hY : IsToralPiece ↥(connectedComponentIn (cutSet (collarOf hsub c)) y))
    (hne : 𝒰.Nonempty) {q : M} (hq : q ∈ cutSet c)
    (hQY : connectedComponentIn (cutSet c) q ⊆
      connectedComponentIn (cutSet (collarOf hsub c)) y) :
    IsToralPiece ↥(connectedComponentIn (cutSet c) q) :=
  isToralPiece_piece_of_forall hfin hd hinc hc h0 hint hM hirr hne hq fun _ hz hzb =>
    nonempty_torus_of_mem_piece (hfin.subset hsub) (fun G hG => hinc G (hsub hG))
      (isOpenEmbedding_collar_restrict hc (sUnion_mono hsub)
        (isOpen_preimage_sUnion_subfamily hfin hd
          (fun G hG => TorusFamily.isCompact (hinc G hG)) hsub))
      ((range_comp_subset_range _ c).trans hint)
      (connectedComponentIn_nonempty_iff.1 ⟨_, hQY hz⟩) hY (hQY hz) hzb

/-- **An annulus with the slope of a fibre**: on either side of a torus inside a Seifert piece. -/
theorem exists_fibre_annulus (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F)
    {c : ↥(⋃₀ 𝒰) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hint : range c ⊆ (𝓡∂ 3).interior M) (hsub : 𝒮 ⊆ 𝒰) {y : M}
    (hY : IsToralPiece ↥(connectedComponentIn
      (cutSet (collarOf hsub c)) y))
    (S : SeifertFibration ↥(connectedComponentIn
      (cutSet (collarOf hsub c)) y))
    {F : Set M} (hF : F ∈ 𝒰) (hF' : F ∉ 𝒮) (x : ↥(⋃₀ 𝒰)) (hxF : (x : M) ∈ F)
    (hxy : (x : M) ∈ connectedComponentIn
      (cutSet (collarOf hsub c)) y)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (hQY : connectedComponentIn (cutSet c) (c (x, s)) ⊆ connectedComponentIn
        (cutSet (collarOf hsub c)) y)
      (a : C(Circle × I, ↥(connectedComponentIn (cutSet c) (c (x, s)))))
      (δ : C(Circle, ↥(⋃₀ 𝒰))), IsEssentialAnnulus a ∧ Injective δ ∧
        (∀ z, (a (z, 0) : M) = c (δ z, s)) ∧ (∀ z, (δ z : M) ∈ F) ∧
        IsFibreLike S ((⟨inclusion hQY, continuous_inclusion hQY⟩ :
          C(↥(connectedComponentIn (cutSet c) (c (x, s))), _)).comp (rim a 0)) := by
  have hcomp : ∀ F ∈ 𝒰, IsCompact F := fun F hF => TorusFamily.isCompact (hinc F hF)
  have hSU : IsCompact (⋃₀ 𝒰) := hfin.isCompact_sUnion hcomp
  have hq : c (x, s) ∈ cutSet c := mem_cutSet_end hc x hs
  have hqy : c (x, s) ∈ connectedComponentIn
      (cutSet (collarOf hsub c)) y :=
    (isInnerTorus_preimage_piece hfin hd hinc hc hsub h0 hint hF hF' ⟨x, hxF, hxy⟩).1
      ⟨(x, s), hxF, rfl⟩
  have hQY : connectedComponentIn (cutSet c) (c (x, s)) ⊆ connectedComponentIn
      (cutSet (collarOf hsub c)) y := by
    rw [connectedComponentIn_eq hqy]
    exact connectedComponentIn_mono _ (cutSet_subset_cutSet_collarOf hsub c)
  have hb :
      (⟨c (x, s), mem_connectedComponentIn hq⟩ : ↥(connectedComponentIn (cutSet c) (c (x, s)))) ∈
        Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) (c (x, s))) := by
    rw [manifoldBoundary_piece hSU hc hq]
    exact .inl ⟨(x, s), hs, rfl⟩
  obtain ⟨a, ha, ha0, hfa⟩ := exists_essentialAnnulus_of_injective hY S
    (isToralPiece_piece_of_subset hM hirr hfin hd hinc hc h0 hint hsub hY ⟨F, hF⟩ hq hQY)
    ⟨inclusion hQY, continuous_inclusion hQY⟩
    (fun q => Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)))
      (isPi1Injective_piece hfin hd hinc hc h0 _ q)) hb
  obtain ⟨δ, hδi, hδ, hδF⟩ := exists_rim_eq_collar hSU hc hint x hs (mem_connectedComponentIn hq) a
    ha (.inl rfl) ha0
  rw [TorusFamily.connectedComponentIn_sUnion hfin hd (fun G hG => (hcomp G hG).isClosed) hF
    (TorusFamily.isConnected (hinc F hF)).isPreconnected hxF] at hδF
  exact ⟨hQY, a, δ, ha, hδi, hδ, hδF, hfa⟩

end NormalSurfaces.TorusUniqueness

end
