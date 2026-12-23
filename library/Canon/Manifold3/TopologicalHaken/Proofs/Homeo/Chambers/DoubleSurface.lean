/-
The preimage of a least mirror surface in a double and the pieces beside it.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.AnnulusInjective
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ClosedInjective
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorLeastKind
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TopologicalPiece

/-!
# The preimage of a least surface

When edge stabilisers are abelian a least mirror surface consists of annuli and tori, so its
preimage in the double consists of tori, which are injective on fundamental groups; the pieces
beside them are toral pieces.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.exists_doubled_tori`: the preimage.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.piece_facts`: the pieces.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open Canon (TwoSidedCut manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (IsToralPiece cutSet)

namespace LowDimensionalTopology.Chambers

/-- A manifold without boundary has charts in Euclidean space. -/
theorem exists_chartedSpace_of_boundary_eq_empty {M : Type*} [TopologicalSpace M]
    (hbd : manifoldBoundary 3 M = ∅) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) := by
  have h : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
    fun x => show x ∈ Canon.manifoldInterior 3 M by
      rw [Canon.manifoldBoundary_eq_empty_iff.1 hbd]
      exact mem_univ x
  choose ch hch using h
  exact ⟨{
    atlas := range ch
    chartAt := ch
    mem_chart_source := hch
    chart_mem_atlas := mem_range_self }⟩

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {x₀ : X} {V : Type*} [MulAction (FundamentalGroup X x₀) V] {T : SimpleGraph V}
  {B : BoundarySets x₀ V}

namespace MirrorSurface

variable {S : MirrorSurface T B} (hS : S.IsLeast) (D : Doubling X M)
  (hseam : D.seam = manifoldBoundary 3 X) (hbdM : manifoldBoundary 3 M = ∅)
  (hirrM : Manifold3.IsIrreducible M) (hirr : Canon.IsIrreducible X)
  (hor : Canon.IsOrientableManifold 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
  (hnc : ∀ x : manifoldBoundary 3 X, ¬ IsCyclic (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range)
  (hab : ∀ e : V × V, T.Adj e.1 e.2 → ∀ g g' : FundamentalGroup X x₀, g • e = e → g' • e = e →
    Commute g g')
include hS hseam hbdM hirrM hirr hor hbinj hnc hab

omit [CompactSpace M] in
/-- **The preimage of a least surface** consists of tori and is injective on fundamental
groups. -/
theorem IsLeast.exists_doubled_tori {C : TwoSidedCut X} (hC : C.surface = S.surface)
    (hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam) :
    (∀ y : (D.doubledCut hCs).surface, ∃ κ : Circle × Circle → (D.doubledCut hCs).surface,
      IsOpenEmbedding κ ∧ y ∈ range κ) ∧ IsPi1Injective (D.doubledCut hCs).surface := by
  obtain ⟨_⟩ := exists_chartedSpace_of_boundary_eq_empty hbdM
  set A := (D.doubledCut hCs).surface with hA
  have key : ∀ y : A, (∃ κ : Circle × Circle → A, IsOpenEmbedding κ ∧ y ∈ range κ) ∧
      ∃ L ⊆ A, IsClopen (Subtype.val ⁻¹' L : Set A) ∧ (y : M) ∈ L ∧ IsPi1Injective L := by
    intro y
    have hy₀ : D.fold (y : M) ∈ S.surface := hC.subset y.2
    set a := connectedComponentIn S.surface (D.fold (y : M)) with ha
    have haS : a ⊆ C.surface := (connectedComponentIn_subset _ _).trans hC.symm.subset
    obtain ⟨hacl, hrest⟩ := S.isSurface.isClosed_component (D.fold (y : M))
    have hLA : D.fold ⁻¹' a ⊆ A := preimage_mono haS
    have hopen : IsOpen (Subtype.val ⁻¹' (D.fold ⁻¹' a) : Set A) := by
      convert ((hrest.preimage D.fold.continuous).preimage
        (continuous_subtype_val (p := (· ∈ A)))).isOpen_compl using 1
      ext z
      exact ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨hC.subset z.2, h'⟩⟩
    have hclop : IsClopen (Subtype.val ⁻¹' (D.fold ⁻¹' a) : Set A) :=
      ⟨(hacl.preimage D.fold.continuous).preimage continuous_subtype_val, hopen⟩
    have hya : (y : M) ∈ D.fold ⁻¹' a := mem_connectedComponentIn hy₀
    rcases hS.exists_annulus_or_torus hirr hor hbinj hab hy₀ with
      ⟨j, hj, hrange, hrim⟩ | ⟨hdis, ⟨τ⟩⟩
    · -- an annulus doubles to one torus
      obtain ⟨h, hh, hhr, -⟩ := D.exists_torus_preimage j hj (by rw [hseam]; exact hrim)
      rw [hrange] at hhr
      have hm : ∀ p, h p ∈ A := fun p => hLA (hhr.le (mem_range_self p))
      refine ⟨⟨fun p => ⟨h p, hm p⟩, ⟨hh.codRestrict _ hm, ?_⟩, ?_⟩, _, hLA, hclop, hya,
        hS.isPi1Injective_preimage D hseam hirrM hnc hy₀ j hj hrange hrim⟩
      · convert hopen using 1
        ext z
        exact ⟨fun ⟨p, hp⟩ => hhr.le ⟨p, congrArg Subtype.val hp⟩,
          fun hz => (hhr.ge hz).imp fun p hp => Subtype.ext hp⟩
      · exact (hhr.ge hya).imp fun p hp => Subtype.ext hp
    · -- a torus doubles to two
      have hds : Disjoint a D.seam := hseam ▸ hdis
      obtain ⟨b, x, hx⟩ := D.exists_copy (y : M)
      have hxa : x ∈ a := by
        have : D.fold (y : M) ∈ a := hya
        rwa [← hx, D.fold_copy] at this
      let h : Circle × Circle → M := fun p => D.copy b (τ.symm p)
      have hh : IsEmbedding h :=
        (((D.copy b).continuous.isClosedEmbedding fun x x' e => by
          simpa [D.fold_copy] using congrArg D.fold e).isEmbedding.comp
            IsEmbedding.subtypeVal).comp τ.symm.isEmbedding
      have hm : ∀ p, h p ∈ A := fun p => hLA (by
        show D.fold (D.copy b _) ∈ a
        rw [D.fold_copy]
        exact (τ.symm p).2)
      refine ⟨⟨fun p => ⟨h p, hm p⟩, ⟨hh.codRestrict _ hm, ?_⟩,
        τ ⟨x, hxa⟩, Subtype.ext (by simp [h, hx])⟩, _, hLA, hclop, hya,
        D.isPi1Injective_preimage_of_disjoint (IsPi1Injective.connectedComponentIn
          S.isPi1Injective _) hds⟩
      convert hopen.inter (((D.isClosed_range_copy (!b)).preimage
        (continuous_subtype_val (p := (· ∈ A)))).isOpen_compl) using 1
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        refine ⟨?_, fun ⟨x', hx'⟩ => Bool.not_ne_self b
          (D.eq_of_copy_eq hx'.symm (disjoint_left.1 hds (τ.symm p).2)).symm⟩
        show D.fold (D.copy b _) ∈ a
        rw [D.fold_copy]
        exact (τ.symm p).2
      · rintro ⟨hza, hzb⟩
        obtain ⟨b', x', hz⟩ := D.exists_copy (z : M)
        obtain rfl : b' = b := by
          by_contra hne
          exact hzb ⟨x', by rw [← Bool.eq_not.2 hne]; exact hz⟩
        have hxa' : x' ∈ a := by
          have : D.fold (z : M) ∈ a := hza
          rwa [← hz, D.fold_copy] at this
        exact ⟨τ ⟨x', hxa'⟩, Subtype.ext (by simp [h, hz])⟩
  exact ⟨fun y => (key y).1,
    NormalSurfaces.TorusUniqueness.isPi1Injective_of_forall_isClopen fun y hy => (key ⟨y, hy⟩).2⟩

/-- **The pieces beside the preimage of a least surface** are toral pieces. -/
theorem IsLeast.piece_facts [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M]
    (horM : Canon.IsOrientableManifold 3 M) {C : TwoSidedCut X} (hC : C.surface = S.surface)
    (hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam)
    (hne : S.surface.Nonempty) {x : M} (hx : x ∈ cutSet (D.doubledCut hCs).collar) :
    IsToralPiece ↥(piece (D.doubledCut hCs) x) ∧
      manifoldBoundary 3 ↥(piece (D.doubledCut hCs) x) =
        Subtype.val ⁻¹' ((D.doubledCut hCs).collar '' {p | p.2 = 1 ∨ p.2 = -1}) ∧
      IsPi1Injective (piece (D.doubledCut hCs) x) := by
  obtain ⟨htor, hinj⟩ :=
    hS.exists_doubled_tori D hseam hbdM hirrM hirr hor hbinj hnc hab hC hCs
  obtain ⟨s, hs⟩ := hne
  exact piece_facts_of_tori htor hinj hbdM horM
    (hirrM.toOther (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace))
    ⟨D.copy false s, by
      show D.fold (D.copy false s) ∈ C.surface
      rw [D.fold_copy, hC]
      exact hs⟩ hx

end MirrorSurface

end LowDimensionalTopology.Chambers

end
