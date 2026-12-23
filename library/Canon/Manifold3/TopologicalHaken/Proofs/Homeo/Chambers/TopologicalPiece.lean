/-
The pieces of a closed manifold beside a collared union of injective tori.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceEdges
import Canon.Manifold3.TorusDecomposition.Proofs.BorderedPiece
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily

/-!
# Pieces beside injective tori

A collared set of a closed manifold made of tori that are injective on fundamental groups cuts an
irreducible orientable manifold into toral pieces, bounded by the ends of the band and injective
on fundamental groups.  No smooth structure is needed.

## Main results

* `LowDimensionalTopology.Chambers.piece_facts_of_tori`: the properties of the pieces.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold
open Canon (TwoSidedCut manifoldBoundary)
open NormalSurfaces.TorusUniqueness (IsToralPiece cutSet)

namespace LowDimensionalTopology.Chambers

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] {C : TwoSidedCut M}

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] in
/-- The pushed torus at a height is open and closed among the ends. -/
theorem isClopen_range_end {κ : Circle × Circle → C.surface} (hκ : IsOpenEmbedding κ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : IsClopen (Subtype.val ⁻¹' (range fun p => C.collar (κ p, σ)) :
      Set ↥(C.collar '' {p | p.2 = 1 ∨ p.2 = -1})) := by
  have hg : Continuous fun p => C.collar (κ p, σ) :=
    C.isOpenEmbedding.continuous.comp (hκ.continuous.prodMk continuous_const)
  refine ⟨(isCompact_range hg).isClosed.preimage continuous_subtype_val, ?_⟩
  convert (C.isOpenEmbedding.isOpenMap _ (hκ.isOpen_range.prod
    (isOpen_Ioo (a := σ - 1) (b := σ + 1)))).preimage
      (continuous_subtype_val (p := (· ∈ C.collar '' {p | p.2 = 1 ∨ p.2 = -1}))) using 1
  ext ⟨_, ⟨s, τ⟩, hτ, rfl⟩
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp (C.isOpenEmbedding.injective hp)
    exact ⟨_, ⟨mem_range_self p, by constructor <;> linarith⟩, rfl⟩
  · rintro ⟨⟨s', τ'⟩, ⟨⟨p, rfl⟩, hτ'⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp (C.isOpenEmbedding.injective h)
    refine ⟨p, congrArg C.collar (Prod.ext rfl ?_)⟩
    rcases hσ with rfl | rfl <;> rcases hτ with h | h <;> simp only at h ⊢ <;>
      linarith [hτ'.1, hτ'.2]

variable (htor : ∀ y : C.surface, ∃ κ : Circle × Circle → C.surface,
    IsOpenEmbedding κ ∧ y ∈ range κ)
  (hinj : Canon.IsPi1Injective C.surface)
include htor hinj

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] in
/-- Each end point lies in an injective torus of the ends that is open and closed there. -/
theorem exists_end_torus {z : M} (hz : z ∈ C.collar '' {p | p.2 = 1 ∨ p.2 = -1}) :
    ∃ g : C(Circle × Circle, M), IsEmbedding g ∧ z ∈ range g ∧
      range g ⊆ C.collar '' {p | p.2 = 1 ∨ p.2 = -1} ∧
      IsClopen (Subtype.val ⁻¹' range g : Set ↥(C.collar '' {p | p.2 = 1 ∨ p.2 = -1})) ∧
      ∀ p, Injective (FundamentalGroup.map g p) := by
  obtain ⟨⟨s, σ⟩, hσ, rfl⟩ := hz
  obtain ⟨κ, hκ, p₀, rfl⟩ := htor s
  let level : ℝ → C(Circle × Circle, M) := fun t => ⟨fun p => C.collar (κ p, t),
    C.isOpenEmbedding.continuous.comp (hκ.continuous.prodMk continuous_const)⟩
  refine ⟨level σ, C.isOpenEmbedding.isEmbedding.comp
    ((isEmbedding_prodMkLeft σ).comp hκ.isEmbedding), ⟨p₀, rfl⟩,
    range_subset_iff.2 fun p => ⟨(κ p, σ), hσ, rfl⟩, isClopen_range_end hκ hσ, fun p => ?_⟩
  have hhom : (level 0).Homotopic (level σ) := ⟨{
    toFun := fun u => C.collar (κ u.2, (u.1 : ℝ) * σ)
    continuous_toFun := C.isOpenEmbedding.continuous.comp
      ((hκ.continuous.comp continuous_snd).prodMk (by fun_prop))
    map_zero_left := fun k => by simp [level]
    map_one_left := fun k => by simp [level] }⟩
  refine Canon.fundamentalGroup_map_injective_of_homotopic hhom
    (NormalSurfaces.TorusUniqueness.injective_map_of_isPi1Injective_range
      (f := level 0) (C.isOpenEmbedding.isEmbedding.comp
        ((isEmbedding_prodMkLeft (0 : ℝ)).comp hκ.isEmbedding)) ?_ p)
  have hr : range (level 0) = connectedComponentIn C.surface (κ p₀ : M) := by
    have h0 : ⇑(level 0) = Subtype.val ∘ κ := funext fun p => C.collar_zero (κ p)
    rw [h0, range_comp, connectedComponentIn_eq_image (κ p₀).2]
    refine congrArg _ (Subset.antisymm
      ((isPreconnected_range hκ.continuous).subset_connectedComponent
      ⟨p₀, rfl⟩) (IsClopen.connectedComponent_subset
        ⟨(isCompact_range hκ.continuous).isClosed, hκ.isOpen_range⟩ ⟨p₀, rfl⟩))
  rw [hr]
  exact hinj.connectedComponentIn _

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [CompactSpace M] hinj in
/-- Such a surface has no boundary. -/
theorem manifoldInterior_surface : Canon.manifoldInterior 2 ↥C.surface = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨κ, hκ, k, rfl⟩ := htor y
  have : Nonempty (Circle × Circle) := ⟨k⟩
  exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff (n := 2)
    (hκ.toOpenPartialHomeomorph κ) (x := k) (by simp)).1
    (Canon.manifoldInterior_torus ▸ mem_univ k)

variable [ConnectedSpace M]

/-- **The pieces beside injective tori** of a closed irreducible orientable manifold are toral
pieces, bounded by the ends of the band and injective on fundamental groups. -/
theorem piece_facts_of_tori (hbdM : manifoldBoundary 3 M = ∅)
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M)
    (hne : C.surface.Nonempty) {x : M} (hx : x ∈ cutSet C.collar) :
    IsToralPiece ↥(piece C x) ∧
      manifoldBoundary 3 ↥(piece C x) =
        Subtype.val ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}) ∧
      Canon.IsPi1Injective (piece C x) := by
  classical
  open NormalSurfaces.TorusUniqueness in
  have hsurf := manifoldInterior_surface htor
  have hS := C.isCompact
  have hc := C.isOpenEmbedding
  set E := C.collar '' {p : C.surface × ℝ | p.2 = 1 ∨ p.2 = -1} with hE
  set P := piece C x with hP
  have hPc : IsClosed P := NormalSurfaces.TorusUniqueness.isClosed_piece hc hx
  have hbP : manifoldBoundary 3 P = Subtype.val ⁻¹' E :=
    (NormalSurfaces.TorusUniqueness.manifoldBoundary_piece hS hc hx).trans (by
      rw [← Canon.manifoldBoundary_eq_boundary, hbdM, union_empty])
  have hinjP : Canon.IsPi1Injective P :=
    NormalSurfaces.TorusUniqueness.isPi1Injective_piece_of_collar hS hinj hc C.collar_zero x
  have hEcut : E ⊆ cutSet C.collar := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    rw [hc.injective hqp] at hq
    rcases hp with h | h <;> rw [mem_ofPred_eq, h] at hq <;> simp at hq
  -- the torus of the boundary through a point
  have hcomp : ∀ y : P, (y : M) ∈ E → ∃ g : C(Circle × Circle, M), IsEmbedding g ∧
      range g ⊆ E ∩ P ∧ (∀ p, Injective (FundamentalGroup.map g p)) ∧
      Subtype.val '' connectedComponentIn (manifoldBoundary 3 P) y = range g := by
    intro y hy
    obtain ⟨g, hge, hyg, hgE, hgc, hgi⟩ := exists_end_torus htor hinj hy
    have hgP : range g ⊆ P := by
      rw [hP, piece, connectedComponentIn_eq y.2]
      exact (isPreconnected_range g.continuous).subset_connectedComponentIn hyg
        (hgE.trans hEcut)
    refine ⟨g, hge, subset_inter hgE hgP, hgi, ?_⟩
    rw [hbP, NormalSurfaces.TorusUniqueness.image_connectedComponentIn_preimage hy,
      NormalSurfaces.TorusUniqueness.connectedComponentIn_eq_of_isClopen
        (subset_inter hgE hgP) ?_ hyg,
      (isPreconnected_range g.continuous).connectedComponentIn hyg]
    exact hgc.preimage (continuous_inclusion inter_subset_left)
  have hball : ∀ z ∈ E, ∀ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f →
      ¬ connectedComponentIn E z ⊆ range f := fun z hz f hf hsub => by
    obtain ⟨g, -, hzg, hgE, -, hgi⟩ := exists_end_torus htor hinj hz
    exact NormalSurfaces.TorusUniqueness.not_range_subset_ball hgi hf
      (((isPreconnected_range g.continuous).subset_connectedComponentIn hzg hgE).trans hsub)
  obtain ⟨y, hyE⟩ : ∃ y : P, (y : M) ∈ E := by
    by_contra hE0
    push Not at hE0
    have huniv : P = univ := IsClopen.eq_univ ⟨hPc, isOpen_iff_mem_nhds.2 fun z hz =>
      NormalSurfaces.TorusUniqueness.mem_nhds_piece hS hc hx hz (hE0 ⟨z, hz⟩)⟩
      ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨s, hs⟩ := hne
    exact connectedComponentIn_subset _ x
      (huniv ▸ mem_univ (C.collar (⟨s, hs⟩, 0)) : C.collar (⟨s, hs⟩, 0) ∈ P)
      ⟨(⟨s, hs⟩, 0), by norm_num, rfl⟩
  have hB : NormalSurfaces.TorusUniqueness.IsBorderedPiece ↥P :=
    { compactSpace := isCompact_iff_compactSpace.1 hPc.isCompact
      connectedSpace := isConnected_iff_connectedSpace.1
        (isConnected_connectedComponentIn_iff.2 hx)
      isOrientableManifold :=
        NormalSurfaces.TorusUniqueness.isOrientableManifold_piece hS hc hx hsurf hor
      isIrreducible :=
        NormalSurfaces.TorusUniqueness.isIrreducible_piece hS hc hx hsurf hirr hball
      exists_torus := by
        obtain ⟨g, hge, hgEP, hgi, -⟩ := hcomp y hyE
        let j : C(Circle × Circle, P) :=
          ⟨fun p => ⟨g p, (hgEP (mem_range_self p)).2⟩, g.continuous.subtype_mk _⟩
        exact ⟨j, .of_comp j.continuous continuous_subtype_val (hge : IsEmbedding g),
          fun p => hbP.superset (hgEP (mem_range_self p)).1,
          fun p => Canon.fundamentalGroup_map_injective_of_comp
            (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(P, M))) (hgi p)⟩ }
  refine ⟨hB.isToralPiece fun z hz => ?_, hbP, hinjP⟩
  obtain ⟨g, hge, -, -, hg⟩ := hcomp z (hbP.subset hz)
  exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
    ((Homeomorph.setCongr hg).trans hge.toHomeomorph.symm)⟩

end LowDimensionalTopology.Chambers

end
