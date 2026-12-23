/-
The pieces of a marked surface are compact subsurfaces with open collars.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.GraphMarking.Support

/-!
# Pieces of a marked surface as subsurfaces

A piece of a marked surface is a component of the surface cut along some curves of the marking.
It is an open set, and two of its ends may lie along one curve, so that its closure may be a
surface of another type, even the whole surface.  The piece itself contains a compact subsurface
whose genus is that of the piece and whose boundary circles are as many as the ends of the piece,
and the rest of the piece consists of open annuli, one at each end.

## Main results

* `RefinedNotions.Markings.exists_isCompact_isOfType`: for pants decompositions with seams;
* `RefinedNotions.Markings.exists_compactSubsurface`: for markings by triangles.
-/

open scoped Manifold ContDiff
open Set Topology Surface BordismPresentation.Markings

namespace RefinedNotions.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- **A piece of genus `g` with `b` ends contains a compact subsurface of genus `g` with `b`
boundary circles**, and the rest of it is made of `b` open annuli.  This holds also when two ends
of the piece lie along one curve of the marking. -/
theorem exists_isCompact_isOfType {M : Surface.Marking X} {U : Set S} (hU : M.IsAdapted U)
    {g b : ℕ} (h : IsOfType U g 0 b) :
    ∃ K ⊆ U, IsCompact K ∧ IsOfType K g b 0 ∧
      ∃ f : Fin b × {z : ℂ // 1 < ‖z‖ ∧ ‖z‖ < 6 / 5} → S, IsOpenEmbedding f ∧ range f = U \ K := by
  have := X.t2Space
  obtain ⟨g', T, hT, -⟩ := exists_isCore hU
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType h (hT.isOfType_piece hU)
  have hout : ∀ s ∈ T, IsOuter U s := fun s hs => (hT.mem_iff s).1 hs
  let s : Fin T.card → Side M := fun i => T.equivFin.symm i
  have hs : ∀ i, s i ∈ T := fun i => (T.equivFin.symm i).2
  have hband : ∀ z : {z : ℂ // 1 < ‖z‖ ∧ ‖z‖ < 6 / 5}, (z : ℂ) ∈ band := fun z => z.2
  refine ⟨core M U, core_subset, isCompact_iff_compactSpace.2 hT.isOfType.compactSpace,
    hT.isOfType, fun p => sideMap (s p.1) p.2, ?_, ?_⟩
  · refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun i => ?_) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => ?_)
    · exact (continuousOn_sideMap (s i)).comp_continuous continuous_subtype_val
        fun z => band_subset_closedBand (hband z)
    · rintro ⟨i, z⟩ ⟨j, w⟩ hzw
      obtain ⟨hst, e⟩ := eq_of_sideMap_eq (band_subset_closedBand (hband z))
        (band_subset_closedBand (hband w)) z.2.1 hzw
      exact Prod.ext (T.equivFin.symm.injective (Subtype.ext hst)) (Subtype.ext e)
    · rintro _ ⟨O, hO, rfl⟩
      have hb : O ∩ band ⊆ closedBand := inter_subset_right.trans band_subset_closedBand
      have hOb : IsOpen (O ∩ band) := hO.inter
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
      convert isOpen_image_of_injOn hOb ((continuousOn_sideMap (s i)).mono hb)
        ((injOn_sideMap (s i)).mono hb) fun w hw =>
          (s i).1.2.isPlanarAt (sideMap_mem (s i) hw.2.1 (hb hw).2) using 1
      ext x
      exact ⟨fun ⟨z, hz, hx⟩ => ⟨z, ⟨hz, z.2⟩, hx⟩, fun ⟨w, hw, hx⟩ => ⟨⟨w, hw.2⟩, hw.1, hx⟩⟩
  · ext x
    constructor
    · rintro ⟨⟨i, z⟩, rfl⟩
      exact ⟨(hout _ (hs i)).1 (image_band_subset _ ⟨z, z.2, rfl⟩),
        fun hK => (mem_core.1 hK).2 _ (hout _ (hs i)) ⟨z, z.2, rfl⟩⟩
    · rintro ⟨hxU, hx⟩
      rw [mem_core] at hx
      push Not at hx
      obtain ⟨t, ht, w, hw, rfl⟩ := hx hxU
      refine ⟨(T.equivFin ⟨t, (hT.mem_iff t).2 ht⟩, ⟨w, hw⟩), ?_⟩
      simp [s]

/-- **A subsurface made of pieces of a marking by triangles** contains a compact subsurface of its
genus with as many boundary circles as it has ends, and the rest of it is made of open annuli, one
at each end.  Two of its ends may lie along one curve of the marking. -/
theorem exists_compactSubsurface (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) {M : FurtherTheory.Marking X FurtherTheory.IsPantsTriangle} {U : Set S}
    (hU : M.IsAdapted U) {h b : ℕ} (hUb : IsOfType U h 0 b) :
    ∃ K ⊆ U, IsCompact K ∧ IsOfType K h b 0 ∧
      ∃ f : Fin b × {z : ℂ // 1 < ‖z‖ ∧ ‖z‖ < 6 / 5} → S, IsOpenEmbedding f ∧ range f = U \ K :=
  exists_isCompact_isOfType (M := (FurtherTheory.Marking.seamEquiv hS hgn).symm M) hU hUb

end RefinedNotions.Markings
