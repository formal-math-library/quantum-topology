import Canon.Lemmas.Port.Manifold.Cylinder.Gluing
import Canon.Lemmas.Port.Manifold.Morse
import Canon.Lemmas.Port.Notions.TQFT.UnorientedBordism

/-!
# Pieces of manifolds

A piece of a manifold `M` on the collar model, not necessarily compact, is a compact subset with
collars, read in `M`, of the two halves of its boundary; away from their zero sections it is open
in `M`. A piece is a manifold with boundary and its inclusion into `M` is smooth. No orientations
are used.

## Main definitions

* `SmoothPiece M A B`: a piece of `M` with ends `A` and `B`.
* `SmoothPiece.toUnorientedBordism`: the piece as a bordism without orientation.
-/

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Port

variable {d : ℕ}

/-- A piece of `M` with ends `A` and `B`: a compact subset with collars of `A` and `B` in it, open
in `M` and free of boundary points of `M` away from the two zero sections, the collars being
smooth and local diffeomorphisms off their zero sections. -/
structure SmoothPiece (M : Type) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    (A B : Type) [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A]
    [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B] where
  /-- The underlying subset. -/
  carrier : Set M
  /-- The collar of the incoming boundary, read in `M`. -/
  inMap : A × EuclideanHalfSpace 1 → M
  /-- The collar of the outgoing boundary, read in `M`. -/
  outMap : B × EuclideanHalfSpace 1 → M
  isCompact_carrier : IsCompact carrier
  inMap_mem : ∀ p, inMap p ∈ carrier
  outMap_mem : ∀ p, outMap p ∈ carrier
  isOpenEmbedding_inMap : IsOpenEmbedding fun p ↦ (⟨inMap p, inMap_mem p⟩ : carrier)
  isOpenEmbedding_outMap : IsOpenEmbedding fun p ↦ (⟨outMap p, outMap_mem p⟩ : carrier)
  contMDiff_inMap : ContMDiff (collarModel d) (collarModel d) ∞ inMap
  contMDiff_outMap : ContMDiff (collarModel d) (collarModel d) ∞ outMap
  isLocalDiffeomorphAt_inMap : ∀ p, 0 < Manifold.halfLineCoord p.2 →
    IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ inMap p
  isLocalDiffeomorphAt_outMap : ∀ p, 0 < Manifold.halfLineCoord p.2 →
    IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ outMap p
  disjoint_maps : Disjoint (range inMap) (range outMap)
  isOpen_inner : IsOpen (carrier \ (inMap '' {p | p.2 = 0} ∪ outMap '' {p | p.2 = 0}))
  isInteriorPoint : ∀ w ∈ carrier \ (inMap '' {p | p.2 = 0} ∪ outMap '' {p | p.2 = 0}),
    (collarModel d).IsInteriorPoint w

namespace SmoothPiece

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B]
  (P : SmoothPiece (d := d) M A B)

/-- The piece as a space. -/
def Space : Type := P.carrier

instance : TopologicalSpace P.Space := inferInstanceAs (TopologicalSpace P.carrier)

instance [T2Space M] : T2Space P.Space := inferInstanceAs (T2Space P.carrier)

instance : CompactSpace P.Space :=
  isCompact_iff_compactSpace.1 P.isCompact_carrier

/-- The inclusion of a piece. -/
def val (q : P.Space) : M := Subtype.val q

theorem val_injective : Injective P.val := Subtype.val_injective

theorem continuous_val : Continuous P.val := continuous_subtype_val

theorem val_mem (q : P.Space) : P.val q ∈ P.carrier := Subtype.property q

theorem range_val : range P.val = P.carrier := Subtype.range_coe

/-- The collar of the incoming boundary in the piece. -/
def inIncl (p : A × EuclideanHalfSpace 1) : P.Space := ⟨P.inMap p, P.inMap_mem p⟩

/-- The collar of the outgoing boundary in the piece. -/
def outIncl (p : B × EuclideanHalfSpace 1) : P.Space := ⟨P.outMap p, P.outMap_mem p⟩

theorem injective_inMap : Injective P.inMap :=
  P.val_injective.comp P.isOpenEmbedding_inMap.injective

theorem injective_outMap : Injective P.outMap :=
  P.val_injective.comp P.isOpenEmbedding_outMap.injective

/-- The points of a piece away from the two zero sections. -/
def inner : Opens M :=
  ⟨P.carrier \ (P.inMap '' {p | p.2 = 0} ∪ P.outMap '' {p | p.2 = 0}), P.isOpen_inner⟩

theorem inMap_notMem_inner_iff {p : A × EuclideanHalfSpace 1} :
    P.inMap p ∉ P.inner ↔ p.2 = 0 := by
  refine ⟨fun h ↦ ?_, fun h h' ↦ h'.2 (.inl ⟨p, h, rfl⟩)⟩
  by_contra h0
  refine h ⟨P.inMap_mem p, ?_⟩
  rintro (⟨q, hq, hqp⟩ | ⟨q, -, hqp⟩)
  · exact h0 (P.injective_inMap hqp ▸ hq)
  · exact disjoint_left.1 P.disjoint_maps ⟨p, rfl⟩ ⟨q, hqp⟩

theorem outMap_notMem_inner_iff {p : B × EuclideanHalfSpace 1} :
    P.outMap p ∉ P.inner ↔ p.2 = 0 := by
  refine ⟨fun h ↦ ?_, fun h h' ↦ h'.2 (.inr ⟨p, h, rfl⟩)⟩
  by_contra h0
  refine h ⟨P.outMap_mem p, ?_⟩
  rintro (⟨q, -, hqp⟩ | ⟨q, hq, hqp⟩)
  · exact disjoint_left.1 P.disjoint_maps ⟨q, hqp⟩ ⟨p, rfl⟩
  · exact h0 (P.injective_outMap hqp ▸ hq)

theorem inMap_coord_pos {p : A × EuclideanHalfSpace 1} (h : P.inMap p ∈ P.inner) :
    0 < Manifold.halfLineCoord p.2 :=
  (Manifold.halfLineCoord_nonneg _).lt_of_ne fun h0 ↦
    P.inMap_notMem_inner_iff.2 (Manifold.halfLineCoord_eq_zero.1 h0.symm) h

theorem outMap_coord_pos {p : B × EuclideanHalfSpace 1} (h : P.outMap p ∈ P.inner) :
    0 < Manifold.halfLineCoord p.2 :=
  (Manifold.halfLineCoord_nonneg _).lt_of_ne fun h0 ↦
    P.outMap_notMem_inner_iff.2 (Manifold.halfLineCoord_eq_zero.1 h0.symm) h

/-- The inner points as points of the piece. -/
def innerIncl (w : P.inner) : P.Space := ⟨w.1, w.2.1⟩

theorem isOpenEmbedding_innerIncl : IsOpenEmbedding P.innerIncl := by
  refine ⟨(IsEmbedding.of_comp_iff (g := P.val) IsEmbedding.subtypeVal).1 IsEmbedding.subtypeVal,
    ?_⟩
  have : range P.innerIncl = P.val ⁻¹' (P.inner : Set M) := by
    ext q
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hq ↦ ⟨⟨P.val q, hq⟩, rfl⟩⟩
  rw [this]
  exact P.inner.isOpen.preimage P.continuous_val

/-- The three parts of a piece. -/
def cover : (P.inner ⊕ (A × EuclideanHalfSpace 1)) ⊕ (B × EuclideanHalfSpace 1) → P.Space :=
  Sum.elim (Sum.elim P.innerIncl P.inIncl) P.outIncl

theorem surjective_cover : Surjective P.cover := fun q ↦ by
  by_cases h : P.val q ∈ P.inner
  · exact ⟨.inl (.inl ⟨P.val q, h⟩), rfl⟩
  · rcases not_not.1 (mt (And.intro (P.val_mem q)) h) with ⟨p, -, hp⟩ | ⟨p, -, hp⟩
    · exact ⟨.inl (.inr p), P.val_injective hp⟩
    · exact ⟨.inr p, P.val_injective hp⟩

theorem isLocalHomeomorph_cover : IsLocalHomeomorph P.cover := by
  rintro ((w | p) | p)
  · have h : IsLocalHomeomorphOn (P.cover ∘ (Sum.inl ∘ Sum.inl)) univ :=
      P.isOpenEmbedding_innerIncl.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right
      (IsOpenEmbedding.inl.comp IsOpenEmbedding.inl).isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨w, mem_univ _, rfl⟩
  · have h : IsLocalHomeomorphOn (P.cover ∘ (Sum.inl ∘ Sum.inr)) univ :=
      P.isOpenEmbedding_inMap.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right
      (IsOpenEmbedding.inl.comp IsOpenEmbedding.inr).isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ _, rfl⟩
  · have h : IsLocalHomeomorphOn (P.cover ∘ Sum.inr) univ :=
      P.isOpenEmbedding_outMap.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ _, rfl⟩

theorem hasSmoothLifts_cover : HasSmoothLifts (collarModel d) ∞ P.cover := by
  refine HasSmoothLifts.sumElim (HasSmoothLifts.sumElim
    P.isOpenEmbedding_innerIncl.injective.hasSmoothLifts'
    P.isOpenEmbedding_inMap.injective.hasSmoothLifts' ?_)
    P.isOpenEmbedding_outMap.injective.hasSmoothLifts' ?_
  · intro p w h
    have hp : P.inMap p = w.1 := congrArg P.val h
    obtain ⟨g, hg, hgp, hgc⟩ := P.inner.exists_isLocalDiffeomorphAt_lift'
      (P.isLocalDiffeomorphAt_inMap p (P.inMap_coord_pos (hp ▸ w.2))) hp
    exact ⟨g, hg, hgp, hgc.mono fun z hz ↦ P.val_injective hz⟩
  · rintro p (w | q) h
    · have hp : P.outMap p = w.1 := congrArg P.val h
      obtain ⟨g, hg, hgp, hgc⟩ := P.inner.exists_isLocalDiffeomorphAt_lift'
        (P.isLocalDiffeomorphAt_outMap p (P.outMap_coord_pos (hp ▸ w.2))) hp
      exact ⟨Sum.inl ∘ g, hg.comp (K := collarModel d) (P := P.inner ⊕ (A × EuclideanHalfSpace 1))
        (isLocalDiffeomorph_inl _), congrArg Sum.inl hgp,
        hgc.mono fun z hz ↦ P.val_injective hz⟩
    · exact absurd ⟨p, congrArg P.val h⟩
        (disjoint_left.1 P.disjoint_maps (⟨q, rfl⟩ : P.inMap q ∈ range P.inMap))

section

variable [IsManifold (collarModel d) ∞ M] [IsManifold (𝓡 d) ∞ A] [IsManifold (𝓡 d) ∞ B]

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P.Space :=
  P.isLocalHomeomorph_cover.chartedSpace P.surjective_cover

instance : IsManifold (collarModel d) ∞ P.Space :=
  P.hasSmoothLifts_cover.isManifold P.isLocalHomeomorph_cover P.surjective_cover

theorem isLocalDiffeomorph_cover : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ P.cover :=
  P.hasSmoothLifts_cover.isLocalDiffeomorph P.isLocalHomeomorph_cover P.surjective_cover

theorem isLocalDiffeomorph_innerIncl :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ P.innerIncl := fun w ↦
  ((isLocalDiffeomorph_inl (M' := (A × EuclideanHalfSpace 1)) w).comp (K := collarModel d)
    (P := (P.inner ⊕ (A × EuclideanHalfSpace 1)) ⊕ (B × EuclideanHalfSpace 1))
    (isLocalDiffeomorph_inl _)).comp _ _
    (P.isLocalDiffeomorph_cover _)

/-- The incoming collar of a piece is a local diffeomorphism into the piece. -/
theorem isLocalDiffeomorph_inIncl :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ P.inIncl := fun p ↦
  ((isLocalDiffeomorph_inr (M' := P.inner) p).comp (K := collarModel d)
    (P := (P.inner ⊕ (A × EuclideanHalfSpace 1)) ⊕ (B × EuclideanHalfSpace 1))
    (isLocalDiffeomorph_inl _)).comp _ _
    (P.isLocalDiffeomorph_cover _)

/-- The outgoing collar of a piece is a local diffeomorphism into the piece. -/
theorem isLocalDiffeomorph_outIncl :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ P.outIncl := fun p ↦
  (isLocalDiffeomorph_inr (M' := P.inner ⊕ (A × EuclideanHalfSpace 1)) p).comp _ _
    (P.isLocalDiffeomorph_cover _)

/-- Away from the zero sections the inclusion of a piece is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_val {q : P.Space} (h : P.val q ∈ P.inner) :
    IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ P.val q :=
  (P.isLocalDiffeomorph_innerIncl ⟨P.val q, h⟩).of_comp_localInverse
    (P.inner.isLocalDiffeomorph_val' ⟨P.val q, h⟩)

/-- The inclusion of a piece is smooth. -/
theorem contMDiff_val : ContMDiff (collarModel d) (collarModel d) ∞ P.val := fun q ↦ by
  obtain ⟨(w | p) | p, rfl⟩ := P.surjective_cover q
  · exact (P.isLocalDiffeomorph_innerIncl w).contMDiffAt_comp_iff_o'.1
      (P.inner.isLocalDiffeomorph_val' w).contMDiffAt
  · exact (P.isLocalDiffeomorph_inIncl p).contMDiffAt_comp_iff_o'.1 (P.contMDiff_inMap p)
  · exact (P.isLocalDiffeomorph_outIncl p).contMDiffAt_comp_iff_o'.1 (P.contMDiff_outMap p)

/-- The boundary of a piece is made of the two zero sections. -/
theorem boundary_eq : (collarModel d).boundary P.Space =
    P.inIncl '' {p | p.2 = 0} ∪ P.outIncl '' {p | p.2 = 0} := by
  have hz : ∀ {C : Type} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin d)) C]
      (p : C × EuclideanHalfSpace 1), (collarModel d).IsBoundaryPoint p ↔ p.2 = 0 := fun p ↦ by
    rw [← Manifold.halfLineCoord_eq_zero]
    exact Set.ext_iff.1 Manifold.boundary_prod_halfLine p
  ext q
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨(w | p) | p, rfl⟩ := P.surjective_cover q
    · exact absurd hq ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (((P.isLocalDiffeomorphAt_val (q := P.innerIncl w) w.2).isInteriorPoint_iff (by simp)).2
          (P.isInteriorPoint _ w.2)))
    · exact .inl ⟨p, (hz p).1
        (((P.isLocalDiffeomorph_inIncl p).isBoundaryPoint_iff (by simp)).2 hq), rfl⟩
    · exact .inr ⟨p, (hz p).1
        (((P.isLocalDiffeomorph_outIncl p).isBoundaryPoint_iff (by simp)).2 hq), rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ((P.isLocalDiffeomorph_inIncl p).isBoundaryPoint_iff (by simp)).1 ((hz p).2 hp)
    · exact ((P.isLocalDiffeomorph_outIncl p).isBoundaryPoint_iff (by simp)).1 ((hz p).2 hp)

end

end SmoothPiece

/-- A piece as a bordism without orientation. -/
@[reducible]
def SmoothPiece.toUnorientedBordism {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold (collarModel d) ∞ M] [T2Space M] {X Y : ClosedManifold d}
    (P : SmoothPiece (d := d) M X.carrier Y.carrier) : UnorientedBordism X Y where
  carrier := P.Space
  inCollar := P.inIncl
  outCollar := P.outIncl
  isOpenEmbedding_inCollar := by exact P.isOpenEmbedding_inMap
  isOpenEmbedding_outCollar := by exact P.isOpenEmbedding_outMap
  isLocalDiffeomorph_inCollar := P.isLocalDiffeomorph_inIncl
  isLocalDiffeomorph_outCollar := P.isLocalDiffeomorph_outIncl
  disjoint_collars := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 P.disjoint_maps ⟨p, rfl⟩ ⟨q, congrArg P.val hq⟩
  boundary_eq := P.boundary_eq

end Port
