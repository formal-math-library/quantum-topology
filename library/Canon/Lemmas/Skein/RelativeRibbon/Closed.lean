/-
The relative skein module of a manifold without boundary is its skein module.
-/
import Canon.Lemmas.Skein.RelativeRibbon.Basic
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# The relative skein module without boundary

A ribbon graph with ends on the boundary which is compatible with no labelled points is a
ribbon graph without ends.  In a manifold without boundary the two kinds of graphs, their
isotopies and their skein relations coincide, so the relative skein module with no labelled
points is the skein module.

## Main definitions and results

* `RibbonSkein.RelativeGraph.toClosed`: a graph compatible with no labelled points, as a ribbon
  graph without ends.
* `RibbonSkein.RelativeGraph.ofClosed`: a ribbon graph without ends in a manifold without
  boundary, as a graph compatible with no labelled points.
* `RibbonSkein.RelativeGraph.closedEquiv`: the bijection between the two kinds of graphs.
* `RibbonSkein.relativeSkeinModule.closedEquiv`: the relative skein module with no labelled
  points of a manifold without boundary is its skein module.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The open cube is open. -/
theorem isOpen_openCube_space : IsOpen openCube := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ openSquare} :=
    ((isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare)).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  exact h1.inter h2

/-- The open cube lies in the closed slab. -/
theorem openCube_subset_closedSlab : openCube ⊆ closedSlab := fun _ hp =>
  Ioo_subset_Icc_self hp.2

/-- The part of the closed slab in an open set is a neighbourhood of every point of the set in
the open cube. -/
theorem inter_closedSlab_mem_nhds {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ N) (hc : p ∈ openCube) : N ∩ closedSlab ∈ 𝓝 p :=
  Filter.inter_mem (hN.mem_nhds hp)
    (Filter.mem_of_superset (isOpen_openCube_space.mem_nhds hc) openCube_subset_closedSlab)

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- The image of a figure under a map of a set which is a neighbourhood of the points of the
ribbons of the figure is its image under the map. -/
theorem Figure.imageWithin_eq_image (ψ : ℝ × ℝ × ℝ → M) {S : Set (ℝ × ℝ × ℝ)} {F : Figure V}
    (h : ∀ z ∈ F.1, S ∈ 𝓝 z.1) : Figure.imageWithin I ψ S F = Figure.image I ψ F := by
  refine Prod.ext (image_congr fun z hz => ?_) rfl
  rw [mfderivWithin_of_mem_nhds (h z hz)]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A boundary without points is the empty boundary. -/
theorem Boundary.eq_empty_of_pts_eq_empty {A : Boundary V} (h : A.pts = ∅) :
    A = Boundary.empty := by
  obtain ⟨pts, h1, h2, h3, h4⟩ := A
  change pts = ∅ at h
  subst h
  rfl

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Bin : Set M}

namespace RelativeGraph

/-- The figure of a ribbon graph compatible with no labelled points can be drawn as a ribbon
graph without ends. -/
theorem exists_drawing_of_empty (T : RelativeGraph V o Bin ∅ ∅) :
    T.figure = (∅, ∅) ∨ ∃ P : InManifold.Drawing V o,
      Figure.image I P.chart P.diagram.figure = T.figure := by
  rcases T.exists_drawing with ⟨hF, -, -⟩ | ⟨A, B, D, N, ψ, hψ, hDN, -, -, hX, hY, hF⟩
  · exact Or.inl hF
  · have hA : A = Boundary.empty := Boundary.eq_empty_of_pts_eq_empty (image_eq_empty.1 hX.symm)
    have hB : B = Boundary.empty := Boundary.eq_empty_of_pts_eq_empty (image_eq_empty.1 hY.symm)
    subst hA hB
    have hDc : D.support ⊆ openCube := support_subset_openCube_of_pts_eq_empty D rfl rfl
    have hsub : N ∩ openCube ⊆ N ∩ closedSlab :=
      inter_subset_inter_right N openCube_subset_closedSlab
    refine Or.inr ⟨InManifold.Drawing.mk D (N ∩ openCube) ψ (hψ.1.inter isOpen_openCube_space)
      (subset_inter hDN hDc) (hψ.2.1.mono hsub) (hψ.2.2.1.mono hsub)
      (fun p hp => hψ.2.2.2.2.1 p (hsub hp) hp.2.2), ?_⟩
    rw [hF]
    exact (Figure.imageWithin_eq_image ψ fun z hz =>
      inter_closedSlab_mem_nhds hψ.1 (hDN (D.fst_mem_support_of_mem_figure hz))
        (hDc (D.fst_mem_support_of_mem_figure hz))).symm

/-- A ribbon graph compatible with no labelled points, as a ribbon graph without ends: it has
the same ribbons and the same coupons. -/
def toClosed (T : RelativeGraph V o Bin ∅ ∅) : InManifold V o where
  carrier := Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1
  strands := T.figure.1
  coupons := T.figure.2
  exists_drawing := by
    rcases T.exists_drawing_of_empty with hF | ⟨P, hP⟩
    · refine Or.inl ⟨?_, congrArg Prod.fst hF, congrArg Prod.snd hF⟩
      rw [hF]
      simp
    · refine Or.inr ⟨P, ?_, hP⟩
      rw [← hP, Figure.image_fst_union_iUnion_range, ← Diagram.support_eq_figure]

/-- In a manifold without boundary the embedding of a drawing embeds the part of its domain in the
open cube, a part of the slab. -/
theorem isSlabEmbedding_drawing (Bin : Set M) (hM : I.boundary M = ∅)
    (P : InManifold.Drawing V o) : IsSlabEmbedding o Bin (P.nhd ∩ openCube) P.chart := by
  have hsub : P.nhd ∩ openCube ∩ closedSlab ⊆ P.nhd := fun p hp => hp.1.1
  have hopen : IsOpen (P.nhd ∩ openCube) := P.isOpen_nhd.inter isOpen_openCube_space
  refine ⟨hopen, P.contMDiffOn_chart.mono hsub, P.injOn_chart.mono hsub, fun p hp => ?_,
    fun p hp _ => P.preservesAt_chart p hp.1.1, fun p hp => ?_⟩
  · rw [mfderivWithin_of_mem_nhds (inter_closedSlab_mem_nhds hopen hp.1 hp.1.2)]
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart p hp.1.1
    have hfun : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p) = ⇑A := funext fun v => (hA v).symm
    rw [hfun]
    exact A.bijective
  · have h0 : p.2.2 ∈ Ioo (0 : ℝ) 1 := hp.1.2.2
    rw [hM]
    simp only [empty_inter, empty_sdiff, mem_empty_iff_false, false_iff]
    exact ⟨h0.1.ne', h0.2.ne⟩

/-- On a closed diagram in the domain of a drawing the image within the part of the slab in the
open cube is the image. -/
theorem imageWithin_drawing_eq_image (P : InManifold.Drawing V o)
    (D : Diagram (Boundary.empty : Boundary V) Boundary.empty) (hD : D.support ⊆ P.nhd) :
    Figure.imageWithin I P.chart ((P.nhd ∩ openCube) ∩ closedSlab) D.figure =
      Figure.image I P.chart D.figure :=
  Figure.imageWithin_eq_image P.chart fun _ hz =>
    have hc := support_subset_openCube_of_pts_eq_empty D rfl rfl
      (D.fst_mem_support_of_mem_figure hz)
    inter_closedSlab_mem_nhds (P.isOpen_nhd.inter isOpen_openCube_space)
      ⟨hD (D.fst_mem_support_of_mem_figure hz), hc⟩ hc

/-- A ribbon graph without ends in a manifold without boundary, as a ribbon graph with ends on
the boundary compatible with no labelled points: it has the same ribbons and the same
coupons. -/
def ofClosed (Bin : Set M) (hM : I.boundary M = ∅) (T : InManifold V o) :
    RelativeGraph V o Bin ∅ ∅ :=
  ⟨InManifold.figure (C := V) (o := o) T, by
    obtain ⟨carrier, strands, coupons, ⟨rfl, rfl, rfl⟩ | ⟨P, hc, hf⟩⟩ := T
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · refine Or.inr ⟨Boundary.empty, Boundary.empty, P.diagram, P.nhd ∩ openCube, P.chart,
        isSlabEmbedding_drawing Bin hM P, subset_inter P.support_subset_nhd
          (support_subset_openCube_of_pts_eq_empty P.diagram rfl rfl),
        fun a ha => absurd ha (notMem_empty a), fun a ha => absurd ha (notMem_empty a),
        (image_empty _).symm, (image_empty _).symm, ?_⟩
      change (strands, coupons) = _
      rw [← hf]
      exact (imageWithin_drawing_eq_image P P.diagram P.support_subset_nhd).symm⟩

/-- In a manifold without boundary the ribbon graphs compatible with no labelled points are the
ribbon graphs without ends. -/
def closedEquiv (Bin : Set M) (hM : I.boundary M = ∅) :
    RelativeGraph V o Bin ∅ ∅ ≃ InManifold V o where
  toFun := toClosed
  invFun := ofClosed Bin hM
  left_inv _ := RelativeGraph.ext rfl
  right_inv _ := InManifold.ext_figure rfl

/-- In a manifold without boundary an ambient isotopy fixing the boundary between graphs
compatible with no labelled points is an ambient isotopy between the ribbon graphs without
ends. -/
theorem isAmbientIsotopy_iff_toClosed (hM : I.boundary M = ∅) {Φ : ℝ → M → M}
    {T T' : RelativeGraph V o Bin ∅ ∅} :
    IsAmbientIsotopy Φ T T' ↔ EmbeddedRibbonGraph.IsAmbientIsotopy Φ T.toClosed T'.toClosed := by
  constructor
  · rintro ⟨h1, h2, h3, -, h5⟩
    exact ⟨h1, h2, h3, congrArg Prod.fst h5, congrArg Prod.snd h5⟩
  · rintro ⟨h1, h2, h3, h5, h6⟩
    refine ⟨h1, h2, h3, fun t x hx => ?_, Prod.ext h5 h6⟩
    rw [hM] at hx
    exact absurd hx (notMem_empty x)

/-- A deformation inside a drawing between graphs compatible with no labelled points is a
deformation inside a drawing between the ribbon graphs without ends. -/
theorem IsDrawnIsotopy.toClosed {T T' : RelativeGraph V o Bin ∅ ∅} (h : IsDrawnIsotopy T T') :
    EmbeddedRibbonGraph.IsDrawnIsotopy T.toClosed T'.toClosed := by
  obtain ⟨A, B, F, N, ψ, hψ, hsub, -, -, hX, hY, h0, h1⟩ := isDrawnIsotopy_iff.1 h
  obtain rfl : A = Boundary.empty := Boundary.eq_empty_of_pts_eq_empty (image_eq_empty.1 hX.symm)
  obtain rfl : B = Boundary.empty := Boundary.eq_empty_of_pts_eq_empty (image_eq_empty.1 hY.symm)
  have hc : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ N ∩ openCube := fun t ht =>
    subset_inter (hsub t ht) (support_subset_openCube_of_pts_eq_empty _ rfl rfl)
  have hN : N ∩ openCube ⊆ N ∩ closedSlab :=
    inter_subset_inter_right N openCube_subset_closedSlab
  have heq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      Figure.imageWithin I ψ (N ∩ closedSlab) (F.diagram t ht).figure =
        Figure.image I ψ (F.diagram t ht).figure := fun t ht =>
    Figure.imageWithin_eq_image ψ fun z hz =>
      have hz' := hc t ht ((F.diagram t ht).fst_mem_support_of_mem_figure hz)
      inter_closedSlab_mem_nhds hψ.1 hz'.1 hz'.2
  let Q : ∀ t, t ∈ Icc (0 : ℝ) 1 → InManifold.Drawing V o := fun t ht =>
    InManifold.Drawing.mk (F.diagram t ht) (N ∩ openCube) ψ (hψ.1.inter isOpen_openCube_space)
      (hc t ht) (hψ.2.1.mono hN) (hψ.2.2.1.mono hN)
      fun p hp => hψ.2.2.2.2.1 p (hN hp) hp.2.2
  exact EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
    ⟨Q 0 (left_mem_Icc.2 zero_le_one), Q 1 (right_mem_Icc.2 zero_le_one), F, rfl, rfl, rfl, rfl,
    hc, InManifold.ext_figure ((heq _ _).symm.trans h0.symm),
    InManifold.ext_figure ((heq _ _).symm.trans h1.symm)⟩

/-- In a manifold without boundary a deformation inside a drawing between ribbon graphs without
ends is one between the graphs compatible with no labelled points. -/
theorem isDrawnIsotopy_ofClosed (hM : I.boundary M = ∅) {S S' : InManifold V o}
    (h : EmbeddedRibbonGraph.IsDrawnIsotopy S S') :
    IsDrawnIsotopy (ofClosed Bin hM S) (ofClosed Bin hM S') := by
  obtain ⟨P, P', F, -, hchart, h0, h1, hsub, rfl, rfl⟩ :=
    EmbeddedRibbonGraph.isDrawnIsotopy_iff.1 h
  refine isDrawnIsotopy_iff.2 ⟨Boundary.empty, Boundary.empty, F, P.nhd ∩ openCube, P.chart,
    isSlabEmbedding_drawing Bin hM P, fun t ht => subset_inter (hsub t ht)
      (support_subset_openCube_of_pts_eq_empty _ rfl rfl),
    fun a ha => absurd ha (notMem_empty a), fun a ha => absurd ha (notMem_empty a),
    (image_empty _).symm, (image_empty _).symm, ?_, ?_⟩
  · rw [imageWithin_drawing_eq_image P _ (hsub _ _), h0]
    rfl
  · rw [imageWithin_drawing_eq_image P _ (hsub _ _), h1, ← hchart]
    rfl

/-- In a manifold without boundary two graphs compatible with no labelled points are isotopic
exactly when the ribbon graphs without ends are isotopic. -/
theorem isotopic_iff_toClosed (hM : I.boundary M = ∅) {T T' : RelativeGraph V o Bin ∅ ∅} :
    Isotopic T T' ↔ EmbeddedRibbonGraph.Isotopic T.toClosed T'.toClosed := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨Φ, hΦ⟩ | h := h
      · exact Relation.EqvGen.rel _ _ (Or.inl ⟨Φ, (isAmbientIsotopy_iff_toClosed hM).1 hΦ⟩)
      · exact Relation.EqvGen.rel _ _ (Or.inr h.toClosed)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    have key : ∀ S S' : InManifold V o, EmbeddedRibbonGraph.Isotopic S S' →
        Isotopic (ofClosed Bin hM S) (ofClosed Bin hM S') := by
      intro S S' hS
      induction hS with
      | rel a b h =>
        obtain ⟨Φ, hΦ⟩ | h := h
        swap
        · exact Relation.EqvGen.rel _ _ (Or.inr (isDrawnIsotopy_ofClosed hM h))
        refine Relation.EqvGen.rel _ _ (Or.inl ⟨Φ, (isAmbientIsotopy_iff_toClosed hM).2 ?_⟩)
        rw [show (ofClosed Bin hM a).toClosed = a from (closedEquiv Bin hM).right_inv a,
          show (ofClosed Bin hM b).toClosed = b from (closedEquiv Bin hM).right_inv b]
        exact hΦ
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have h1 := key _ _ h
    rwa [show ofClosed Bin hM T.toClosed = T from (closedEquiv Bin hM).left_inv T,
      show ofClosed Bin hM T'.toClosed = T' from (closedEquiv Bin hM).left_inv T'] at h1

/-- In a manifold without boundary the isotopy classes of the graphs compatible with no labelled
points are the isotopy classes of the ribbon graphs without ends. -/
def classEquiv (Bin : Set M) (hM : I.boundary M = ∅) :
    Class V o Bin ∅ ∅ ≃ EmbeddedRibbonGraph.Class V o :=
  Quotient.congr (closedEquiv Bin hM) fun _ _ => isotopic_iff_toClosed hM

/-- The bijection of isotopy classes sends the class of a graph to the class of the ribbon graph
without ends. -/
theorem classEquiv_mk (hM : I.boundary M = ∅) (T : RelativeGraph V o Bin ∅ ∅) :
    classEquiv Bin hM (Class.mk T) = EmbeddedRibbonGraph.Class.mk T.toClosed :=
  rfl

end RelativeGraph

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

namespace relativeSkeinModule

open RelativeGraph

/-- In a manifold without boundary the skein relations between graphs compatible with no labelled
points correspond to the skein relations between ribbon graphs without ends. -/
theorem map_relativeRelations (hM : I.boundary M = ∅) :
    (Finsupp.domLCongr (classEquiv Bin hM) : (Class V o Bin ∅ ∅ →₀ k) ≃ₗ[k] _) ''
      relativeRelations (k := k) θ o Bin ∅ ∅ = relations (k := k) θ o := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, c, T, β, P, Q, D, h, rfl⟩, rfl⟩
    refine ⟨n, c, fun i => (T i).toClosed, β, P, Q, D, h, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.domLCongr_single, classEquiv_mk]
  · rintro ⟨n, c, T, β, P, Q, D, h, rfl⟩
    refine ⟨∑ i, Finsupp.single (Class.mk (ofClosed Bin hM (T i))) (c i),
      ⟨n, c, fun i => ofClosed Bin hM (T i), β, P, Q, D, h, rfl⟩, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.domLCongr_single, classEquiv_mk,
      show (ofClosed Bin hM (T i)).toClosed = T i from (closedEquiv Bin hM).right_inv (T i)]

variable (k θ) in
/-- **Without boundary the relative skein module is the skein module.**  For a manifold without
boundary, the relative skein module with no labelled points is the skein module of the manifold:
the two have the same generators, the isotopy classes of ribbon graphs without ends, and the
same relations. -/
def closedEquiv (Bin : Set M) (hM : I.boundary M = ∅) :
    relativeSkeinModule k θ o Bin ∅ ∅ ≃ₗ[k] skeinModule k θ o :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr (classEquiv Bin hM)) (by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span k) (map_relativeRelations hM))

/-- The isomorphism sends the class of a graph to the class of the ribbon graph without ends. -/
theorem closedEquiv_mk (hM : I.boundary M = ∅) (T : RelativeGraph V o Bin ∅ ∅) :
    closedEquiv k θ Bin hM (mk k θ T) = skeinModule.mk k θ T.toClosed := by
  have h : (Finsupp.domLCongr (classEquiv Bin hM) : (Class V o Bin ∅ ∅ →₀ k) ≃ₗ[k] _)
      (Finsupp.single (Class.mk T) (1 : k)) =
      Finsupp.single (EmbeddedRibbonGraph.Class.mk T.toClosed) 1 := by
    rw [Finsupp.domLCongr_single, classEquiv_mk]
  exact congrArg (Submodule.Quotient.mk (p := Submodule.span k (relations (k := k) θ o))) h

end relativeSkeinModule

end RibbonSkein
