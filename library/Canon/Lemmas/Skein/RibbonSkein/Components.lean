/-
Isotopies of ribbon graphs and the path components of the manifold.
-/
import Canon.Lemmas.Skein.RibbonSkein.Isotopy
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.Topology.SumComponentMem

/-!
# Isotopy and path components

An ambient isotopy moves every point of the manifold along a path, and so does a deformation
inside a drawing with every point of the graph; so isotopic ribbon graphs meet the same path
components of the manifold.  This separates isotopy from diffeomorphism: in
the disjoint union `M ⊕ M` of two copies of an oriented manifold, a ribbon graph of the first
copy is carried onto a ribbon graph of the second copy by the exchange of the two copies, an
orientation-preserving diffeomorphism, and the two graphs are not isotopic as soon as they have
a point.

## Main results

* `RibbonSkein.EmbeddedRibbonGraph.IsAmbientIsotopy.joined`: an ambient isotopy moves every point
  within its path component.
* `RibbonSkein.EmbeddedRibbonGraph.Isotopic.exists_joined`: isotopic ribbon graphs meet the same
  path components.
* `RibbonGraphB.InManifold.sumInl`: the image in `M ⊕ M'` of a ribbon graph of `M`.
* `RibbonSkein.EmbeddedRibbonGraph.not_isotopic_sumInl_sumComm`: a ribbon graph with a point in
  the first copy of `M ⊕ M` is not isotopic to its image under the exchange of the two copies.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.InManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o : Manifold.Orientation I M}

/-- A drawing in `M` followed by the inclusion of `M` into the disjoint union `M ⊕ M'`, oriented
by `o` on `M` and by `o'` on `M'`: the same diagram and domain. -/
def Drawing.sumInl (P : Drawing C o) (o' : Manifold.Orientation I M') : Drawing C (o.sum o') :=
  Drawing.mk P.diagram P.nhd (Sum.inl ∘ P.chart) P.isOpen_nhd P.support_subset_nhd
    (ContMDiff.inl.comp_contMDiffOn P.contMDiffOn_chart)
    (Sum.inl_injective.comp_injOn P.injOn_chart)
    fun p hp => (Manifold.Orientation.preservesAt_inl_comp_iff o o' _ P.chart p).2
      (P.preservesAt_chart p hp)

/-- The image in the disjoint union `M ⊕ M'` of a ribbon graph `T` of `M`: the same ribbons and
coupons, in the first summand. -/
def sumInl (T : InManifold C o) (o' : Manifold.Orientation I M') : InManifold C (o.sum o') where
  carrier := Sum.inl '' T.carrier
  strands := (fun z => ⟨Sum.inl z.1, mfderiv I I Sum.inl z.1 z.2.1,
    mfderiv I I Sum.inl z.1 z.2.2.1, z.2.2.2⟩) '' T.strands
  coupons := (fun w => (Sum.inl ∘ w.1, w.2)) '' T.coupons
  exists_drawing := by
    obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
    · exact Or.inl ⟨image_empty _, image_empty _, image_empty _⟩
    · exact Or.inr ⟨P.sumInl o', (image_image Sum.inl P.chart P.diagram.support).symm,
        Figure.image_comp P.chart Sum.inl P.diagram.figure
          (fun z hz => (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds
            (P.support_subset_nhd (by
              rw [Diagram.support_eq_figure]
              exact Or.inl ⟨z, hz, rfl⟩)))).mdifferentiableAt (by simp))
          (fun z _ => (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero _)⟩

/-- The points of the image of a ribbon graph in a disjoint union are the images of its
points. -/
theorem support_sumInl (T : InManifold C o) (o' : Manifold.Orientation I M') :
    (sumInl T o').support = Sum.inl '' T.support := by
  rw [support_eq_carrier, support_eq_carrier]
  rfl

end RibbonGraphB.InManifold

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The map of space into the disjoint union of two copies of space which sends the points of
height less than `1 / 2` into the first copy and the other points into the second copy. -/
def splitChart (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ⊕ (ℝ × ℝ × ℝ) :=
  if p.2.2 < 1 / 2 then Sum.inl p else Sum.inr p

/-- Below the height `1 / 2` the splitting map is the inclusion of the first copy. -/
theorem splitChart_of_lt {p : ℝ × ℝ × ℝ} (h : p.2.2 < 1 / 2) : splitChart p = Sum.inl p :=
  if_pos h

/-- Above the height `1 / 2` the splitting map is the inclusion of the second copy. -/
theorem splitChart_of_gt {p : ℝ × ℝ × ℝ} (h : 1 / 2 < p.2.2) : splitChart p = Sum.inr p :=
  if_neg (not_lt.2 h.le)

/-- Near a point of height less than `1 / 2` the splitting map is the inclusion of the first
copy. -/
theorem splitChart_eventuallyEq_inl {p : ℝ × ℝ × ℝ} (h : p.2.2 < 1 / 2) :
    splitChart =ᶠ[nhds p] Sum.inl := by
  filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds h] with q hq
    using splitChart_of_lt hq

/-- Near a point of height more than `1 / 2` the splitting map is the inclusion of the second
copy. -/
theorem splitChart_eventuallyEq_inr {p : ℝ × ℝ × ℝ} (h : 1 / 2 < p.2.2) :
    splitChart =ᶠ[nhds p] Sum.inr := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd.snd).mem_nhds h] with q hq
    using splitChart_of_gt hq

/-- The drawing, in the disjoint union of two copies of space, of a closed ribbon diagram of the
cube that does not meet the plane of height `1 / 2`: the part of the diagram below the plane is
drawn in the first copy and the part above it in the second copy. -/
def splitDrawing (Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty)
    (hΛ : ∀ p ∈ Λ.support, p.2.2 ≠ 1 / 2) :
    InManifold.Drawing V (spaceManifoldOrientation.sum spaceManifoldOrientation) :=
  InManifold.Drawing.mk Λ {p | p.2.2 ≠ 1 / 2} splitChart
    (isOpen_ne_fun continuous_snd.snd continuous_const) hΛ
    (fun p hp => by
      rcases lt_or_gt_of_ne hp with h | h
      · exact ((ContMDiff.inl p).congr_of_eventuallyEq
          (splitChart_eventuallyEq_inl h)).contMDiffWithinAt
      · exact ((ContMDiff.inr p).congr_of_eventuallyEq
          (splitChart_eventuallyEq_inr h)).contMDiffWithinAt)
    (fun p hp q hq hpq => by
      rcases lt_or_gt_of_ne hp with h | h <;> rcases lt_or_gt_of_ne hq with h' | h'
      · rw [splitChart_of_lt h, splitChart_of_lt h'] at hpq
        exact Sum.inl_injective hpq
      · rw [splitChart_of_lt h, splitChart_of_gt h'] at hpq
        exact absurd hpq Sum.inl_ne_inr
      · rw [splitChart_of_gt h, splitChart_of_lt h'] at hpq
        exact absurd hpq Sum.inr_ne_inl
      · rw [splitChart_of_gt h, splitChart_of_gt h'] at hpq
        exact Sum.inr_injective hpq)
    fun p hp => by
      rcases lt_or_gt_of_ne hp with h | h
      · exact (Manifold.Orientation.preserves_inl _ _ p).congr_of_eventuallyEq
          (splitChart_eventuallyEq_inl h).symm
      · exact (Manifold.Orientation.preserves_inr _ _ p).congr_of_eventuallyEq
          (splitChart_eventuallyEq_inr h).symm

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- The points of the union of two figures of space are the points of the two figures. -/
theorem Figure.fst_image_sup (F G : Figure V) :
    Prod.fst '' (F ⊔ G).1 ∪ ⋃ w ∈ (F ⊔ G).2, range w.1 =
      (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) ∪ (Prod.fst '' G.1 ∪ ⋃ w ∈ G.2, range w.1) := by
  show Prod.fst '' (F.1 ∪ G.1) ∪ ⋃ w ∈ F.2 ∪ G.2, range w.1 = _
  rw [image_union, biUnion_union, union_union_union_comm]

/-- The stack of two expressions without free ends is drawn on both sides of the plane of height
`1 / 2`: a point of the figure of the lower expression is retracted to a point of the figure of
the stack of height less than `1 / 2`, a point of the upper expression to one of height more
than `1 / 2`, and the figure of the stack has no other point. -/
theorem RibbonDiagramB.points_comp_unit
    (A B : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    Prod.fst '' (A.comp B).figure.1 ∪ ⋃ w ∈ (A.comp B).figure.2, range w.1 =
      squeeze false '' (Prod.fst '' A.figure.1 ∪ ⋃ w ∈ A.figure.2, range w.1) ∪
        squeeze true '' (Prod.fst '' B.figure.1 ∪ ⋃ w ∈ B.figure.2, range w.1) := by
  show Prod.fst '' (A.figure.map (squeeze false) ⊔ B.figure.map (squeeze true)).1 ∪
    ⋃ w ∈ (A.figure.map (squeeze false) ⊔ B.figure.map (squeeze true)).2, range w.1 = _
  rw [Figure.fst_image_sup, Figure.image_fst_union_iUnion_range_map,
    Figure.image_fst_union_iUnion_range_map]

/-- The points of the figure of an expression without free ends lie in the open cube. -/
theorem RibbonDiagramB.points_subset_openCube
    (A : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    Prod.fst '' A.figure.1 ∪ ⋃ w ∈ A.figure.2, range w.1 ⊆ openCube := by
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn A
  rw [← hΛ, ← Diagram.support_eq_figure]
  exact support_subset_openCube_of_pts_eq_empty Λ rfl rfl

/-- The lower half of a stack of two expressions without free ends is drawn below the height
`1 / 2`. -/
theorem RibbonDiagramB.height_squeeze_false_lt
    (A : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Prod.fst '' A.figure.1 ∪ ⋃ w ∈ A.figure.2, range w.1) :
    (squeeze false q).2.2 < 1 / 2 := by
  have h := (RibbonDiagramB.points_subset_openCube A hq).2.2
  simp only [squeeze, level, Bool.false_eq_true, if_false]
  linarith

/-- The upper half of a stack of two expressions without free ends is drawn above the height
`1 / 2`. -/
theorem RibbonDiagramB.height_squeeze_true_gt
    (B : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Prod.fst '' B.figure.1 ∪ ⋃ w ∈ B.figure.2, range w.1) :
    1 / 2 < (squeeze true q).2.2 := by
  have h := (RibbonDiagramB.points_subset_openCube B hq).2.1
  simp only [squeeze, level, if_true]
  linarith

/-- The diagram of the cube which draws the stack of two expressions without free ends does not
meet the plane of height `1 / 2`. -/
theorem RibbonDiagramB.height_ne_of_mem_support_comp_unit
    (A B : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    {Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty} (hΛ : Λ.figure = (A.comp B).figure)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Λ.support) : p.2.2 ≠ 1 / 2 := by
  rw [Diagram.support_eq_figure, hΛ, RibbonDiagramB.points_comp_unit] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact (RibbonDiagramB.height_squeeze_false_lt A hq).ne
  · exact (RibbonDiagramB.height_squeeze_true_gt B hq).ne'

/-- The ribbon graph drawn in the disjoint union of two copies of space by the stack of two
expressions without free ends: the lower expression is drawn in the first copy and the upper
expression in the second copy. -/
def twoCopiesGraph (A B : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    InManifold V (spaceManifoldOrientation.sum spaceManifoldOrientation) :=
  (splitDrawing (Classical.choose (RibbonDiagramB.isDrawn (A.comp B))) fun _ hp =>
    RibbonDiagramB.height_ne_of_mem_support_comp_unit A B
      (Classical.choose_spec (RibbonDiagramB.isDrawn (A.comp B))) hp).graph

/-- The points of the graph drawn in two copies of space by a stack of two expressions: the
points of the lower expression, in the first copy, and those of the upper expression, in the
second copy, each retracted to its half of the cube. -/
theorem support_twoCopiesGraph
    (A B : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (twoCopiesGraph A B).support =
      Sum.inl '' (squeeze false '' (Prod.fst '' A.figure.1 ∪ ⋃ w ∈ A.figure.2, range w.1)) ∪
        Sum.inr '' (squeeze true '' (Prod.fst '' B.figure.1 ∪ ⋃ w ∈ B.figure.2, range w.1)) := by
  have h : (twoCopiesGraph A B).support = splitChart ''
      (squeeze false '' (Prod.fst '' A.figure.1 ∪ ⋃ w ∈ A.figure.2, range w.1) ∪
        squeeze true '' (Prod.fst '' B.figure.1 ∪ ⋃ w ∈ B.figure.2, range w.1)) := by
    rw [← RibbonDiagramB.points_comp_unit,
      ← Classical.choose_spec (RibbonDiagramB.isDrawn (A.comp B)), ← Diagram.support_eq_figure]
    exact InManifold.Drawing.support_graph _
  rw [h, image_union]
  congr 1
  · rw [image_image, image_image]
    exact image_congr fun q hq => splitChart_of_lt (RibbonDiagramB.height_squeeze_false_lt A hq)
  · rw [image_image, image_image]
    exact image_congr fun q hq => splitChart_of_gt (RibbonDiagramB.height_squeeze_true_gt B hq)

/-- A ribbon graph of a disjoint union of two manifolds which has a point in each of the two is
contained in no connected subset of the union. -/
theorem InManifold.not_support_subset_of_isPreconnected {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I ∞ M'] {o : Manifold.Orientation I (M ⊕ M')}
    {T : InManifold C o} {a : M} {b : M'} (ha : Sum.inl a ∈ T.support)
    (hb : Sum.inr b ∈ T.support) {S : Set (M ⊕ M')} (hS : IsPreconnected S) :
    ¬ T.support ⊆ S := fun h =>
  inr_notMem_connectedComponent_inl (hS.subset_connectedComponent (h ha) (h hb))

/-- The image of the cube under an oriented coordinate cube of a manifold is connected. -/
theorem IsOrientedCube.isPreconnected_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {β : ℝ × ℝ × ℝ → M} (h : IsOrientedCube o β) : IsPreconnected (β '' Icc 0 1) := by
  have hI : IsPreconnected (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    rw [← Prod.mk_zero_zero, ← Prod.mk_zero_zero, ← Prod.mk_one_one, ← Prod.mk_one_one,
      ← Icc_prod_Icc, ← Icc_prod_Icc]
    exact isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)
  exact hI.image β h.1.continuous.continuousOn

/-- **A ribbon graph in no ball.**  The graph drawn in two copies of space by the stack of two
expressions without free ends, each of which draws at least one point, is contained in no image
of the cube under an oriented coordinate cube. -/
theorem not_support_twoCopiesGraph_subset_image
    (A B : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hA : (Prod.fst '' A.figure.1 ∪ ⋃ w ∈ A.figure.2, range w.1).Nonempty)
    (hB : (Prod.fst '' B.figure.1 ∪ ⋃ w ∈ B.figure.2, range w.1).Nonempty)
    {β : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) ⊕ (ℝ × ℝ × ℝ)}
    (hβ : IsOrientedCube (spaceManifoldOrientation.sum spaceManifoldOrientation) β) :
    ¬ (twoCopiesGraph A B).support ⊆ β '' Icc 0 1 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine InManifold.not_support_subset_of_isPreconnected (a := squeeze false a)
    (b := squeeze true b) ?_ ?_ hβ.isPreconnected_image
  · rw [support_twoCopiesGraph]
    exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ ha))
  · rw [support_twoCopiesGraph]
    exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ hb))

end RibbonGraphB

namespace RibbonSkein.EmbeddedRibbonGraph

open RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **An ambient isotopy moves every point within its path component.**  The point `x` is joined
to its image `Φ 1 x` by the path `t ↦ Φ t x`. -/
theorem IsAmbientIsotopy.joined {Φ : ℝ → M → M} {T T' : InManifold V o}
    (h : IsAmbientIsotopy Φ T T') (x : M) : Joined x (Φ 1 x) := by
  obtain ⟨hΦ, h0, -, -⟩ := h
  have hc : Continuous fun t : unitInterval => Φ (t : ℝ) x :=
    hΦ.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  exact ⟨⟨⟨fun t : unitInterval => Φ (t : ℝ) x, hc⟩, h0 x, rfl⟩⟩

/-- **A deformation inside a drawing moves every point of the graph within its path component**:
the point of a parameter follows that parameter through the times. -/
theorem IsDrawnIsotopy.exists_joined {T T' : InManifold V o} (h : IsDrawnIsotopy T T') :
    (∀ x ∈ T.support, ∃ y ∈ T'.support, Joined x y) ∧
      ∀ y ∈ T'.support, ∃ x ∈ T.support, Joined x y := by
  obtain ⟨P, P', F, -, hchart, h0, h1, hsub, rfl, rfl⟩ := isDrawnIsotopy_iff.1 h
  have key : ∀ g : ℝ → ℝ × ℝ × ℝ, ContinuousOn g (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ P.nhd) → Joined (P.chart (g 0)) (P.chart (g 1)) := by
    intro g hg hmem
    have hc : Continuous fun t : unitInterval => P.chart (g t) :=
      (P.continuousOn_chart.comp hg hmem).comp_continuous continuous_subtype_val fun t => t.2
    exact ⟨⟨⟨fun t : unitInterval => P.chart (g t), hc⟩, rfl, rfl⟩⟩
  have hs : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      Joined (P.chart (F.strand r (0, s))) (P.chart (F.strand r (1, s))) := fun r s hs =>
    key (fun t => F.strand r (t, s))
      ((F.strand_contDiffOn r).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht => ⟨ht, mem_univ _⟩)
      fun t ht => hsub t ht (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  have hp : ∀ c, ∀ q ∈ unitSquare,
      Joined (P.chart (F.plaque c (0, q))) (P.chart (F.plaque c (1, q))) := fun c q hq =>
    key (fun t => F.plaque c (t, q))
      ((F.plaque_contDiffOn c).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht => ⟨ht, mem_univ _⟩)
      fun t ht => hsub t ht (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
  rw [InManifold.Drawing.support_graph, InManifold.Drawing.support_graph, hchart, ← h0, ← h1]
  constructor
  · rintro _ ⟨p, hp' | hp', rfl⟩
    · obtain ⟨r, s, hs', rfl⟩ := mem_iUnion.1 hp'
      exact ⟨_, mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs'⟩)), hs r s hs'⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp'
      exact ⟨_, mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)), hp c q hq⟩
  · rintro _ ⟨p, hp' | hp', rfl⟩
    · obtain ⟨r, s, hs', rfl⟩ := mem_iUnion.1 hp'
      exact ⟨_, mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs'⟩)), hs r s hs'⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp'
      exact ⟨_, mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)), hp c q hq⟩

/-- **Isotopic ribbon graphs meet the same path components.**  Every point of one of two
isotopic ribbon graphs is joined by a path of the manifold to a point of the other. -/
theorem Isotopic.exists_joined {T T' : InManifold V o} (h : Isotopic T T') :
    (∀ x ∈ T.support, ∃ y ∈ T'.support, Joined x y) ∧
      ∀ y ∈ T'.support, ∃ x ∈ T.support, Joined x y := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, hΦ⟩ | h := h
    swap
    · exact h.exists_joined
    have hs : Φ 1 '' T.support = T'.support := hΦ.2.2.2.image_support
    refine ⟨fun x hx => ⟨Φ 1 x, hs ▸ mem_image_of_mem _ hx, hΦ.joined x⟩, fun y hy => ?_⟩
    rw [← hs] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, hΦ.joined x⟩
  | refl T => exact ⟨fun x hx => ⟨x, hx, Joined.refl x⟩, fun y hy => ⟨y, hy, Joined.refl y⟩⟩
  | symm T T' _ ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := ih.2 x hx
      exact ⟨y, hy, hxy.symm⟩
    · obtain ⟨x, hx, hxy⟩ := ih.1 y hy
      exact ⟨x, hx, hxy.symm⟩
  | trans T T' T'' _ _ ih ih' =>
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := ih.1 x hx
      obtain ⟨z, hz, hyz⟩ := ih'.1 y hy
      exact ⟨z, hz, hxy.trans hyz⟩
    · obtain ⟨y, hy, hyz⟩ := ih'.2 z hz
      obtain ⟨x, hx, hxy⟩ := ih.2 y hy
      exact ⟨x, hx, hxy.trans hyz⟩

/-- **Isotopy is finer than diffeomorphism.**  In the disjoint union `M ⊕ M` of two copies of an
oriented manifold, a ribbon graph with a point in the first copy is not isotopic to its image
under the exchange of the two copies, an orientation-preserving diffeomorphism: no path joins
the two copies. -/
theorem not_isotopic_sumInl_sumComm (T : InManifold V o) (hT : T.support.Nonempty) :
    ¬ Isotopic (InManifold.sumInl T o)
      (InManifold.mapDiffeomorph (InManifold.sumInl T o) (Diffeomorph.sumComm I M ∞ M)
        (Manifold.Orientation.preserves_sumSwap o o)) := by
  intro h
  obtain ⟨x, hx⟩ := hT
  obtain ⟨y, hy, hxy⟩ := h.exists_joined.1 (Sum.inl x)
    ((InManifold.support_sumInl T o).symm ▸ mem_image_of_mem _ hx)
  obtain ⟨-, ⟨x', -, rfl⟩, rfl⟩ :
      y ∈ (Diffeomorph.sumComm I M ∞ M) '' (Sum.inl '' InManifold.support T) := by
    rw [← InManifold.support_sumInl T o, ← InManifold.mapDiffeomorph_support]
    exact hy
  exact inr_notMem_connectedComponent_inl (pathComponent_subset_component _ hxy)

end RibbonSkein.EmbeddedRibbonGraph
