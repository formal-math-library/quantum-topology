/-
Boundary points joined by a ribbon graph with ends on the boundary.
-/
import Canon.Lemmas.Skein.RelativeRibbon.Basic
import Canon.Lemmas.Skein.RibbonSkein.Isotopy

/-!
# Boundary points joined by a ribbon graph

Two points of the boundary of a manifold are joined by a ribbon graph with ends on the boundary
when they lie in one connected component of the set of points of the graph.  An ambient isotopy
which fixes the boundary carries the points of a graph onto the points of the other graph and
keeps the boundary points in place; a deformation inside a drawing keeps the ends and the pairs
of pieces which meet.  So in a Hausdorff manifold isotopic graphs join the same boundary
points.  When the
twist is not a ribbon structure, and the relative skein module is free on the isotopy classes,
graphs with the same class join the same boundary points.

## Main results

* `RibbonSkein.RelativeGraph.IsAmbientIsotopy.points_eq`: the points of the second graph are the
  images of the points of the first one.
* `RibbonSkein.RelativeGraph.Isotopic.mem_connectedComponentIn_iff`: isotopic graphs join the
  same boundary points.
* `RibbonSkein.relativeSkeinModule.mem_connectedComponentIn_of_mk_eq_mk`: so do graphs with the
  same class, for a twist which is not a ribbon structure.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Bin : Set M}
  {X Y : Set (Σ x : M, TangentSpace I x × V)}

/-- A continuous map which fixes two points carries the connected component of the first point
in a set, if it contains the second point, into the connected component of the first point in
the image of the set. -/
theorem mem_connectedComponentIn_image {α : Type*} [TopologicalSpace α] {f : α → α}
    (hf : Continuous f) {A : Set α} {x y : α} (hx : f x = x) (hy : f y = y)
    (h : y ∈ connectedComponentIn A x) : y ∈ connectedComponentIn (f '' A) x := by
  have hxA : x ∈ A := by
    by_contra hx'
    rw [connectedComponentIn_eq_empty hx'] at h
    exact h
  have h1 := hf.continuousOn.image_connectedComponentIn_subset hxA (mem_image_of_mem f h)
  rwa [hx, hy] at h1

namespace RelativeGraph

/-- An ambient isotopy carries the points of the first graph onto the points of the second
one. -/
theorem IsAmbientIsotopy.points_eq {Φ : ℝ → M → M} {T T' : RelativeGraph V o Bin X Y}
    (h : IsAmbientIsotopy Φ T T') :
    ManifoldFigure.points T'.figure = Φ 1 '' ManifoldFigure.points T.figure := by
  have h1 := congrArg Prod.fst h.2.2.2.2
  have h2 := congrArg Prod.snd h.2.2.2.2
  ext x
  rw [ManifoldFigure.points, ManifoldFigure.points, h1, h2]
  constructor
  · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | hx)
    · exact ⟨z.1, Or.inl ⟨z, hz, rfl⟩, rfl⟩
    · obtain ⟨w', hw', hx'⟩ := mem_iUnion₂.1 hx
      obtain ⟨w, hw, rfl⟩ := hw'
      obtain ⟨q, rfl⟩ := hx'
      exact ⟨w.1 q, Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩), rfl⟩
  · rintro ⟨y, (⟨z, hz, rfl⟩ | hy), rfl⟩
    · exact Or.inl ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hy
      exact Or.inr (mem_iUnion₂.2 ⟨(Φ 1 ∘ w.1, w.2), ⟨w, hw, rfl⟩, q, rfl⟩)

/-- Graphs related by an ambient isotopy fixing the boundary join the same boundary points. -/
theorem IsAmbientIsotopy.mem_connectedComponentIn_iff {Φ : ℝ → M → M}
    {T T' : RelativeGraph V o Bin X Y} (h : IsAmbientIsotopy Φ T T') {x y : M}
    (hx : x ∈ I.boundary M) (hy : y ∈ I.boundary M) :
    y ∈ connectedComponentIn (ManifoldFigure.points T.figure) x ↔
      y ∈ connectedComponentIn (ManifoldFigure.points T'.figure) x := by
  obtain ⟨e, he⟩ := h.2.2.1 1
  have hpts : ManifoldFigure.points T'.figure = e '' ManifoldFigure.points T.figure := by
    rw [h.points_eq, he]
  have hex : e x = x := by
    rw [he]
    exact h.2.2.2.1 1 x hx
  have hey : e y = y := by
    rw [he]
    exact h.2.2.2.1 1 y hy
  have hsx : e.symm x = x := by
    conv_lhs => rw [← hex]
    exact e.symm_apply_apply x
  have hsy : e.symm y = y := by
    conv_lhs => rw [← hey]
    exact e.symm_apply_apply y
  have hsymm : e.symm '' (e '' ManifoldFigure.points T.figure) =
      ManifoldFigure.points T.figure := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rwa [e.symm_apply_apply]
    · intro hz
      exact ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
  constructor
  · intro hxy
    rw [hpts]
    exact mem_connectedComponentIn_image e.continuous hex hey hxy
  · intro hxy
    rw [hpts] at hxy
    have h3 := mem_connectedComponentIn_image e.symm.continuous hsx hsy hxy
    rwa [hsymm] at h3

/-- A point of the boundary on the graph drawn at one time of a deformation inside a drawing is a
point of the same piece at every time: it is a free end, which does not move. -/
theorem exists_piece_of_mem_boundary {A B : Boundary V} {F : Diagram.Family A B (Icc (0 : ℝ) 1)}
    {N : Set (ℝ × ℝ × ℝ)} {ψ : ℝ × ℝ × ℝ → M} (hψ : IsSlabEmbedding o Bin N ψ)
    (hsub : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {x : M} (hx : x ∈ I.boundary M)
    (hmem : x ∈ ψ '' (F.diagram t ht).support) :
    ∃ i : Fin F.graph.ribbons ⊕ Fin F.graph.coupons,
      ∀ u (hu : u ∈ Icc (0 : ℝ) 1), x ∈ ψ '' (F.diagram u hu).piece i := by
  obtain ⟨p, hp, rfl⟩ := hmem
  have hlev : p.2.2 = 0 ∨ p.2.2 = 1 := by
    have h6 := hψ.2.2.2.2.2 p ⟨hsub t ht hp, (F.diagram t ht).support_subset_closedSlab hp⟩
    by_cases hb : ψ p ∈ Bin
    · exact Or.inl (h6.1.1 ⟨hx, hb⟩)
    · exact Or.inr (h6.2.1 ⟨hx, hb⟩)
  have hcube : p ∉ openCube := fun h => by
    rcases hlev with h0 | h0
    · exact h.2.1.ne' h0
    · exact h.2.2.ne h0
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    by_cases hfree : ∀ e, F.graph.IsFree (r, e) → s ≠ level e
    · exact absurd ((F.diagram t ht).strand_mem_openCube r s hs hfree) hcube
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      exact ⟨Sum.inl r, fun u hu => ⟨F.strand r (u, level e), ⟨level e, level_mem_Icc e, rfl⟩,
        congrArg ψ (F.strand_free_eq isPreconnected_Icc he hu ht)⟩⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact absurd ((F.diagram t ht).plaque_mem_openCube c q hq) hcube

omit [IsManifold I ∞ M] in
/-- The points of the figure drawn by a diagram and an embedding of a part of the slab are the
images of the points of the diagram. -/
theorem points_imageWithin {A B : Boundary V} (ψ : ℝ × ℝ × ℝ → M) (S : Set (ℝ × ℝ × ℝ))
    (D : Diagram A B) :
    ManifoldFigure.points (Figure.imageWithin I ψ S D.figure) = ψ '' D.support := by
  rw [Diagram.support_eq_figure, ← ManifoldFigure.points_image (I := I) ψ D.figure]
  simp only [ManifoldFigure.points, Figure.imageWithin, Figure.image, image_image]

/-- A deformation with fixed ends inside a drawing keeps the boundary points that a graph joins,
in a Hausdorff manifold. -/
theorem IsDrawnIsotopy.mem_connectedComponentIn_iff [T2Space M]
    {T T' : RelativeGraph V o Bin X Y} (h : IsDrawnIsotopy T T') {x y : M}
    (hx : x ∈ I.boundary M) (hy : y ∈ I.boundary M) :
    y ∈ connectedComponentIn (ManifoldFigure.points T.figure) x ↔
      y ∈ connectedComponentIn (ManifoldFigure.points T'.figure) x := by
  obtain ⟨A, B, F, N, ψ, hψ, hsub, -, -, -, -, h0, h1⟩ := isDrawnIsotopy_iff.1 h
  rw [h0, h1, points_imageWithin, points_imageWithin]
  have hcont : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), ContinuousOn ψ (F.diagram t ht).support :=
    fun t ht => hψ.2.1.continuousOn.mono
      (subset_inter (hsub t ht) (F.diagram t ht).support_subset_closedSlab)
  have hpc : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) i,
      (F.diagram t ht).piece i ⊆ (F.diagram t ht).support := fun t ht i => by
    rw [← Diagram.iUnion_piece]
    exact subset_iUnion _ i
  have himg : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      ψ '' (F.diagram t ht).support = ⋃ i, ψ '' (F.diagram t ht).piece i := fun t ht => by
    rw [← Diagram.iUnion_piece, image_iUnion]
  have hmeet : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) u (hu : u ∈ Icc (0 : ℝ) 1) i j,
      (ψ '' (F.diagram t ht).piece i ∩ ψ '' (F.diagram t ht).piece j).Nonempty →
        (ψ '' (F.diagram u hu).piece i ∩ ψ '' (F.diagram u hu).piece j).Nonempty := by
    rintro t ht u hu i j ⟨_, ⟨p, hp, rfl⟩, q, hq, hpq⟩
    have hmem : ∀ {i p}, p ∈ (F.diagram t ht).piece i → p ∈ N ∩ closedSlab := fun hp =>
      ⟨hsub t ht (hpc t ht _ hp), (F.diagram t ht).support_subset_closedSlab (hpc t ht _ hp)⟩
    obtain rfl := hψ.2.2.1 (hmem hq) (hmem hp) hpq
    obtain ⟨z, hz, hz'⟩ := F.piece_inter_nonempty ht hu i j ⟨q, hp, hq⟩
    exact ⟨ψ z, mem_image_of_mem ψ hz, mem_image_of_mem ψ hz'⟩
  have key : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) u (hu : u ∈ Icc (0 : ℝ) 1),
      y ∈ connectedComponentIn (ψ '' (F.diagram t ht).support) x →
        y ∈ connectedComponentIn (ψ '' (F.diagram u hu).support) x := by
    intro t ht u hu hxy
    have hS : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) i,
        IsPreconnected (ψ '' (F.diagram t ht).piece i) ∧
          IsClosed (ψ '' (F.diagram t ht).piece i) := fun t ht i =>
      ⟨((F.diagram t ht).isPreconnected_piece i).image ψ ((hcont t ht).mono (hpc t ht i)),
        (((F.diagram t ht).isCompact_piece i).image_of_continuousOn
          ((hcont t ht).mono (hpc t ht i))).isClosed⟩
    obtain ⟨i, hi⟩ := exists_piece_of_mem_boundary hψ hsub ht hx
      (connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩)
    obtain ⟨j, hj⟩ := exists_piece_of_mem_boundary hψ hsub ht hy
      (connectedComponentIn_subset _ _ hxy)
    rw [himg, mem_connectedComponentIn_iUnion_iff (fun i => (hS t ht i).1) (fun i => (hS t ht i).2)
      (hi t ht) (hj t ht)] at hxy
    rw [himg, mem_connectedComponentIn_iUnion_iff (fun i => (hS u hu i).1) (fun i => (hS u hu i).2)
      (hi u hu) (hj u hu)]
    exact Relation.ReflTransGen.mono (fun a b hab => hmeet t ht u hu a b hab) _ _ hxy
  exact ⟨key _ _ _ _, key _ _ _ _⟩

/-- In a Hausdorff manifold isotopic ribbon graphs with the same ends join the same boundary
points: two points of the
boundary lie in one connected component of the set of points of a graph exactly when they lie
in one connected component of the set of points of the other graph. -/
theorem Isotopic.mem_connectedComponentIn_iff [T2Space M] {T T' : RelativeGraph V o Bin X Y}
    (h : Isotopic T T') {x y : M} (hx : x ∈ I.boundary M) (hy : y ∈ I.boundary M) :
    y ∈ connectedComponentIn (ManifoldFigure.points T.figure) x ↔
      y ∈ connectedComponentIn (ManifoldFigure.points T'.figure) x := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, hΦ⟩ | h := h
    · exact hΦ.mem_connectedComponentIn_iff hx hy
    · exact h.mem_connectedComponentIn_iff hx hy
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

end RelativeGraph

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

namespace relativeSkeinModule

open RelativeGraph

/-- When `θ` is not a ribbon structure, over a ring with `1 ≠ 0`, two ribbon graphs with the
same class in the relative skein module are isotopic. -/
theorem isotopic_of_mk_eq_mk [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ)
    {T T' : RelativeGraph V o Bin X Y} (h : mk k θ T = mk k θ T') : Isotopic T T' := by
  have h1 : toSkein k θ o Bin X Y (Finsupp.single (Class.mk T) 1) =
      toSkein k θ o Bin X Y (Finsupp.single (Class.mk T') 1) := by
    rw [toSkein_single, toSkein_single, h]
  have h2 := toSkein_injective_of_not_isRibbon hθ h1
  exact Class.mk_eq_mk_iff.1 (Finsupp.single_left_injective (one_ne_zero (α := k)) h2)

/-- When `θ` is not a ribbon structure, over a ring with `1 ≠ 0`, two ribbon graphs with the
same class in the relative skein module of a Hausdorff manifold join the same boundary points. -/
theorem mem_connectedComponentIn_of_mk_eq_mk [T2Space M] [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ)
    {T T' : RelativeGraph V o Bin X Y} (h : mk k θ T = mk k θ T') {x y : M}
    (hx : x ∈ I.boundary M) (hy : y ∈ I.boundary M)
    (hxy : y ∈ connectedComponentIn (ManifoldFigure.points T.figure) x) :
    y ∈ connectedComponentIn (ManifoldFigure.points T'.figure) x :=
  ((isotopic_of_mk_eq_mk hθ h).mem_connectedComponentIn_iff hx hy).1 hxy

end relativeSkeinModule

end RibbonSkein
