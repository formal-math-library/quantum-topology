/-
Manifolds with corners glued from open pieces of the model space.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Sets.Opens

/-!
# Manifolds glued from pieces of the model space

A manifold with corners is often known by a dense open part together with coordinates in which
boundary faces are added: a compactification, a blow-up.  Here such a manifold is built from its
coordinates.  Each piece is an open set of the model space; its dense core is mapped injectively to
a common set, and two points of pieces are the same if a diffeomorphism between neighbourhoods of
them respects these maps.

## Main definitions

* `Manifold.GluingPieces H U`: pieces of the model space `H` with maps of their cores to `U`.
* `Manifold.GluingPieces.Space`: the manifold glued from them.

## Main results

* `Manifold.GluingPieces.isOpenEmbedding_incl`: the pieces are open parts of the manifold.
-/

open Set TopologicalSpace
open Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {U : Type*}

/-- Pieces from which a manifold is glued: open sets of the model space `H`, each with a dense core
and an injective map of the core into the common set `U`. -/
structure GluingPieces (H : Type*) [TopologicalSpace H] (U : Type*) where
  /-- The index set of the pieces. -/
  Index : Type u
  /-- The piece with a given index. -/
  dom : Index → Opens H
  /-- The core of a piece. -/
  core : Index → Set H
  /-- The core is dense in the piece. -/
  subset_closure : ∀ i, (dom i : Set H) ⊆ closure (core i)
  /-- The map of the core into the common set. -/
  param : Index → H → U
  /-- This map is injective. -/
  injOn : ∀ i, InjOn (param i) (core i)

namespace GluingPieces

variable (I : ModelWithCorners ℝ E H) (P : GluingPieces.{u} H U)

/-- The points of the pieces. -/
abbrev Point : Type _ := Σ i, P.dom i

/-- Two points of pieces are glued if a diffeomorphism between neighbourhoods of them takes one to
the other and the maps of the cores into each other. -/
def Glued (a b : P.Point) : Prop :=
  ∃ g ∈ contDiffGroupoid ∞ I, (a.2 : H) ∈ g.source ∧ g a.2 = b.2 ∧
    g.source ⊆ P.dom a.1 ∧ g.target ⊆ P.dom b.1 ∧
    ∀ x ∈ g.source, (x ∈ P.core a.1 ↔ g x ∈ P.core b.1) ∧
      (x ∈ P.core a.1 → P.param b.1 (g x) = P.param a.1 x)

variable {I P}

theorem Glued.refl (a : P.Point) : P.Glued I a a :=
  ⟨OpenPartialHomeomorph.ofSet (P.dom a.1) (P.dom a.1).isOpen, ofSet_mem_contDiffGroupoid _,
    a.2.2, rfl, subset_rfl, subset_rfl, fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩⟩

theorem Glued.symm {a b : P.Point} (h : P.Glued I a b) : P.Glued I b a := by
  obtain ⟨g, hg, ha, hab, hs, ht, hx⟩ := h
  refine ⟨g.symm, (contDiffGroupoid ∞ I).symm hg, hab ▸ g.map_source ha, ?_, ht, hs,
    fun x hxt => ?_⟩
  · rw [← hab, g.left_inv ha]
  · obtain ⟨h1, h2⟩ := hx (g.symm x) (g.map_target hxt)
    rw [g.right_inv hxt] at h1 h2
    exact ⟨h1.symm, fun h => (h2 (h1.2 h)).symm⟩

theorem Glued.trans {a b c : P.Point} (h : P.Glued I a b) (h' : P.Glued I b c) :
    P.Glued I a c := by
  obtain ⟨g, hg, ha, hab, hs, ht, hx⟩ := h
  obtain ⟨g', hg', hb, hbc, hs', ht', hx'⟩ := h'
  refine ⟨g.trans g', (contDiffGroupoid ∞ I).trans hg hg', ?_, ?_, fun x hx1 => hs ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ha, by rw [mem_preimage, hab]; exact hb⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hab, hbc]
  · rw [OpenPartialHomeomorph.trans_source] at hx1
    exact hx1.1
  · rw [OpenPartialHomeomorph.trans_target]
    exact fun x hx1 => ht' hx1.1
  · intro x hx1
    rw [OpenPartialHomeomorph.trans_source] at hx1
    obtain ⟨h1, h2⟩ := hx x hx1.1
    obtain ⟨h3, h4⟩ := hx' (g x) hx1.2
    exact ⟨h1.trans h3, fun h => (h4 (h1.1 h)).trans (h2 h)⟩

variable (I P)

/-- Gluing as an equivalence relation. -/
def setoid : Setoid P.Point := ⟨P.Glued I, Glued.refl, Glued.symm, Glued.trans⟩

/-- The space glued from the pieces. -/
def Space : Type _ := Quotient (P.setoid I)

instance : TopologicalSpace (P.Space I) :=
  inferInstanceAs (TopologicalSpace (Quotient (P.setoid I)))

/-- The points of a piece in the glued space. -/
def incl (i : P.Index) (z : P.dom i) : P.Space I := Quotient.mk (P.setoid I) ⟨i, z⟩

variable {I P}

/-- Points of pieces are the same point of the space if they are glued. -/
theorem incl_eq_incl_iff {i j : P.Index} {z : P.dom i} {w : P.dom j} :
    P.incl I i z = P.incl I j w ↔ P.Glued I ⟨i, z⟩ ⟨j, w⟩ := Quotient.eq (r := P.setoid I)

/-- Every point of the space lies in a piece. -/
theorem exists_incl_eq (x : P.Space I) : ∃ i z, P.incl I i z = x := by
  obtain ⟨⟨i, z⟩, rfl⟩ := Quotient.exists_rep (s := P.setoid I) x
  exact ⟨i, z, rfl⟩

/-- A gluing diffeomorphism of a piece with itself is the identity. -/
theorem eqOn_id [T2Space H] {i : P.Index} {g : OpenPartialHomeomorph H H}
    (hs : g.source ⊆ P.dom i) (hx : ∀ x ∈ g.source, (x ∈ P.core i ↔ g x ∈ P.core i) ∧
      (x ∈ P.core i → P.param i (g x) = P.param i x)) : EqOn g id g.source := by
  have h1 : EqOn g id (g.source ∩ P.core i) := fun x hx1 =>
    P.injOn i ((hx x hx1.1).1.1 hx1.2) hx1.2 ((hx x hx1.1).2 hx1.2)
  exact h1.of_subset_closure g.continuousOn continuousOn_id inter_subset_left fun x hx1 =>
    g.open_source.inter_closure ⟨hx1, P.subset_closure i (hs hx1)⟩

theorem incl_injective [T2Space H] (i : P.Index) : Function.Injective (P.incl I i) := by
  intro z w h
  obtain ⟨g, -, hz, hzw, hs, -, hx⟩ := incl_eq_incl_iff.1 h
  exact Subtype.ext ((eqOn_id hs hx hz).symm.trans hzw)

theorem continuous_incl (i : P.Index) : Continuous (P.incl I i) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

theorem isOpenMap_incl (i : P.Index) : IsOpenMap (P.incl I i) := by
  intro V hV
  refine (isQuotientMap_quotient_mk' (s := P.setoid I)).isOpen_preimage.1
    (isOpen_sigma_iff.2 fun j => isOpen_iff_mem_nhds.2 ?_)
  rintro w ⟨z, hz, hzw⟩
  obtain ⟨g, hg, hz', hzw', hs, ht, hx⟩ := incl_eq_incl_iff.1 hzw
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
  have hw : (w : H) ∈ g.target := hzw' ▸ g.map_source hz'
  have hmem : g.symm ⁻¹' V' ∩ g.target ∈ 𝓝 (w : H) := by
    rw [inter_comm]
    refine (g.symm.isOpen_inter_preimage hV').mem_nhds ⟨hw, ?_⟩
    rw [mem_preimage, ← hzw', g.left_inv hz']
    exact hz
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hmem] with y hy
  exact ⟨⟨g.symm y, hs (g.map_target hy.2)⟩, hy.1, incl_eq_incl_iff.2
    ⟨g, hg, g.map_target hy.2, g.right_inv hy.2, hs, ht, hx⟩⟩

theorem isOpenEmbedding_incl [T2Space H] (i : P.Index) : IsOpenEmbedding (P.incl I i) :=
  .of_continuous_injective_isOpenMap (continuous_incl i) (incl_injective i) (isOpenMap_incl i)

variable (I P) in
/-- The chart of the space given by a piece. -/
def chart [T2Space H] (i : P.Index) [Nonempty (P.dom i)] : OpenPartialHomeomorph (P.Space I) H :=
  ((isOpenEmbedding_incl (I := I) i).toOpenPartialHomeomorph (P.incl I i)).symm.trans
    ((P.dom i).openPartialHomeomorphSubtypeCoe ‹_›)

variable [T2Space H]

theorem chart_source (i : P.Index) [Nonempty (P.dom i)] :
    (P.chart I i).source = range (P.incl I i) := by
  simp [chart]

theorem chart_target (i : P.Index) [Nonempty (P.dom i)] : (P.chart I i).target = P.dom i := by
  simp [chart]

theorem chart_incl (i : P.Index) [Nonempty (P.dom i)] (z : P.dom i) :
    P.chart I i (P.incl I i z) = z :=
  congrArg Subtype.val (((isOpenEmbedding_incl (I := I) i).toOpenPartialHomeomorph
    (P.incl I i)).left_inv (mem_univ z))

theorem chart_symm (i : P.Index) [Nonempty (P.dom i)] (z : P.dom i) :
    (P.chart I i).symm z = P.incl I i z := by
  rw [← chart_incl (I := I), (P.chart I i).left_inv]
  rw [chart_source]
  exact mem_range_self z

variable (I P) in
/-- The piece in which a point of the space is seen. -/
def pieceAt (x : P.Space I) : P.Index := (exists_incl_eq x).choose

omit [T2Space H] in
theorem mem_range_pieceAt (x : P.Space I) : x ∈ range (P.incl I (P.pieceAt I x)) :=
  (exists_incl_eq x).choose_spec

instance (x : P.Space I) : Nonempty (P.dom (P.pieceAt I x)) :=
  ⟨(exists_incl_eq x).choose_spec.choose⟩

instance : ChartedSpace H (P.Space I) where
  atlas := {e | ∃ i, ∃ _ : Nonempty (P.dom i), e = P.chart I i}
  chartAt x := P.chart I (P.pieceAt I x)
  mem_chart_source x := by
    rw [chart_source]
    exact mem_range_pieceAt x
  chart_mem_atlas x := ⟨_, inferInstance, rfl⟩

instance : IsManifold I ∞ (P.Space I) := by
  refine isManifold_of_contDiffOn I ∞ _ ?_
  rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩ y ⟨hy, hyI⟩
  rw [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    chart_target, chart_source] at hy
  obtain ⟨hyi, w, hw⟩ := hy
  rw [← Subtype.coe_mk (I.symm y) hyi, chart_symm] at hw
  obtain ⟨g, hg, hz, -, hs, ht, hx⟩ := incl_eq_incl_iff.1 hw.symm
  have hg' : ContDiffOn ℝ ∞ (I ∘ g ∘ I.symm) (I.symm ⁻¹' g.source ∩ range I) :=
    (mem_groupoid_of_pregroupoid.1 hg).1
  have key : ∀ x ∈ g.source, P.chart I j ((P.chart I i).symm x) = g x := fun x hx1 => by
    have h1 : P.incl I i ⟨x, hs hx1⟩ = P.incl I j ⟨g x, ht (g.map_source hx1)⟩ :=
      incl_eq_incl_iff.2 ⟨g, hg, hx1, rfl, hs, ht, hx⟩
    rw [← Subtype.coe_mk x (hs hx1), chart_symm, h1, chart_incl]
  have hmem : I.symm ⁻¹' g.source ∈ 𝓝 y :=
    I.continuous_symm.continuousAt.preimage_mem_nhds (g.open_source.mem_nhds hz)
  refine ((hg' y ⟨hz, hyI⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
  · exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hmem)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with y' hy'
    exact congrArg I (key _ hy')
  · exact congrArg I (key _ hz)

/-- The chart of a piece belongs to the atlas. -/
theorem chart_mem_maximalAtlas (i : P.Index) [Nonempty (P.dom i)] :
    P.chart I i ∈ IsManifold.maximalAtlas I ∞ (P.Space I) :=
  IsManifold.subset_maximalAtlas ⟨i, inferInstance, rfl⟩

/-- The chart at a point of the glued manifold is that of a piece. -/
theorem exists_extChartAt_symm_eq {x : P.Space I} {z : E} (hz : z ∈ (extChartAt I x).target) :
    ∃ w : P.dom (P.pieceAt I x), I w = z ∧
      (extChartAt I x).symm z = P.incl I (P.pieceAt I x) w := by
  rw [extChartAt_target] at hz
  obtain ⟨hz, y, rfl⟩ := hz
  rw [mem_preimage, I.left_inv] at hz
  have hy : y ∈ P.dom (P.pieceAt I x) := (chart_target (I := I) (P.pieceAt I x)).subset hz
  refine ⟨⟨y, hy⟩, rfl, ?_⟩
  rw [extChartAt_coe_symm, Function.comp_apply, I.left_inv]
  exact chart_symm _ ⟨y, hy⟩

section Map

variable [TopologicalSpace U] [T2Space U]

omit [T2Space H] in
/-- The maps of the pieces agree at points that are glued. -/
theorem Glued.param_eq (hP : ∀ i, ContinuousOn (P.param i) (P.dom i)) {a b : P.Point}
    (h : P.Glued I a b) : P.param a.1 a.2 = P.param b.1 b.2 := by
  obtain ⟨g, -, ha, hab, hs, ht, hx⟩ := h
  have h1 : EqOn (P.param a.1) (P.param b.1 ∘ g) (g.source ∩ P.core a.1) := fun x hx1 =>
    ((hx x hx1.1).2 hx1.2).symm
  have h2 : EqOn (P.param a.1) (P.param b.1 ∘ g) g.source :=
    h1.of_subset_closure ((hP a.1).mono hs)
      ((hP b.1).comp g.continuousOn fun x hx1 => ht (g.map_source hx1)) inter_subset_left
      fun x hx1 => g.open_source.inter_closure ⟨hx1, P.subset_closure a.1 (hs hx1)⟩
  rw [h2 ha, Function.comp_apply, hab]

variable (I) in
/-- The map from the glued manifold to the common set. -/
def desc (hP : ∀ i, ContinuousOn (P.param i) (P.dom i)) : P.Space I → U :=
  Quotient.lift (fun a => P.param a.1 a.2) fun _ _ h => Glued.param_eq hP h

omit [T2Space H] in
theorem desc_incl (hP : ∀ i, ContinuousOn (P.param i) (P.dom i)) (i : P.Index) (z : P.dom i) :
    P.desc I hP (P.incl I i z) = P.param i z := rfl

/-- The map from the glued manifold is smooth if it is smooth on the pieces. -/
theorem contMDiff_desc {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' U]
    (hP : ∀ i, ContMDiffOn I J ∞ (P.param i) (P.dom i)) :
    ContMDiff I J ∞ (P.desc I fun i => (hP i).continuousOn) := by
  intro x
  obtain ⟨z, hz⟩ := mem_range_pieceAt x
  have hx : x ∈ (P.chart I (P.pieceAt I x)).source := by
    rw [chart_source]
    exact ⟨z, hz⟩
  have h1 := (hP (P.pieceAt I x)).comp (contMDiffOn_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := I) (P.pieceAt I x))) fun y hy => by
      rw [← chart_target (I := I)]
      exact (P.chart I _).map_source hy
  refine (h1.contMDiffAt ((P.chart I _).open_source.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [(P.chart I _).open_source.mem_nhds hx] with y hy
  rw [chart_source] at hy
  obtain ⟨w, rfl⟩ := hy
  rw [desc_incl, Function.comp_apply, chart_incl]

end Map

end GluingPieces

end Manifold
