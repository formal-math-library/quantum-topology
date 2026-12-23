/-
The half-cylinders of a cobordism are open pieces of it.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso

/-!
# The ends of a cobordism

Where the charts of a bifold are products, as over an end of a cobordism, the map that places the
cylinder is continuous and open, it carries the singular set of the slice to that of the bifold, and
off the singular set it is a local diffeomorphism.

## Main results

* `Supplements.isOpen_image_collar`, `Supplements.continuousOn_collar`: the collar is open and
  continuous.
* `Supplements.isOpenEmbedding_collar`: if it is injective, it is an open embedding.
* `Supplements.collar_mem_iff`: the singular set.
* `Supplements.isLocalDiffeomorphAt_collar`: the collar off the singular set.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis.WebProductCylinder

noncomputable section

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M W : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace W] [ChartedSpace (ModelProd ℝ H) W] {S₄ : Set W} {S : Set M}

/-- Over the times in `T` the bifold has the product charts of the cylinder on the slice, placed by
the collar. -/
structure CollarProductEnd (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) W S₄) (A₃ : BifoldAtlas 3 I M S)
    (T : Set ℝ) (collar : ℝ × M → W) where
  /-- The chart of the bifold over a chart of the slice. -/
  index : A₃.Index → A.Index
  /-- Its domain is a product. -/
  domain_index : ∀ i, A.domain (index i) = {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ A₃.domain i}
  /-- It is the product chart, placed by the collar. -/
  chart_index : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i,
    A.chart (index i) (joinTime t x) = collar (t, A₃.chart i x)
  /-- Its free points are those over the free points of the slice. -/
  isFree_index : ∀ i (z : Coord 4),
    IsFree (A.axes (index i)) z ↔ IsFree (A₃.axes i) (spaceProj z)

variable {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) W S₄} {A₃ : BifoldAtlas 3 I M S}
  {T : Set ℝ} {collar : ℝ × M → W}
  (e : CollarProductEnd A A₃ T collar)
include e

/-- A chart of the end is a product chart of the cylinder, placed by the collar. -/
theorem chart_index_apply {i : A₃.Index} {z : Coord 4} (hz : z ∈ A.domain (e.index i)) :
    z 0 ∈ T ∧ spaceProj z ∈ A₃.domain i ∧
      A.chart (e.index i) z = collar (chartMap A₃ i z) := by
  rw [e.domain_index] at hz
  have h := e.chart_index i (z 0) hz.1 (spaceProj z) hz.2
  rw [show joinTime (z 0) (spaceProj z) = z from joinTime_spaceProj z] at h
  exact ⟨hz.1, hz.2, h⟩

/-- The points of the end are in its charts. -/
theorem exists_chart_index {t : ℝ} (ht : t ∈ T) (y : M) : ∃ i, ∃ z ∈ A.domain (e.index i),
    z 0 = t ∧ A₃.chart i (spaceProj z) = y := by
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart y
  refine ⟨i, joinTime t x, ?_, rfl, by rw [spaceProj_joinTime]⟩
  rw [e.domain_index]
  exact ⟨ht, by rwa [spaceProj_joinTime]⟩

/-- **The collar is open** on the end. -/
theorem isOpen_image_collar {Q : Set (ℝ × M)} (hQ : IsOpen Q) (hQT : Q ⊆ T ×ˢ univ) :
    IsOpen (collar '' Q) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨t, y⟩, hq, rfl⟩
  obtain ⟨i, z, hz, rfl, rfl⟩ := exists_chart_index e (hQT hq).1 y
  have hO : IsOpen (A.domain (e.index i) ∩ chartMap A₃ i ⁻¹' Q) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (A.isOpen_domain _) hQ
    exact (PiLp.continuous_apply 2 _ 0).continuousOn.prodMk ((A₃.continuousOn_chart i).comp
      spaceProj.continuous.continuousOn fun z hz => (chart_index_apply e hz).2.1)
  refine mem_of_superset ((A.isOpen_image _ _ hO inter_subset_left).mem_nhds
    ⟨z, ⟨hz, hq⟩, (chart_index_apply e hz).2.2⟩) ?_
  rintro _ ⟨z, ⟨hz, hzQ⟩, rfl⟩
  exact ⟨_, hzQ, (chart_index_apply e hz).2.2.symm⟩

/-- **The collar is continuous** on the end. -/
theorem continuousOn_collar : ContinuousOn collar (T ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  obtain ⟨i, z, hz, rfl, rfl⟩ := exists_chart_index e ht y
  refine ContinuousAt.continuousWithinAt (Tendsto.mono_left ?_
    (BifoldAtlas.nhds_le_map (A := atlas A₃) (i := (none, i))
      ⟨trivial, (chart_index_apply e hz).2.1⟩))
  rw [show collar (z 0, A₃.chart i (spaceProj z)) = _ from (chart_index_apply e hz).2.2.symm]
  refine (BifoldAtlas.continuousAt_chart hz).congr' ?_
  filter_upwards [(A.isOpen_domain _).mem_nhds hz] with r hr using (chart_index_apply e hr).2.2

/-- **An injective collar is an open embedding** of the end. -/
theorem isOpenEmbedding_collar (hT : IsOpen T) (h : InjOn collar (T ×ˢ univ)) :
    Topology.IsOpenEmbedding ((T ×ˢ univ).domRestrict collar) := by
  refine .of_continuous_injective_isOpenMap (continuousOn_collar e).domRestrict h.injective
    fun Q hQ => ?_
  rw [domRestrict_eq, image_comp]
  exact isOpen_image_collar e ((hT.prod isOpen_univ).isOpenMap_subtype_val Q hQ)
    (Subtype.coe_image_subset _ Q)

/-- The singular points of the end are those of the slice. -/
theorem collar_mem_iff {t : ℝ} (ht : t ∈ T) {p : M} : collar (t, p) ∈ S₄ ↔ p ∈ S := by
  obtain ⟨i, z, hz, rfl, rfl⟩ := exists_chart_index e ht p
  have h1 := A.chart_mem_iff _ _ hz
  rw [(chart_index_apply e hz).2.2, e.isFree_index] at h1
  exact h1.trans (A₃.chart_mem_iff i _ (chart_index_apply e hz).2.1).symm

/-- **Off the singular set** the collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collar [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [IsManifold (𝓘(ℝ, ℝ).prod I) ∞ W] [BoundarylessManifold (𝓘(ℝ, ℝ).prod I) W] {t : ℝ}
    (ht : t ∈ T) {p : M} (hp : p ∉ S) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ collar (t, p) := by
  obtain ⟨i, z, hz, rfl, rfl⟩ := exists_chart_index e ht p
  have hf : IsFree (A₃.axes i) (spaceProj z) :=
    not_not.1 (mt (A₃.chart_mem_iff i _ (chart_index_apply e hz).2.1).2 hp)
  refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := chartMap A₃ i)
    (BifoldAtlas.isLocalDiffeomorphAt_chart (A := atlas A₃) (i := (none, i))
      ⟨⟨trivial, (chart_index_apply e hz).2.1⟩, isFree_map.2 hf⟩)
    (BifoldAtlas.isLocalDiffeomorphAt_chart
      ⟨hz, (e.isFree_index i z).2 hf⟩) ?_
  filter_upwards [(A.isOpen_domain _).mem_nhds hz] with r hr using (chart_index_apply e hr).2.2.symm

end Supplements

end
