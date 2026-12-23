/-
Compact one-dimensional manifolds with boundary.
-/
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.UnitInterval

/-!
# Compact one-dimensional manifolds with boundary

A component of a compact one-dimensional manifold with boundary is a circle without boundary points
or an interval whose ends are its boundary points. No smoothness is assumed.

Off the boundary a component is a line or a circle. A line in a compact space has limit points at
both of its ends. They lie on the boundary, where the half-open arc of the boundary point follows
the line to its end: so each end has one limit, the two limits differ, and with them the line is an
interval that is open and closed.

## Main definitions

* `Topology.IsOneManifold B`: the space is a one-dimensional manifold with the boundary `B`.

## Main results

* `Topology.IsOneManifold.arc_or_circle`: the components of a compact one.
-/

open Set Filter Function Real
open scoped unitInterval NNReal

namespace Topology

variable {Z : Type*} [TopologicalSpace Z] {B : Set Z}

/-- The space `Z` is a one-dimensional manifold with the boundary `B`: every other point lies in an
open arc off `B`, and every point of `B` is the end of a half-open arc that is off `B` elsewhere. -/
structure IsOneManifold (B : Set Z) : Prop where
  exists_line : ∀ x ∉ B, ∃ g : ℝ → Z, IsOpenEmbedding g ∧ x ∈ range g ∧ ∀ t, g t ∉ B
  exists_ray : ∀ x ∈ B, ∃ g : ℝ≥0 → Z, IsOpenEmbedding g ∧ g 0 = x ∧ ∀ t, 0 < t → g t ∉ B

section Line

variable [T2Space Z] {h : ℝ → Z} {g : ℝ≥0 → Z}

/-- A line that comes near the end of a half-open arc follows the arc. -/
theorem image_Ioi_subset_of_mapClusterPt (hc : Continuous h) (hi : Injective h)
    (hg : IsOpenEmbedding g) (hp : MapClusterPt (g 0) atTop h) {ε : ℝ≥0} (hε : 0 < ε) {s : ℝ}
    (hs : h s = g ε) : h '' Ioi s ⊆ g '' Iio ε := by
  have hK : IsClosed (g '' Iic ε) := by
    rw [← Icc_bot]
    exact (isCompact_Icc.image hg.continuous).isClosed
  have hA : IsOpen (g '' Iio ε) := hg.isOpenMap _ isOpen_Iio
  refine (isPreconnected_Ioi.image _ hc.continuousOn).subset_left_of_subset_union hA
    hK.isOpen_compl (disjoint_compl_right_iff_subset.2 (image_mono Iio_subset_Iic_self)) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine (em (h t ∈ g '' Iic ε)).imp (fun ⟨u, hu, e⟩ => ?_) id
    refine ⟨u, mem_Iio.2 (lt_of_le_of_ne hu ?_), e⟩
    rintro rfl
    exact (mem_Ioi.1 ht).ne (hi (hs.trans e))
  · obtain ⟨t, ht, hst⟩ := ((hp.frequently (hA.mem_nhds ⟨0, hε, rfl⟩)).and_eventually
      (eventually_gt_atTop s)).exists
    exact ⟨_, ⟨t, hst, rfl⟩, ht⟩

/-- A line that comes near the end of a half-open arc has this end as its limit. -/
theorem tendsto_atTop_of_mapClusterPt (hc : Continuous h) (hi : Injective h)
    (hg : IsOpenEmbedding g) (hgh : ∀ t, 0 < t → g t ∈ range h) (hp : MapClusterPt (g 0) atTop h) :
    Tendsto h atTop (𝓝 (g 0)) := fun W hW => by
  obtain ⟨ε, hε, hεW⟩ := exists_Ico_subset_of_mem_nhds (hg.continuous.continuousAt hW) ⟨1, one_pos⟩
  obtain ⟨s, hs⟩ := hgh ε hε
  refine mem_map.2 (mem_of_superset (Ioi_mem_atTop s) fun t ht => ?_)
  obtain ⟨u, hu, e⟩ := image_Ioi_subset_of_mapClusterPt hc hi hg hp hε hs ⟨t, ht, rfl⟩
  exact mem_preimage.2 (e ▸ hεW ⟨zero_le, hu⟩)

/-- A line and its two limits make an interval. -/
theorem exists_isClosedEmbedding_of_tendsto [CompactSpace Z] (hh : IsOpenEmbedding h) {p q : Z}
    (hp : Tendsto h atBot (𝓝 p)) (hq : Tendsto h atTop (𝓝 q)) (hpq : p ≠ q) (hph : p ∉ range h)
    (hqh : q ∉ range h) :
    ∃ e : I → Z, IsClosedEmbedding e ∧ e 0 = p ∧ e 1 = q ∧ range e = range h ∪ {p, q} := by
  have hlt : -(π / 2) < π / 2 := neg_lt_self pi_div_two_pos
  have hc : ContinuousOn (h ∘ tan) (Ioo (-(π / 2)) (π / 2)) :=
    hh.continuous.comp_continuousOn continuousOn_tan_Ioo
  have hp' := hp.comp tendsto_tan_neg_pi_div_two
  have hq' := hq.comp tendsto_tan_pi_div_two
  let G : Icc (-(π / 2)) (π / 2) → Z := fun t => extendFrom (Ioo (-(π / 2)) (π / 2)) (h ∘ tan) t
  have hG : Continuous G :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_Icc_extendFrom_Ioo hc hp' hq')
  have hG0 : G ⟨_, left_mem_Icc.2 hlt.le⟩ = p := eq_lim_at_left_extendFrom_Ioo hlt hp'
  have hG1 : G ⟨_, right_mem_Icc.2 hlt.le⟩ = q := eq_lim_at_right_extendFrom_Ioo hlt hq'
  have hGi (t) (ht : t ∈ Ioo (-(π / 2)) (π / 2)) : G ⟨t, Ioo_subset_Icc_self ht⟩ = h (tan t) :=
    extendFrom_extends hc t ht
  have hinj : Injective G := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ e
    refine Subtype.ext ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · rfl
    · exact absurd (hG0.symm.trans (e.trans hG1)) hpq
    · exact absurd ⟨_, (hG0.symm.trans (e.trans (hGi t ht))).symm⟩ hph
    · exact absurd (hG0.symm.trans (e.symm.trans hG1)) hpq
    · rfl
    · exact absurd ⟨_, (hG1.symm.trans (e.trans (hGi t ht))).symm⟩ hqh
    · exact absurd ⟨_, (hGi s hs).symm.trans (e.trans hG0)⟩ hph
    · exact absurd ⟨_, (hGi s hs).symm.trans (e.trans hG1)⟩ hqh
    · exact injOn_tan hs ht (hh.injective ((hGi s hs).symm.trans (e.trans (hGi t ht))))
  have hr : range G = range h ∪ {p, q} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, ht⟩, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
      exacts [.inr (.inl hG0), .inr (.inr hG1), .inl ⟨_, (hGi t ht).symm⟩]
    · rintro _ (⟨s, rfl⟩ | rfl | rfl)
      · obtain ⟨t, ht, rfl⟩ := surjOn_tan (mem_univ s)
        exact ⟨_, hGi t ht⟩
      exacts [⟨_, hG0⟩, ⟨_, hG1⟩]
  refine ⟨G ∘ (iccHomeoI _ _ hlt).symm, (hG.isClosedEmbedding hinj).comp
    (Homeomorph.isClosedEmbedding _), ?_, ?_, (EquivLike.range_comp G _).trans hr⟩
  · exact (congrArg G (Subtype.ext (by simp))).trans hG0
  · exact (congrArg G (Subtype.ext (by simp; ring))).trans hG1

end Line

namespace IsOneManifold

variable (hB : IsOneManifold B)
include hB

/-- A compact one-dimensional manifold is second countable. -/
theorem secondCountableTopology [CompactSpace Z] : SecondCountableTopology Z := by
  have h (x : Z) : ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ SecondCountableTopology U := by
    by_cases hx : x ∈ B
    · obtain ⟨g, hg, h0, -⟩ := hB.exists_ray x hx
      exact ⟨range g, hg.isOpen_range, ⟨0, h0⟩,
        hg.isEmbedding.toHomeomorph.symm.secondCountableTopology⟩
    · obtain ⟨g, hg, hx, -⟩ := hB.exists_line x hx
      exact ⟨range g, hg.isOpen_range, hx, hg.isEmbedding.toHomeomorph.symm.secondCountableTopology⟩
  choose U hU hxU hs using h
  obtain ⟨s, hs'⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun x : s => U x)
    (fun x => hU x) (univ_subset_iff.1 fun x hx => ?_)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs' hx)
  exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩

/-- The end of a line that is a component off the boundary: it has a limit, which is a boundary
point whose half-open arc follows the line. -/
theorem exists_tendsto_atTop [CompactSpace Z] [T2Space Z] {D : Set Z} (hDB : D ⊆ Bᶜ)
    (hD : ∀ A : Set Z, IsPreconnected A → A ⊆ Bᶜ → (A ∩ D).Nonempty → A ⊆ D) {h : ℝ → Z}
    (hh : IsOpenEmbedding h) (hr : range h = D) :
    ∃ g : ℝ≥0 → Z, IsOpenEmbedding g ∧ g 0 ∈ B ∧ (∀ t, 0 < t → g t ∈ D) ∧
      Tendsto h atTop (𝓝 (g 0)) := by
  obtain ⟨p, hp : MapClusterPt p atTop h⟩ := exists_clusterPt_of_compactSpace (map h atTop)
  have hhD (t) : h t ∈ D := hr ▸ ⟨t, rfl⟩
  have hpB : p ∈ B := by
    by_contra hpB
    obtain ⟨γ, hγ, hpγ, hγB⟩ := hB.exists_line p hpB
    obtain ⟨t, ht⟩ := (hp.frequently (hγ.isOpen_range.mem_nhds hpγ)).exists
    obtain ⟨s, rfl⟩ := hr.ge (hD _ (isPreconnected_range hγ.continuous) (range_subset_iff.2 hγB)
      ⟨_, ht, hhD t⟩ hpγ)
    obtain ⟨t, ⟨u, hu, e⟩, ht⟩ := ((hp.frequently ((hh.isOpenMap _ isOpen_Iio).mem_nhds
      ⟨s, lt_add_one s, rfl⟩)).and_eventually (eventually_gt_atTop (s + 1))).exists
    exact (hh.injective e ▸ hu : t < s + 1).not_gt ht
  obtain ⟨g, hg, rfl, hgB⟩ := hB.exists_ray p hpB
  have hgD (t) (ht : 0 < t) : g t ∈ D := by
    refine hD (g '' Ioi 0) (isPreconnected_Ioi.image _ hg.continuous.continuousOn)
      (image_subset_iff.2 hgB) ?_ ⟨t, ht, rfl⟩
    obtain ⟨s, u, e⟩ := (hp.frequently (hg.isOpen_range.mem_nhds ⟨0, rfl⟩)).exists
    refine ⟨h s, ⟨u, mem_Ioi.2 (pos_iff_ne_zero.2 ?_), e⟩, hhD s⟩
    rintro rfl
    exact hDB (hhD s) (e ▸ hpB)
  exact ⟨g, hg, hpB, hgD,
    tendsto_atTop_of_mapClusterPt hh.continuous hh.injective hg (fun t ht => hr ▸ hgD t ht) hp⟩

/-- **A compact connected one-dimensional manifold** is an interval with its ends as the boundary,
or a circle without boundary. -/
theorem homeomorph_interval_or_circle [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] :
    (∃ e : I ≃ₜ Z, ∀ t, e t ∈ B ↔ t = 0 ∨ t = 1) ∨ Nonempty (Z ≃ₜ Circle) ∧ B = ∅ := by
  have := hB.secondCountableTopology
  obtain ⟨x, hx⟩ : ∃ x, x ∉ B := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Z)
    by_cases hy : y ∈ B
    · obtain ⟨g, -, -, h⟩ := hB.exists_ray y hy
      exact ⟨g 1, h 1 one_pos⟩
    · exact ⟨y, hy⟩
  -- the component of a point off the boundary
  set D := connectedComponentIn Bᶜ x
  have hDB : D ⊆ Bᶜ := connectedComponentIn_subset _ _
  have hD (A : Set Z) (hA : IsPreconnected A) (hAB : A ⊆ Bᶜ) (hAD : (A ∩ D).Nonempty) : A ⊆ D := by
    obtain ⟨y, hyA, hyD⟩ := hAD
    rw [show D = connectedComponentIn Bᶜ y from connectedComponentIn_eq hyD]
    exact hA.subset_connectedComponentIn hyA hAB
  have hline (y) (hy : y ∈ D) : ∃ g : ℝ → Z, IsOpenEmbedding g ∧ y ∈ range g ∧ range g ⊆ D := by
    obtain ⟨g, hg, hyg, h⟩ := hB.exists_line y (hDB hy)
    exact ⟨g, hg, hyg, hD _ (isPreconnected_range hg.continuous) (range_subset_iff.2 h)
      ⟨y, hyg, hy⟩⟩
  have hDo : IsOpen D := isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨g, hg, hyg, h⟩ := hline y hy
    exact ⟨_, h, hg.isOpen_range, hyg⟩
  have hDc : IsConnected D :=
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  have : ConnectedSpace D := Subtype.connectedSpace hDc
  rcases OpenArc.nonempty_homeomorph_real_or_circle (X := D) fun y => by
      obtain ⟨g, hg, ⟨t, ht⟩, h⟩ := hline y y.2
      exact ⟨fun t => ⟨g t, h ⟨t, rfl⟩⟩, .of_comp _ hDo.isOpenEmbedding_subtypeVal hg, t,
        Subtype.ext ht⟩ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · left
    let h : ℝ → Z := fun t => e.symm t
    have hh : IsOpenEmbedding h := hDo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
    have hr : range h = D := by
      rw [show h = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]
    have hneg : IsOpenEmbedding fun t => h (-t) := hh.comp (Homeomorph.neg ℝ).isOpenEmbedding
    obtain ⟨g, hg, hgB, hgD, hgh⟩ := hB.exists_tendsto_atTop hDB hD hh hr
    obtain ⟨g', hg', hgB', hgD', hgh'⟩ := hB.exists_tendsto_atTop hDB hD hneg
      (((Homeomorph.neg ℝ).surjective.range_comp h).trans hr)
    have hbot : Tendsto h atBot (𝓝 (g' 0)) := by
      simpa [comp_def] using hgh'.comp tendsto_neg_atBot_atTop
    -- the two limits differ
    have hne : g' 0 ≠ g 0 := fun e => by
      obtain ⟨s, hs⟩ := hr.ge (hgD 1 one_pos)
      obtain ⟨t, ht⟩ := hr.ge (hgD 2 two_pos)
      have h1 := image_Ioi_subset_of_mapClusterPt hh.continuous hh.injective hg hgh.mapClusterPt
        one_pos hs
      have h2 := image_Ioi_subset_of_mapClusterPt hneg.continuous hneg.injective hg
        (e ▸ hgh').mapClusterPt one_pos (s := -s) ((congrArg h (neg_neg s)).trans hs)
      rcases lt_trichotomy s t with hst | rfl | hst
      · obtain ⟨u, hu, e⟩ := h1 ⟨t, hst, ht⟩
        exact absurd (hg.injective e ▸ hu : (2 : ℝ≥0) < 1) (by norm_num)
      · exact absurd (hg.injective (hs.symm.trans ht)) (by norm_num)
      · obtain ⟨u, hu, e⟩ := h2 ⟨-t, neg_lt_neg hst, (congrArg h (neg_neg t)).trans ht⟩
        exact absurd (hg.injective e ▸ hu : (2 : ℝ≥0) < 1) (by norm_num)
    obtain ⟨E, hE, hE0, hE1, hEr⟩ := exists_isClosedEmbedding_of_tendsto hh hbot hgh hne
      (fun h => hDB (hr ▸ h) hgB') fun h => hDB (hr ▸ h) hgB
    -- the interval is open
    have hEo : range E = range h ∪ (range g ∪ range g') := by
      rw [hEr]
      refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left ?_)
      · rintro _ (rfl | rfl)
        exacts [.inr ⟨0, rfl⟩, .inl ⟨0, rfl⟩]
      · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> rcases eq_zero_or_pos t with rfl | ht
        exacts [.inr (.inr rfl), .inl (hr ▸ hgD t ht), .inr (.inl rfl), .inl (hr ▸ hgD' t ht)]
    have hu : range E = univ := IsClopen.eq_univ ⟨hE.isClosed_range,
      hEo ▸ hh.isOpen_range.union (hg.isOpen_range.union hg'.isOpen_range)⟩ ⟨_, 0, rfl⟩
    have hB' (z) : z ∈ B ↔ z = g' 0 ∨ z = g 0 := by
      refine ⟨fun hz => ((hEr.symm.trans hu).ge (mem_univ z)).resolve_left fun hz' =>
        hDB (hr ▸ hz') hz, ?_⟩
      rintro (rfl | rfl)
      exacts [hgB', hgB]
    refine ⟨hE.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hu), fun t => ?_⟩
    exact (hB' _).trans (or_congr (hE0 ▸ hE.injective.eq_iff) (hE1 ▸ hE.injective.eq_iff))
  · right
    have : CompactSpace D := e.symm.compactSpace
    have hu : D = univ :=
      IsClopen.eq_univ ⟨(isCompact_iff_compactSpace.2 this).isClosed, hDo⟩ hDc.nonempty
    refine ⟨⟨(Homeomorph.Set.univ Z).symm.trans ((Homeomorph.setCongr hu.symm).trans e)⟩, ?_⟩
    exact eq_empty_of_forall_notMem fun y hy => hDB (hu.ge (mem_univ y)) hy

/-- The components of a one-dimensional manifold are open. -/
theorem isOpen_connectedComponent (x : Z) : IsOpen (connectedComponent x) :=
  isOpen_iff_forall_mem_open.2 fun y hy => by
    rw [connectedComponent_eq hy]
    by_cases hyB : y ∈ B
    · obtain ⟨g, hg, h0, -⟩ := hB.exists_ray y hyB
      exact ⟨range g, (isPreconnected_range hg.continuous).subset_connectedComponent ⟨0, h0⟩,
        hg.isOpen_range, ⟨0, h0⟩⟩
    · obtain ⟨g, hg, hyg, -⟩ := hB.exists_line y hyB
      exact ⟨range g, (isPreconnected_range hg.continuous).subset_connectedComponent hyg,
        hg.isOpen_range, hyg⟩

/-- A compact one-dimensional manifold has finitely many components. -/
theorem finite_components [CompactSpace Z] : (range (connectedComponent : Z → Set Z)).Finite := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover connectedComponent
    hB.isOpen_connectedComponent fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  refine (s.finite_toSet.image connectedComponent).subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
  exact ⟨y, hy, connectedComponent_eq hxy⟩

/-- A component of a one-dimensional manifold is one. -/
theorem component (x : Z) : IsOneManifold ((↑) ⁻¹' B : Set (connectedComponent x)) := by
  have hr {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {g : X → Z} (hg : IsOpenEmbedding g)
      {y : connectedComponent x} (hy : (y : Z) ∈ range g) :
      ∃ g' : X → connectedComponent x, IsOpenEmbedding g' ∧ ∀ t, (g' t : Z) = g t := by
    have h (t) : g t ∈ connectedComponent x := by
      rw [connectedComponent_eq y.2]
      exact (isPreconnected_range hg.continuous).subset_connectedComponent hy ⟨t, rfl⟩
    exact ⟨fun t => ⟨g t, h t⟩,
      .of_comp _ (hB.isOpen_connectedComponent x).isOpenEmbedding_subtypeVal hg, fun _ => rfl⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨g, hg, hyg, h⟩ := hB.exists_line y hy
    obtain ⟨g', hg', e⟩ := hr hg hyg
    obtain ⟨t, ht⟩ := hyg
    exact ⟨g', hg', ⟨t, Subtype.ext ((e t).trans ht)⟩, fun t ht => h t (e t ▸ ht)⟩
  · obtain ⟨g, hg, h0, h⟩ := hB.exists_ray y hy
    obtain ⟨g', hg', e⟩ := hr hg ⟨0, h0⟩
    exact ⟨g', hg', Subtype.ext ((e 0).trans h0), fun t ht ht' => h t ht (e t ▸ ht')⟩

/-- **A component of a compact one-dimensional manifold** is an interval whose ends are its boundary
points, or a circle without boundary points. -/
theorem arc_or_circle [CompactSpace Z] [T2Space Z] (x : Z) :
    (∃ e : I ≃ₜ connectedComponent x, ∀ t, (e t : Z) ∈ B ↔ t = 0 ∨ t = 1) ∨
      Nonempty (connectedComponent x ≃ₜ Circle) ∧ ∀ y ∈ connectedComponent x, y ∉ B := by
  have : ConnectedSpace (connectedComponent x) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  refine (hB.component x).homeomorph_interval_or_circle.imp id (And.imp_right ?_)
  exact fun h y hy hyB => h.le (show (⟨y, hy⟩ : connectedComponent x) ∈ _ from hyB)

end IsOneManifold

end Topology
