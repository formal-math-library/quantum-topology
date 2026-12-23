/-
The periodic domains after a finger push are spanned by the piece domains.
-/
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.Sutured.AdmissibleIsotopy
import Canon.Lemmas.Sutured.NotTaut.FingerColumns
import Canon.Lemmas.Sutured.NotTaut.FingerDomains

/-!
# Spanning by the piece domains

In the rectangle of a finger a periodic domain is, column by column, its value above the finger
plus a constant inside.  Copying the row above the finger gives a periodic domain of the diagram
before the push, equal to the old one outside the fingers.  If the spots make such domains
constant on the pieces and zero on the others, the old one is the combination of the piece
domains with the values at the samples.

## Main results

* `Sutured.FingerPush.exists_span`: the combination.
* `Sutured.FingerPush.nonempty_fingerSystem`: so the push is a finger system.
-/

open Set Function Filter Topology
open Manifold3 (circleSet IsPeriodicDomain)
open FloerAnalysis (IsSplit)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.FingerPush

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerPush E Pl Pu)

open Classical in
/-- In every rectangle the row above the finger, elsewhere the function itself. -/
def flatten (φ : E.Surface → ℤ) (x : E.Surface) : ℤ :=
  if h : ∃ C, x ∈ F.chart C '' fingerBox then
    φ (F.chart h.choose ⟨(invFunOn (F.chart h.choose) fingerBox x).re, 3 / 4⟩)
  else φ x

/-- The flattened function in a rectangle. -/
theorem flatten_chart (φ : E.Surface → ℤ) (C : Fin F.count) {z : ℂ} (hz : z ∈ fingerBox) :
    F.flatten φ (F.chart C z) = φ (F.chart C ⟨z.re, 3 / 4⟩) := by
  have h : ∃ C', F.chart C z ∈ F.chart C' '' fingerBox := ⟨C, mem_image_of_mem _ hz⟩
  have hC : h.choose = C := by
    by_contra hne
    exact disjoint_left.1 (F.chart_disjoint hne) h.choose_spec (mem_image_of_mem _ hz)
  rw [flatten, dif_pos h, hC, F.leftInvOn_coordinate C hz]

/-- A point on the row above the finger. -/
theorem row_mem_fingerBox {z : ℂ} (hz : z ∈ fingerBox) :
    (⟨z.re, 3 / 4⟩ : ℂ) ∈ fingerBox :=
  ⟨hz.1, show (3 / 4 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩⟩

/-- A point of a rectangle is off the circles after the push when it is off the verticals and the
graph. -/
theorem chart_notMem_circles (C : Fin F.count) {z : ℂ} (hz : z ∈ fingerBox)
    (hw : z ∉ columnWalls (F.levels C)) : F.chart C z ∉ circleSet E.lower ∪ circleSet E.upper := by
  rintro (h | h)
  · exact hw (Or.inl ((F.mem_lower C z hz).1 h))
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hw (Or.inr ((F.mem_upper C z hz j).1 hj).2)

/-- A point of a rectangle is off the circles before the push when it is off the levels and the
axis. -/
theorem chart_notMem_source_iff (C : Fin F.count) {z : ℂ} (hz : z ∈ fingerBox) :
    F.chart C z ∉ circleSet E.lower ∪ circleSet F.source ↔ z.re ∉ F.levels C ∧ z.re ≠ 0 := by
  rw [mem_union, not_or, F.mem_lower C z hz]
  refine and_congr_right fun _ => ⟨fun h h0 => h (mem_iUnion.2 ⟨_, (F.mem_source C z hz _).2
    ⟨rfl, h0⟩⟩), fun h0 h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact h0 ((F.mem_source C z hz j).1 hj).2

/-- Off the levels and the axis the row above the finger is off all circles after the push. -/
theorem row_notMem_circles (C : Fin F.count) {z : ℂ} (hz : z ∈ fingerBox)
    (hL : z.re ∉ F.levels C) (h0 : z.re ≠ 0) :
    F.chart C ⟨z.re, 3 / 4⟩ ∉ circleSet E.lower ∪ circleSet E.upper := by
  refine F.chart_notMem_circles C (row_mem_fingerBox hz) (not_mem_columnWalls_of_forall
    (s := {z.re}) (fun c hc h => hL ((show c = z.re from h) ▸ hc)) ?_ ⟨rfl, rfl⟩)
  rw [fingerProfile_of_le (by norm_num : (1 / 2 : ℝ) ≤ |3 / 4|)]
  exact fun h => h0 (show (0 : ℝ) = z.re from h).symm

variable {φ : E.Surface → ℤ} (hφ : IsSplit (circleSet E.lower) (circleSet E.upper) φ)

include hφ in
/-- In a rectangle a split function splits along the verticals and the graph. -/
theorem isColumnSplit (C : Fin F.count) :
    IsColumnSplit (fun z => φ (F.chart C z)) (F.levels C) := by
  intro p hp
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ (F.chart C p)
  have hc := (F.isDisc C).contMDiffOn.continuousOn
  refine ⟨fingerBox ∩ F.chart C ⁻¹' U, (hc.isOpen_inter_preimage isOpen_fingerBox hU).mem_nhds
    ⟨hp, hpU⟩, f ∘ F.chart C, g ∘ F.chart C, ?_, ?_,
    fun z hz => hfg _ ⟨hz.1.2, F.chart_notMem_circles C hz.1.1 hz.2⟩⟩
  · exact hf.comp (hc.mono fun z hz => hz.1.1)
      fun z hz => ⟨hz.1.2, fun h => hz.2 ((F.mem_lower C z hz.1.1).1 h)⟩
  · refine hg.comp (hc.mono fun z hz => hz.1.1) fun z hz => ⟨hz.1.2, fun h => hz.2 ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact ((F.mem_upper C z hz.1.1 j).1 hj).2

/-- A point between the axis and the first level. -/
theorem exists_first (C : Fin F.count) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ c ∈ F.levels C, a < c := by
  have h : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 ∧ ∀ c ∈ F.levels C, a < c :=
    nhdsWithin_le_nhds ((eventually_lt_nhds zero_lt_one).and ((Finset.eventually_all _).2
      fun c hc => eventually_lt_nhds (F.levels_subset C hc).1))
  obtain ⟨a, ⟨h1, h2⟩, h0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨a, ⟨h0, h1⟩, h2⟩

include hφ in
/-- Outside the closed fingers the flattened function is the function. -/
theorem flatten_eq {x : E.Surface} (hx : ∀ C, x ∉ F.chart C '' closedFingerStrip)
    (hoff : x ∉ circleSet E.lower ∪ circleSet E.upper) : F.flatten φ x = φ x := by
  by_cases h : ∃ C, x ∈ F.chart C '' fingerBox
  · obtain ⟨C, z, hz, rfl⟩ := h
    obtain ⟨a, ha, haL⟩ := F.exists_first C
    have hL : z.re ∉ F.levels C := fun h => hoff (Or.inl ((F.mem_lower C z hz).2 h))
    have hg : z.re ≠ fingerProfile z.im := fun h =>
      hoff (Or.inr (mem_iUnion.2 ⟨_, (F.mem_upper C z hz _).2 ⟨rfl, h⟩⟩))
    have hout : ¬(0 ≤ z.re ∧ z.re < fingerProfile z.im) := fun h =>
      hx C (mem_image_of_mem _ (fingerStrip_subset h))
    have h0 : z.re ≠ 0 := fun h =>
      hout ⟨h.ge, lt_of_le_of_ne (h.le.trans (fingerProfile_nonneg _)) hg⟩
    rw [F.flatten_chart φ C hz]
    refine ((eq_column (F.isColumnSplit hφ C) (F.levels_subset C) ha haL hz.1 hz.2 hL hg
      h0).trans ?_).symm
    rw [if_neg fun h => hout ⟨h.1.le, h.2⟩, add_zero]
  · rw [flatten, dif_neg h]

include hφ in
/-- **Before the push.**  The flattened function splits along the lower and the old circles. -/
theorem isSplit_flatten :
    IsSplit (circleSet E.lower) (circleSet F.source) (F.flatten φ) := by
  intro p
  by_cases hp : ∃ C, p ∈ F.chart C '' fingerBox
  · obtain ⟨C, z₀, hz₀, rfl⟩ := hp
    have hrow : ContinuousOn (fun z : ℂ => φ (F.chart C ⟨z.re, 3 / 4⟩))
        {z | z ∈ fingerBox ∧ z.re ∉ F.levels C ∧ z.re ≠ 0} := by
      refine hφ.continuousOn.comp ((F.isDisc C).contMDiffOn.continuousOn.comp
        (Continuous.continuousOn ?_) fun z hz => row_mem_fingerBox hz.1)
        fun z hz => F.row_notMem_circles C hz.1 hz.2.1 hz.2.2
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk continuous_const)
    have hcont : ∀ W : Set ℂ, W ⊆ fingerBox → IsOpen W →
        ∀ T : Set E.Surface, (∀ z ∈ W, F.chart C z ∉ T → z.re ∉ F.levels C ∧ z.re ≠ 0) →
        ContinuousOn (F.flatten φ) (F.chart C '' W \ T) := by
      intro W hW _ T hT
      refine (hrow.comp ((F.continuousOn_coordinate C).mono (sdiff_subset.trans (image_mono hW)))
        ?_).congr ?_
      · rintro _ ⟨⟨z, hz, rfl⟩, hzT⟩
        rw [F.leftInvOn_coordinate C (hW hz)]
        exact ⟨hW hz, hT z hz hzT⟩
      · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
        rw [F.flatten_chart φ C (hW hz)]
        simp only [comp_apply, F.leftInvOn_coordinate C (hW hz)]
    by_cases h0 : z₀.re = 0
    · set W := fingerBox ∩ {z | z.re ∉ F.levels C} with hW
      have hWo : IsOpen W := isOpen_fingerBox.inter
        ((F.levels C).finite_toSet.isClosed.isOpen_compl.preimage Complex.continuous_re)
      refine ⟨F.chart C '' W, (F.isDisc C).isOpen_image hWo inter_subset_left,
        mem_image_of_mem _ ⟨hz₀, fun h => (F.levels_subset C h).1.ne' h0⟩, 0, F.flatten φ,
        continuousOn_const, hcont W inter_subset_left hWo _ fun z hz h => ⟨hz.2, fun h0 =>
          h (mem_iUnion.2 ⟨_, (F.mem_source C z hz.1 _).2 ⟨rfl, h0⟩⟩)⟩, fun x _ => by simp⟩
    · set W := fingerBox ∩ {z | z.re ≠ 0} with hW
      have hWo : IsOpen W :=
        isOpen_fingerBox.inter (isOpen_ne.preimage Complex.continuous_re)
      exact ⟨F.chart C '' W, (F.isDisc C).isOpen_image hWo inter_subset_left,
        mem_image_of_mem _ ⟨hz₀, h0⟩, F.flatten φ, 0,
        hcont W inter_subset_left hWo _ (fun z hz h => ⟨fun hl => h ((F.mem_lower C z hz.1).2 hl),
          hz.2⟩), continuousOn_const, fun x _ => by simp⟩
  · obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ p
    have hpS : p ∈ (⋃ C, F.chart C '' closedFingerStrip)ᶜ := fun h => by
      obtain ⟨C, hC⟩ := mem_iUnion.1 h
      exact hp ⟨C, image_mono closedStrip_subset_fingerBox hC⟩
    have hsrc : ∀ x ∈ (⋃ C, F.chart C '' closedFingerStrip)ᶜ,
        (x ∈ circleSet F.source ↔ x ∈ circleSet E.upper) := fun x hx => by
      simp only [Manifold3.circleSet, mem_iUnion,
        F.mem_source_iff_of_notMem fun C h => hx (mem_iUnion.2 ⟨C, h⟩)]
    refine ⟨U ∩ (⋃ C, F.chart C '' closedFingerStrip)ᶜ,
      hU.inter F.isClosed_iUnion_closedStrip.isOpen_compl, ⟨hpU, hpS⟩, f, g,
      hf.mono fun x hx => ⟨hx.1.1, hx.2⟩,
      hg.mono fun x hx => ⟨hx.1.1, fun h => hx.2 ((hsrc x hx.1.2).2 h)⟩, fun x hx => ?_⟩
    have hoff : x ∉ circleSet E.lower ∪ circleSet E.upper := fun h =>
      hx.2 (h.imp_right (hsrc x hx.1.2).2)
    rw [F.flatten_eq hφ (fun C h => hx.1.2 (mem_iUnion.2 ⟨C, h⟩)) hoff]
    exact hfg x ⟨hx.1.1, hoff⟩

include hφ in
/-- The flattened function vanishes where the regions before the push reach the boundary, if
the function does after it. -/
theorem flatten_eq_zero (hb : ∀ y ∈ E.outerRegions, φ y = 0) {y : E.Surface}
    (hy : y ∈ E.reachingPoints (circleSet E.lower ∪ circleSet F.source)) :
    F.flatten φ y = 0 := by
  obtain ⟨hy, q, hq, hqb⟩ := hy
  set K : Set E.Surface := (⋃ k, range (E.lower k) ∪ range (E.upper k)) ∪
    ⋃ C, F.chart C '' closedFingerStrip with hK
  have hKc : IsClosed (E.inclusion '' K) :=
    ((E.isCompact_circles.union (isCompact_iUnion fun C => F.isCompact_closedStrip C)).image
      E.isEmbedding.continuous).isClosed
  have hq0 : E.height q = 0 := by
    refine (isClosed_singleton.preimage E.isGradientLike.2.1.continuous).closure_subset_iff.2 ?_
      (closure_mono (image_subset_range _ _) hq)
    rintro _ ⟨x, rfl⟩
    exact (E.range_inclusion.subset (mem_range_self x)).2
  have hqK : q ∉ E.inclusion '' K := fun h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (E.range_inclusion.subset (image_subset_range _ _ h)).1 hqb
  obtain ⟨U, hU, hUK, hUc⟩ :=
    E.exists_nhds_isPreconnected_surface hqb hq0 (hKc.isOpen_compl.mem_nhds hqK)
  obtain ⟨_, hzU, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hq U hU
  have hpre : IsPreconnected (E.inclusion ⁻¹' U) := by
    rw [← E.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
    exact hUc
  have hoff : ∀ x ∈ E.inclusion ⁻¹' U, x ∉ circleSet E.lower ∪ circleSet E.upper := fun x hx h =>
    hUK hx (mem_image_of_mem _ (Or.inl (by
      rw [iUnion_union_distrib]
      exact h)))
  have hzero : φ z = 0 := by
    refine hb z ⟨hoff z hzU, q, mem_closure_iff_nhds.2 fun N hN => ?_, hqb⟩
    obtain ⟨_, ⟨hxN, hxU⟩, x, -, rfl⟩ := mem_closure_iff_nhds.1 hq (N ∩ U) (inter_mem hN hU)
    exact ⟨_, hxN, x, hpre.subset_connectedComponentIn hzU hoff hxU, rfl⟩
  refine (FloerAnalysis.eq_of_continuousOn_of_isPreconnected (F.isSplit_flatten hφ).continuousOn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn hy) hz).trans ?_
  rw [F.flatten_eq hφ (fun C h => hUK hzU (mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨C, h⟩))))
    (hoff z hzU), hzero]

/-- **The span.**  If a periodic domain of the diagram before the push that is non-negative at
the spots is constant on the pieces and zero where a piece reaches the boundary, a periodic
domain after the push that is non-negative at the spots is a combination of the piece
domains. -/
theorem exists_span
    (hdet : ∀ ψ : E.Surface → ℤ, IsPeriodicDomain univ (circleSet E.lower) (circleSet F.source)
        (E.reachingPoints (circleSet E.lower ∪ circleSet F.source)) ψ →
      (∀ s ∈ F.spots, 0 ≤ ψ s) →
      ∀ x ∉ circleSet E.lower ∪ circleSet F.source,
        (∀ y ∉ circleSet E.lower ∪ circleSet F.source,
          y ∈ connectedComponentIn F.wallsᶜ x → ψ y = ψ x) ∧
        ((closure (E.inclusion '' connectedComponentIn F.wallsᶜ x) ∩
          (𝓡∂ 3).boundary M).Nonempty → ψ x = 0))
    (φ : E.Surface → ℤ)
    (hφ : IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) E.outerRegions φ)
    (hpos : ∀ s ∈ F.spots, 0 ≤ φ s) :
    ∃ a : Fin F.count → ℤ, ∀ y ∉ circleSet E.lower ∪ circleSet E.upper,
      φ y = ∑ C, a C * F.dom C y := by
  classical
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  have hsplit : IsSplit (circleSet E.lower) (circleSet E.upper) φ :=
    FloerAnalysis.isSplit_of_isPeriodicDomain
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (E.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed)
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (E.upper_isSmoothEmbedding j).isEmbedding.continuous).isClosed)
      (fun p hp => FloerAnalysis.MOV.exists_isCrossingChart_of_crosses E.isCurveFamily_lower
        E.isCurveFamily_upper (fun i j s t h => E.transverse i j s t h) hp) hφ
  set ψ := F.flatten φ with hψ
  have hper : IsPeriodicDomain univ (circleSet E.lower) (circleSet F.source)
      (E.reachingPoints (circleSet E.lower ∪ circleSet F.source)) ψ :=
    FloerAnalysis.isPeriodicDomain_of_isSplit (F.isSplit_flatten hsplit)
      fun y hy => F.flatten_eq_zero hsplit hφ.2.1 hy
  have hψs : ∀ s ∈ F.spots, 0 ≤ ψ s := fun s hs => by
    obtain ⟨hoff, -, hbox⟩ := F.spots_notMem s hs
    rw [hψ, F.flatten_eq hsplit (fun C h => hbox C (image_mono closedStrip_subset_fingerBox h))
      hoff]
    exact hpos s hs
  set a : Fin F.count → ℤ := fun C => ψ (F.sample C) with ha
  have hsmp : ∀ C, F.sample C ∉ circleSet E.lower ∪ circleSet F.source := fun C h =>
    h.elim (fun h => (F.sample_notMem C).1 (Or.inl h)) (F.sample_notMem C).2.1
  have hval : ∀ x ∉ circleSet E.lower ∪ circleSet F.source,
      ψ x = ∑ C, a C * (F.piece C).indicator 1 x := by
    intro x hx
    obtain ⟨hconst, hzero⟩ := hdet ψ hper hψs x hx
    by_cases h : ∃ C, x ∈ F.piece C
    · obtain ⟨C, hC⟩ := h
      have hmem : F.sample C ∈ connectedComponentIn F.wallsᶜ x := by
        rw [show F.piece C = connectedComponentIn F.wallsᶜ (F.sample C) from F.piece_eq C] at hC
        rw [← connectedComponentIn_eq hC]
        exact mem_connectedComponentIn (F.piece_subset C (F.sample_mem C))
      rw [Finset.sum_eq_single C (fun D _ hne => by
        rw [indicator_of_notMem fun h => hne (F.eq_of_mem_piece h hC), mul_zero]) (by simp),
        indicator_of_mem hC, Pi.one_apply, mul_one, ha]
      exact (hconst _ (hsmp C) hmem).symm
    · push Not at h
      have hxW : x ∉ F.walls := fun hw => hx (hw.imp
        (fun h => iUnion₂_subset (fun i _ => subset_iUnion (fun i => range (E.lower i)) i) h)
        (fun h => iUnion₂_subset (fun j _ => subset_iUnion (fun j => range (F.source j)) j) h))
      rw [Finset.sum_eq_zero fun C _ => by rw [indicator_of_notMem (h C), mul_zero]]
      refine hzero (not_disjoint_iff_nonempty_inter.1 fun hd => ?_)
      obtain ⟨C, hC⟩ := F.exists_piece x hxW hd
      exact h C hC
  refine ⟨a, fun y hy => ?_⟩
  by_cases hbox : ∃ C, y ∈ F.chart C '' fingerBox
  swap
  · push Not at hbox
    have hy' : y ∉ circleSet E.lower ∪ circleSet F.source := fun h => hy (h.imp_right fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, (F.source_eq j y hbox).1 hj⟩)
    have hoff : ∀ C, y ∉ F.chart C '' closedFingerStrip := fun C h =>
      hbox C (image_mono closedStrip_subset_fingerBox h)
    rw [← F.flatten_eq hsplit hoff hy, ← hψ, hval y hy']
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [F.dom_eq_indicator C fun C' h => hoff C' (image_mono fingerStrip_subset h)]
  obtain ⟨C, z, hz, rfl⟩ := hbox
  obtain ⟨t, ht, htL⟩ := F.exists_first C
  have hL : z.re ∉ F.levels C := fun h => hy (Or.inl ((F.mem_lower C z hz).2 h))
  have hg : z.re ≠ fingerProfile z.im := fun h =>
    hy (Or.inr (mem_iUnion.2 ⟨_, (F.mem_upper C z hz _).2 ⟨rfl, h⟩⟩))
  -- the row above the finger, at the left and just right of the axis
  have hside : ∀ x : ℝ, x ∈ Ioo (-8 : ℝ) 8 → x ∉ F.levels C → x ≠ 0 →
      φ (F.chart C ⟨x, 3 / 4⟩) = ∑ D, a D * (F.piece D).indicator 1 (F.chart C ⟨x, 3 / 4⟩) := by
    intro x hx hxL hx0
    have hxb : (⟨x, 3 / 4⟩ : ℂ) ∈ fingerBox :=
      ⟨hx, show (3 / 4 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩⟩
    rw [← hval _ ((F.chart_notMem_source_iff C hxb).2 ⟨hxL, hx0⟩), hψ, F.flatten_chart φ C hxb]
  have hm1b : (⟨-1, 3 / 4⟩ : ℂ) ∈ fingerBox :=
    ⟨⟨by norm_num, by norm_num⟩, show (3 / 4 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩⟩
  have htb : (⟨t, 3 / 4⟩ : ℂ) ∈ fingerBox :=
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      show (3 / 4 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩⟩
  have hleft : φ (F.chart C ⟨-1, 3 / 4⟩) = (F.parent C).elim 0 a := by
    rw [hside (-1) ⟨by norm_num, by norm_num⟩
      (fun h => by linarith [(F.levels_subset C h).1]) (by norm_num)]
    simp only [indicator_apply, F.parent_side C _ hm1b (show (-1 : ℝ) < 0 by norm_num),
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    cases F.parent C <;> simp
  have hright : φ (F.chart C ⟨t, 3 / 4⟩) = a C := by
    have hC : F.chart C ⟨t, 3 / 4⟩ ∈ F.piece C := F.child_side C _ htb ht.1 htL
    rw [hside t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (fun h => lt_irrefl _ (htL t h))
      ht.1.ne', Finset.sum_eq_single C (fun D _ hne => by
        rw [indicator_of_notMem fun h => hne (F.eq_of_mem_piece h hC), mul_zero]) (by simp),
      indicator_of_mem hC, Pi.one_apply, mul_one]
  simp only [F.dom_chart C _ hz]
  rcases eq_or_ne z.re 0 with h0 | h0
  · have hpos' : 0 < fingerProfile z.im :=
      lt_of_le_of_ne (fingerProfile_nonneg _) fun h => hg (h0.trans h)
    have hrow := eq_left_of_re_eq_zero (F.isColumnSplit hsplit C) (F.levels_subset C) hz.2 hpos'
    rw [show (⟨0, z.im⟩ : ℂ) = z from Complex.ext h0.symm rfl] at hrow
    have hnp : ∀ D, F.chart C z ∉ F.piece D := fun D h => F.piece_subset D h
      (Or.inr (mem_iUnion₂.2 ⟨_, F.arc_mem C, (F.mem_source C z hz _).2 ⟨rfl, h0⟩⟩))
    rw [hrow.trans hleft]
    simp [fingerRoot, fingerStrip, h0, hpos', hnp]
    cases F.parent C <;> simp
  · have hrow := eq_column (F.isColumnSplit hsplit C) (F.levels_subset C) ht htL hz.1 hz.2 hL hg h0
    rw [Complex.eta] at hrow
    have hz' : F.chart C z ∉ circleSet E.lower ∪ circleSet F.source :=
      (F.chart_notMem_source_iff C hz).2 ⟨hL, h0⟩
    have hT : φ (F.chart C ⟨z.re, 3 / 4⟩) = ∑ D, a D * (F.piece D).indicator 1 (F.chart C z) := by
      rw [← hval _ hz', hψ, F.flatten_chart φ C hz]
    rw [hrow, hT, hleft, hright]
    simp only [fingerRoot, fingerStrip, mem_ofPred_eq, h0, false_and, and_false, or_false,
      indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    by_cases hin : 0 ≤ z.re ∧ z.re < fingerProfile z.im
    · rw [if_pos ⟨lt_of_le_of_ne hin.1 h0.symm, hin.2⟩]
      simp only [hin, and_self, and_true]
      cases F.parent C <;> simp <;> ring
    · rw [if_neg fun h => hin ⟨h.1.le, h.2⟩]
      simp [hin]

/-- **A finger system.**  A push whose spots detect the periodic domains before it is a finger
system. -/
theorem nonempty_fingerSystem
    (hdet : ∀ ψ : E.Surface → ℤ, IsPeriodicDomain univ (circleSet E.lower) (circleSet F.source)
        (E.reachingPoints (circleSet E.lower ∪ circleSet F.source)) ψ →
      (∀ s ∈ F.spots, 0 ≤ ψ s) →
      ∀ x ∉ circleSet E.lower ∪ circleSet F.source,
        (∀ y ∉ circleSet E.lower ∪ circleSet F.source,
          y ∈ connectedComponentIn F.wallsᶜ x → ψ y = ψ x) ∧
        ((closure (E.inclusion '' connectedComponentIn F.wallsᶜ x) ∩
          (𝓡∂ 3).boundary M).Nonempty → ψ x = 0)) :
    Nonempty (FingerSystem E Pl Pu) :=
  ⟨{ F with span := F.exists_span hdet }⟩

end Sutured.FingerPush

end
