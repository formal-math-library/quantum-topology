/-
The piece domains of a finger system are periodic domains, and its diagram is admissible.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.NotTaut.FingerCoordinates

/-!
# Piece domains

In the rectangle of a finger a piece domain is a function of the real part, constant between the
levels and across the axis, plus a multiple of the side of the new circle.  So it splits along
the two kinds of circles everywhere, and it is a periodic domain that is zero in the regions that
reach the boundary.  At the samples the domains are the standard basis, and at the tip of a
finger a combination of them reads the parent's coefficient less the piece's: a combination that
is nowhere negative is zero, so the diagram is admissible.

## Main results

* `Sutured.FingerPush.isSplit_dom_families`: they jump only across the two families.
* `Sutured.FingerPush.isPeriodicDomain_dom`: the domains are periodic.
* `Sutured.FingerPush.sum_dom_sample`, `Sutured.FingerPush.sum_dom_tip`: the values.
* `Sutured.FingerSystem.isAdmissible`: the diagram is admissible.
* `Sutured.FingerPush.mem_crossing_cases`: a crossing is an end of a segment or an old crossing.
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

/-- The closed fingers together are closed. -/
theorem isClosed_iUnion_closedStrip : IsClosed (⋃ C, F.chart C '' closedFingerStrip) := by
  have : T2Space E.Surface := E.t2Space_surface
  exact isClosed_iUnion_of_finite fun C => (F.isCompact_closedStrip C).isClosed

/-- A rectangle is open. -/
theorem isOpen_image_box (C : Fin F.count) : IsOpen (F.chart C '' fingerBox) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  exact (F.isDisc C).isOpen_image isOpen_fingerBox subset_rfl

/-- Off the closed fingers the old circles are the new ones. -/
theorem mem_source_iff_of_notMem {x : E.Surface} (hx : ∀ C, x ∉ F.chart C '' closedFingerStrip)
    (j : Fin E.size) : x ∈ range (F.source j) ↔ x ∈ range (E.upper j) := by
  by_cases hb : ∃ C, x ∈ F.chart C '' fingerBox
  · obtain ⟨C, z, hz, rfl⟩ := hb
    rw [F.mem_source C z hz, F.mem_upper C z hz, and_congr_right_iff]
    intro _
    by_cases hy : 1 / 2 ≤ |z.im|
    · rw [fingerProfile_of_le hy]
    · have hn := fingerProfile_nonneg z.im
      exact ⟨fun h => (hx C ⟨z, ⟨h.ge, h.le.trans hn, (not_le.1 hy).le⟩, rfl⟩).elim,
        fun h => (hx C ⟨z, ⟨h ▸ hn, h.le, (not_le.1 hy).le⟩, rfl⟩).elim⟩
  · exact F.source_eq j x fun C h => hb ⟨C, h⟩

/-- The two families before the push are closed. -/
theorem isClosed_walls : IsClosed F.walls := by
  have : T2Space E.Surface := E.t2Space_surface
  exact (isClosed_biUnion_finset fun i _ =>
    (isCompact_range (E.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed).union
    (isClosed_biUnion_finset fun j _ =>
      (isCompact_range (F.source_isSmoothEmbedding j).isEmbedding.continuous).isClosed)

/-- A piece is open. -/
theorem isOpen_piece (C : Fin F.count) : IsOpen (F.piece C) := by
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  rw [F.piece_eq]
  exact F.isClosed_walls.isOpen_compl.connectedComponentIn

/-- A piece misses the two families. -/
theorem piece_subset (C : Fin F.count) : F.piece C ⊆ F.wallsᶜ := by
  rw [F.piece_eq]
  exact connectedComponentIn_subset _ _

/-- A sample is in its piece. -/
theorem sample_mem (C : Fin F.count) : F.sample C ∈ F.piece C := by
  rw [F.piece_eq]
  refine mem_connectedComponentIn fun h => ?_
  rcases h with h | h <;> obtain ⟨i, _, hi⟩ := mem_iUnion₂.1 h
  · exact (F.sample_notMem C).1 (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
  · exact (F.sample_notMem C).2.1 (mem_iUnion.2 ⟨i, hi⟩)

/-- Different pieces are disjoint. -/
theorem eq_of_mem_piece {x : E.Surface} {C C' : Fin F.count} (h : x ∈ F.piece C)
    (h' : x ∈ F.piece C') : C = C' := by
  refine F.piece_injective ?_
  rw [F.piece_eq] at h h'
  rw [F.piece_eq, F.piece_eq, connectedComponentIn_eq h, connectedComponentIn_eq h']

/-- The membership of a piece is locally constant off the two families. -/
theorem eventually_mem_piece_iff {x : E.Surface} (hx : x ∉ F.walls) (C : Fin F.count) :
    ∀ᶠ y in 𝓝 x, y ∈ F.piece C ↔ x ∈ F.piece C := by
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  filter_upwards [F.isClosed_walls.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hx)] with y hy
  rw [show F.piece C = connectedComponentIn F.wallsᶜ (F.sample C) from F.piece_eq C]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx
  · rw [connectedComponentIn_eq h]
    exact hy

/-- The indicator of a piece is continuous off the two families. -/
theorem continuousOn_indicator_piece (C : Fin F.count) :
    ContinuousOn ((F.piece C).indicator (1 : E.Surface → ℤ)) F.wallsᶜ := fun x hx => by
  classical
  refine (continuousWithinAt_const (b := (F.piece C).indicator (1 : E.Surface → ℤ) x)
    ).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds (F.eventually_mem_piece_iff hx C)] with y hy
  simp only [indicator_apply, hy, Pi.one_apply]

open Classical in
/-- The value of a piece domain at a point. -/
theorem dom_apply (C : Fin F.count) (x : E.Surface) :
    F.dom C x = (if x ∈ F.piece C ∨ x ∈ F.chart C '' fingerRoot then 1 else 0) -
      (if x ∈ F.strip C then 1 else 0) +
      ∑ C', if F.parent C' = some C ∧ x ∈ F.strip C' then 1 else 0 := by
  simp only [dom, fingerDomain, strip, indicator_apply, mem_union, Pi.one_apply]
  congr 1
  exact Finset.sum_congr rfl fun C' _ => by split_ifs <;> simp_all

/-- Off the fingers a piece domain is the indicator of the piece. -/
theorem dom_eq_indicator (C : Fin F.count) {x : E.Surface} (hx : ∀ C', x ∉ F.strip C') :
    F.dom C x = (F.piece C).indicator 1 x := by
  classical
  have hroot : x ∉ F.chart C '' fingerRoot := fun h => hx C (image_mono fingerRoot_subset h)
  rw [dom_apply, Finset.sum_eq_zero fun C' _ => if_neg fun h => hx C' h.2]
  simp [hroot, hx C, indicator_apply]

/-- In a rectangle only the finger of that rectangle is met. -/
theorem mem_strip_box {C C' : Fin F.count} {z : ℂ} (hz : z ∈ fingerBox) :
    F.chart C z ∈ F.strip C' ↔ C' = C ∧ z ∈ fingerStrip := by
  refine ⟨fun ⟨w, hw, he⟩ => ?_, fun h => h.1 ▸ mem_image_of_mem _ h.2⟩
  have hwb := closedStrip_subset_fingerBox (fingerStrip_subset hw)
  obtain rfl : C' = C := by
    by_contra hne
    exact disjoint_left.1 (F.chart_disjoint hne) ⟨w, hwb, rfl⟩ (he ▸ mem_image_of_mem _ hz)
  exact ⟨rfl, (F.isDisc C').injOn hwb hz he ▸ hw⟩

open Classical in
/-- In the rectangle of a piece a domain, in its coordinates. -/
theorem dom_chart (C D : Fin F.count) {z : ℂ} (hz : z ∈ fingerBox) :
    F.dom D (F.chart C z) =
      (if F.chart C z ∈ F.piece D ∨ (D = C ∧ z ∈ fingerRoot) then 1 else 0) -
        (if D = C ∧ z ∈ fingerStrip then 1 else 0) +
        (if F.parent C = some D ∧ z ∈ fingerStrip then 1 else 0) := by
  have hroot : F.chart C z ∈ F.chart D '' fingerRoot ↔ D = C ∧ z ∈ fingerRoot := by
    refine ⟨fun h => ?_, fun h => h.1 ▸ mem_image_of_mem _ h.2⟩
    obtain ⟨rfl, -⟩ := (F.mem_strip_box hz).1 (image_mono fingerRoot_subset h)
    exact ⟨rfl, (((F.isDisc D).injOn.mem_image_iff
      (fingerRoot_subset.trans (fingerStrip_subset.trans closedStrip_subset_fingerBox)) hz).1 h)⟩
  rw [F.dom_apply, hroot, Finset.sum_eq_single C
    (fun C' _ hne => if_neg fun h => hne ((F.mem_strip_box hz).1 h.2).1) (by simp)]
  simp only [F.mem_strip_box hz, true_and]
  congr

/-- **The piece domains split** along the lower circles of the first family and the upper ones of
the second. -/
theorem isSplit_dom_families (D : Fin F.count) :
    IsSplit (⋃ i ∈ Pl, range (E.lower i)) (⋃ j ∈ Pu, range (E.upper j)) (F.dom D) := by
  classical
  have : T2Space E.Surface := E.t2Space_surface
  intro p
  by_cases hp : ∃ C, p ∈ F.chart C '' closedFingerStrip
  · -- inside the rectangle of a finger
    obtain ⟨C, z₀, hz₀, rfl⟩ := hp
    set U := F.chart C '' fingerBox with hU
    set q := invFunOn (F.chart C) fingerBox with hq
    have hqz : ∀ z ∈ fingerBox, q (F.chart C z) = z := fun z hz =>
      (F.isDisc C).injOn.leftInvOn_invFunOn hz
    have hqc : ContinuousOn q U := F.continuousOn_coordinate C
    set δ : ℤ := if D = C then 1 else 0 with hδ
    set π : ℤ := if F.parent C = some D then 1 else 0 with hπ
    set f : E.Surface → ℤ := fun x =>
      if (q x).re ≤ 0 then δ else (F.piece D).indicator 1 x with hf
    set g : E.Surface → ℤ := fun x =>
      if 0 < fingerProfile (q x).im - (q x).re then π - δ else 0 with hg
    refine ⟨U, F.isOpen_image_box C, ⟨z₀, closedStrip_subset_fingerBox hz₀, rfl⟩, f, g, ?_, ?_,
      ?_⟩
    · rintro x ⟨⟨z, hz, rfl⟩, hxA⟩
      have hre : ContinuousWithinAt (fun x => (q x).re) (U \ ⋃ i ∈ Pl, range (E.lower i))
          (F.chart C z) :=
        (Complex.continuous_re.comp_continuousOn (hqc.mono sdiff_subset)) _
          ⟨⟨z, hz, rfl⟩, hxA⟩
      rw [ContinuousWithinAt, hqz z hz] at hre
      rcases lt_trichotomy z.re 0 with hlt | heq | hgt
      · refine (continuousWithinAt_const (b := δ)).congr_of_eventuallyEq ?_ (by
          simp only [hf, hqz z hz, if_pos hlt.le])
        filter_upwards [hre.eventually (eventually_lt_nhds hlt)] with y hy
        exact if_pos hy.le
      · -- across the axis
        have hsmall : ∀ᶠ r : ℝ in 𝓝 z.re, ∀ c ∈ F.levels C, r < c :=
          (Finset.eventually_all _).2 fun c hc =>
            eventually_lt_nhds (by rw [heq]; exact (F.levels_subset C hc).1)
        refine (continuousWithinAt_const (b := δ)).congr_of_eventuallyEq ?_ (by
          simp only [hf, hqz z hz, if_pos heq.le])
        filter_upwards [hre.eventually hsmall, self_mem_nhdsWithin] with y hy hyU
        obtain ⟨⟨w, hw, rfl⟩, -⟩ := hyU
        rw [hqz w hw] at hy
        simp only [hf, hqz w hw]
        split_ifs with h
        · rfl
        · have hmem := F.child_side C w hw (not_le.1 h) hy
          rcases eq_or_ne D C with rfl | hne
          · simp [hδ, hmem]
          · have hmem' : F.chart C w ∉ F.piece D := fun h' => hne (F.eq_of_mem_piece h' hmem)
            simp [hδ, hne, hmem']
      · have hW : F.chart C z ∉ F.walls := by
          rintro (h | h) <;> obtain ⟨i, hi', hi⟩ := mem_iUnion₂.1 h
          · exact hxA (mem_iUnion₂.2 ⟨i, hi', hi⟩)
          · exact hgt.ne' ((F.mem_source C z hz i).1 hi).2
        refine ((F.continuousOn_indicator_piece D).continuousAt
          (F.isClosed_walls.isOpen_compl.mem_nhds hW)).continuousWithinAt.congr_of_eventuallyEq ?_
          (by simp only [hf, hqz z hz, if_neg hgt.not_ge])
        filter_upwards [hre.eventually (eventually_gt_nhds hgt)] with y hy
        exact if_neg hy.not_ge
    · refine FloerAnalysis.continuousOn_ite_pos ?_ ?_ _ _
      · have hq' := hqc.mono (sdiff_subset : U \ (⋃ j ∈ Pu, range (E.upper j)) ⊆ U)
        exact (contDiff_fingerProfile.continuous.comp_continuousOn
          (Complex.continuous_im.comp_continuousOn hq')).sub
            (Complex.continuous_re.comp_continuousOn hq')
      · rintro _ ⟨⟨z, hz, rfl⟩, hxB⟩ h0
        rw [hqz z hz, sub_eq_zero] at h0
        exact hxB (mem_iUnion₂.2 ⟨F.arc C, F.arc_mem C,
          (F.mem_upper C z hz _).2 ⟨rfl, h0.symm⟩⟩)
    · rintro _ ⟨⟨z, hz, rfl⟩, hx⟩
      have hne : z.re ≠ fingerProfile z.im := fun h =>
        hx (Or.inr (mem_iUnion₂.2 ⟨F.arc C, F.arc_mem C, (F.mem_upper C z hz _).2 ⟨rfl, h⟩⟩))
      simp only [F.dom_chart C D hz, hf, hg, hqz z hz, fingerRoot, fingerStrip, mem_ofPred_eq,
        hδ, hπ, indicator_apply, Pi.one_apply, sub_pos]
      have hn := fingerProfile_nonneg z.im
      rcases lt_trichotomy z.re 0 with hlt | heq | hgt
      · rw [if_pos hlt.le, if_pos (hlt.trans_le hn)]
        simp [hlt.not_ge, hlt.ne, F.parent_side C z hz hlt D]
      · have hpos : 0 < fingerProfile z.im := lt_of_le_of_ne hn fun h => hne (heq.trans h)
        have hwall : F.chart C z ∉ F.piece D := fun h => F.piece_subset D h
          (Or.inr (mem_iUnion₂.2 ⟨F.arc C, F.arc_mem C, (F.mem_source C z hz _).2 ⟨rfl, heq⟩⟩))
        simp [heq, hpos, hwall]
      · simp only [hgt.ne', false_and, and_false, or_false, hgt.le, true_and, if_neg hgt.not_ge]
        rcases lt_or_gt_of_ne hne with h | h
        · simp [h]
          ring
        · simp [h.not_gt]
  · -- away from the fingers
    push Not at hp
    set U := (⋃ C, F.chart C '' closedFingerStrip)ᶜ with hU
    have hUo : IsOpen U := F.isClosed_iUnion_closedStrip.isOpen_compl
    have hpU : p ∈ U := by simpa [hU] using hp
    have hUeq : ∀ x ∈ U, F.dom D x = (F.piece D).indicator 1 x := fun x hx =>
      F.dom_eq_indicator D fun C' h => hx (mem_iUnion.2 ⟨C', image_mono fingerStrip_subset h⟩)
    set Au : Set E.Surface := ⋃ i ∈ Pl, range (E.lower i) with hAu
    set Bu : Set E.Surface := ⋃ j ∈ Pu, range (F.source j) with hBu
    have hAc : IsClosed Au := isClosed_biUnion_finset fun i _ =>
      (isCompact_range (E.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed
    have hBc : IsClosed Bu := isClosed_biUnion_finset fun j _ =>
      (isCompact_range (F.source_isSmoothEmbedding j).isEmbedding.continuous).isClosed
    have hwalls : F.walls = Au ∪ Bu := rfl
    by_cases hpA : p ∈ Au
    · have hpB : p ∉ Bu := fun h => by
        obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hpA
        obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (F.separated i hi j hj) hpi hpj
      refine ⟨U ∩ Buᶜ, hUo.inter hBc.isOpen_compl, ⟨hpU, hpB⟩, (F.piece D).indicator 1, 0,
        (F.continuousOn_indicator_piece D).mono ?_, continuousOn_const, fun x hx => ?_⟩
      · rintro x ⟨⟨-, hxB⟩, hxl⟩ hxw
        rw [hwalls] at hxw
        rcases hxw with h | h
        · exact hxl h
        · exact hxB h
      · rw [hUeq x hx.1.1, Pi.zero_apply, add_zero]
    · refine ⟨U ∩ Auᶜ, hUo.inter hAc.isOpen_compl, ⟨hpU, hpA⟩, 0, (F.piece D).indicator 1,
        continuousOn_const, (F.continuousOn_indicator_piece D).mono ?_, fun x hx => ?_⟩
      · rintro x ⟨⟨hxU, hxA⟩, hxu⟩ hxw
        rw [hwalls] at hxw
        rcases hxw with h | h
        · exact hxA h
        · obtain ⟨j, hj', hj⟩ := mem_iUnion₂.1 h
          refine hxu (mem_iUnion₂.2 ⟨j, hj', (F.mem_source_iff_of_notMem ?_ j).1 hj⟩)
          simpa [hU] using hxU
      · rw [hUeq x hx.1.1, Pi.zero_apply, zero_add]

/-- The piece domains split along the lower and the upper circles. -/
theorem isSplit_dom (D : Fin F.count) :
    IsSplit (circleSet E.lower) (circleSet E.upper) (F.dom D) := fun p => by
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := F.isSplit_dom_families D p
  have hA : (⋃ i ∈ Pl, range (E.lower i)) ⊆ circleSet E.lower :=
    iUnion₂_subset fun i _ => subset_iUnion (fun i => range (E.lower i)) i
  have hB : (⋃ j ∈ Pu, range (E.upper j)) ⊆ circleSet E.upper :=
    iUnion₂_subset fun j _ => subset_iUnion (fun j => range (E.upper j)) j
  exact ⟨U, hU, hpU, f, g, hf.mono (sdiff_subset_sdiff_right hA),
    hg.mono (sdiff_subset_sdiff_right hB),
    fun x hx => hfg x ⟨hx.1, fun h => hx.2 (h.imp (fun h => hA h) fun h => hB h)⟩⟩

/-- **The piece domains are periodic**: they are zero in the regions that reach the boundary. -/
theorem isPeriodicDomain_dom (D : Fin F.count) :
    IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) E.outerRegions (F.dom D) := by
  refine FloerAnalysis.isPeriodicDomain_of_isSplit (F.isSplit_dom D) fun y hy => ?_
  obtain ⟨hy, q, hq, hqb⟩ := hy
  set R := connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ y with hR
  have hK : IsClosed (E.inclusion '' ⋃ C, F.chart C '' closedFingerStrip) :=
    ((isCompact_iUnion fun C => F.isCompact_closedStrip C).image
      E.isEmbedding.continuous).isClosed
  have hqK : q ∉ E.inclusion '' ⋃ C, F.chart C '' closedFingerStrip := fun h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (E.range_inclusion.subset (image_subset_range _ _ h)).1 hqb
  have hqP : q ∉ closure (E.inclusion '' F.piece D) := fun h =>
    disjoint_left.1 (F.piece_closed D) h hqb
  obtain ⟨_, ⟨hz₁, hz₂⟩, z, hz, rfl⟩ := mem_closure_iff.1 hq _
    (hK.isOpen_compl.inter isClosed_closure.isOpen_compl) ⟨hqK, hqP⟩
  have hz0 : F.dom D z = 0 := by
    rw [F.dom_eq_indicator D fun C' h => hz₁
      (mem_image_of_mem _ (mem_iUnion.2 ⟨C', image_mono fingerStrip_subset h⟩))]
    exact indicator_of_notMem (fun h => hz₂ (subset_closure (mem_image_of_mem _ h))) _
  rw [← hz0]
  exact FloerAnalysis.eq_of_continuousOn_of_isPreconnected (F.isSplit_dom D).continuousOn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn hy) hz

/-- At a sample a combination of the piece domains is the coefficient of its piece. -/
theorem sum_dom_sample (a : Fin F.count → ℤ) (C : Fin F.count) :
    ∑ D, a D * F.dom D (F.sample C) = a C := by
  classical
  have hstrip : ∀ C', F.sample C ∉ F.strip C' := fun C' h => (F.sample_notMem C).2.2 C'
    (image_mono (fingerStrip_subset.trans closedStrip_subset_fingerBox) h)
  rw [Finset.sum_eq_single C (fun D _ hne => ?_) (by simp)]
  · simp [F.dom_eq_indicator C hstrip, F.sample_mem C]
  · rw [F.dom_eq_indicator D hstrip, indicator_of_notMem fun h =>
      hne (F.eq_of_mem_piece h (F.sample_mem C)), mul_zero]

/-- The tip of a finger in its coordinates lies in the rectangle. -/
theorem tip_mem_fingerBox : (((5 / 4 : ℝ) : ℂ)) ∈ fingerBox :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- At the tip of a finger a combination of the piece domains is the parent's coefficient less
the piece's. -/
theorem sum_dom_tip (a : Fin F.count → ℤ) (C : Fin F.count) :
    ∑ D, a D * F.dom D (F.tip C) = (F.parent C).elim 0 a - a C := by
  classical
  have hstrip : ((5 / 4 : ℝ) : ℂ) ∈ fingerStrip :=
    ⟨by norm_num, by norm_num⟩
  have hroot : ((5 / 4 : ℝ) : ℂ) ∉ fingerRoot := fun h => by
    have := h.1
    norm_num at this
  have hpiece : ∀ D, F.tip C ∉ F.piece D :=
    F.tip_notMem C _ tip_mem_fingerBox (by norm_num)
  have hval : ∀ D, F.dom D (F.tip C) =
      (if F.parent C = some D then 1 else 0) - (if D = C then 1 else 0) := fun D => by
    have hp : F.chart C ((5 / 4 : ℝ) : ℂ) ∉ F.piece D := hpiece D
    rw [tip, F.dom_chart C D tip_mem_fingerBox,
      if_neg (not_or.2 ⟨hp, fun h => hroot h.2⟩)]
    simp only [hstrip, and_true]
    ring
  simp only [hval, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases h : F.parent C <;> simp

/-- A tip is off the circles. -/
theorem tip_notMem_circles (C : Fin F.count) :
    F.tip C ∉ circleSet E.lower ∪ circleSet E.upper := by
  rintro (h | h)
  · have := F.levels_subset C ((F.mem_lower C _ tip_mem_fingerBox).1 h)
    norm_num at this
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have := ((F.mem_upper C _ tip_mem_fingerBox j).1 hj).2
    norm_num at this

/-- The ends of the segment at a level are crossings on the pushed circle. -/
theorem edge_mem_crossing (C : Fin F.count) {c : ℝ} (hc : c ∈ F.levels C) (b : Bool) :
    F.edge C c b ∈ circleSet E.lower ∩ range (E.upper (F.arc C)) := by
  obtain ⟨h0, h1⟩ := F.levels_subset C hc
  refine ⟨(F.mem_lower C _ (F.edgePoint_mem_fingerBox hc b)).2 hc,
    (F.mem_upper C _ (F.edgePoint_mem_fingerBox hc b) _).2 ⟨rfl, ?_⟩⟩
  refine ((fingerProfile_eq_iff (c := c) ⟨h0, by linarith⟩).2 ?_).symm
  cases b <;> simp

/-- **Crossings.**  A crossing is an end of a segment, or an old crossing outside all rectangles,
and then not on both separated families. -/
theorem mem_crossing_cases {p : E.Surface} {j : Fin E.size} (hl : p ∈ circleSet E.lower)
    (hu : p ∈ range (E.upper j)) :
    (∃ C, ∃ c ∈ F.levels C, ∃ b, j = F.arc C ∧ p = F.edge C c b) ∨
      ((∀ C, p ∉ F.chart C '' fingerBox) ∧ p ∈ range (F.source j) ∧
        (j ∈ Pu → p ∉ ⋃ i ∈ Pl, range (E.lower i))) := by
  by_cases h : ∃ C, p ∈ F.chart C '' fingerBox
  · obtain ⟨C, z, hz, rfl⟩ := h
    obtain ⟨rfl, hre⟩ := (F.mem_upper C z hz j).1 hu
    have hlev := (F.mem_lower C z hz).1 hl
    have hI := F.levels_subset C hlev
    refine Or.inl ⟨C, z.re, hlev, ?_⟩
    rcases (fingerProfile_eq_iff ⟨hI.1, hI.2.trans (by norm_num)⟩).1 hre.symm with h | h
    · exact ⟨false, rfl, by simp [edge, ← h]⟩
    · exact ⟨true, rfl, by simp [edge, ← h]⟩
  · push Not at h
    have hs := (F.source_eq j p h).2 hu
    refine Or.inr ⟨h, hs, fun hj hp => ?_⟩
    obtain ⟨i, hi, hip⟩ := mem_iUnion₂.1 hp
    exact disjoint_left.1 (F.separated i hi j hj) hip hs

end Sutured.FingerPush

namespace Sutured.FingerSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerSystem E Pl Pu)

include F in
/-- **Admissibility.**  The diagram of a finger system is admissible: a periodic domain that is
nowhere negative has, on every piece, a coefficient between zero and the parent's. -/
theorem isAdmissible : E.IsAdmissible := by
  intro φ hφ hpos
  obtain ⟨a, ha⟩ : ∃ a : Fin F.count → ℤ, ∀ y ∉ circleSet E.lower ∪ circleSet E.upper,
      φ y = ∑ C, a C * F.dom C y :=
    F.span φ hφ fun s hs => hpos s ⟨mem_univ _, (F.spots_notMem s hs).1⟩
  have hnn : ∀ C, 0 ≤ a C := fun C => by
    have h := hpos (F.sample C) ⟨mem_univ _, (F.sample_notMem C).1⟩
    rwa [ha _ (F.sample_notMem C).1, F.sum_dom_sample] at h
  have htip : ∀ C, a C ≤ (F.parent C).elim 0 a := fun C => by
    have h := hpos (F.tip C) ⟨mem_univ _, F.tip_notMem_circles C⟩
    rw [ha _ (F.tip_notMem_circles C), F.sum_dom_tip] at h
    linarith
  have hz : ∀ C, a C = 0 := fun C => by
    induction C using F.parent_wellFounded.induction with
    | h C ih =>
      refine le_antisymm ((htip C).trans ?_) (hnn C)
      cases h : F.parent C with
      | none => simp
      | some C' => simp [ih C' h]
  intro y hy
  rw [ha y hy.2]
  simp [hz]

end Sutured.FingerSystem

end
