/-
The Euler measure of a piece domain on the capped surface.
-/
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer
import Canon.Lemmas.Sutured.NotTaut.FingerDomains
import Canon.Lemmas.Sutured.NotTaut.PieceSides
import Canon.Lemmas.Sutured.NotTaut.WallPushMeasure

/-!
# The Euler measure of a piece domain

On a surface that caps off the pieces, the old circles and the rectangles of the fingers, the
circles of the two families are walls pushed by fingers, so the extension of a piece domain has
the Euler characteristic of the piece as Euler measure.

## Main definitions

* `Sutured.FingerPush.hull`: the compact part that has to be capped off.

## Main results

* `Sutured.FingerPush.isCompact_hull`: it is compact.
* `Sutured.FingerPush.eulerMeasure_extend_dom`: the Euler measure.
-/

noncomputable section

open Set Function Filter Topology
open HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace Sutured

/-- A disc in the open part of a capped surface is one on the capped surface. -/
theorem BalancedDiagram.Capping.isDisc_comp_map {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {E : BalancedDiagram γ}
    {K : Set E.Surface} (Cp : E.Capping K) {Φ : ℂ → E.Surface} {O : Set ℂ}
    (hΦ : BP.IsDisc Φ O) (hO : Φ '' O ⊆ Cp.map.source) : BP.IsDisc (Cp.map ∘ Φ) O := by
  refine ⟨hΦ.isOpen, Cp.isCapOff.contMDiffOn.1.comp hΦ.contMDiffOn
      fun z hz => hO (mem_image_of_mem _ hz),
    fun z hz w hw e => hΦ.injOn hz hw
      (Cp.map.injOn (hO (mem_image_of_mem _ hz)) (hO (mem_image_of_mem _ hw)) e),
    fun z hz => ?_⟩
  have hs := hO (mem_image_of_mem _ hz)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Cp.map (Φ z) :=
    (Cp.isCapOff.contMDiffOn.1.contMDiffAt (Cp.map.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)
  refine BP.det_mfderiv_comp_pos (hΦ.mdifferentiableAt hz) hd (hΦ.det_pos z hz) ?_
  set L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ
    (Surface.CapOff.chartFactor Cp.map (Φ z))).restrictScalars ℝ
  have h1 : HasFDerivAt (chartAt ℂ (Cp.map (Φ z)) ∘ Cp.map ∘ (chartAt ℂ (Φ z)).symm) L
      (chartAt ℂ (Φ z) (Φ z)) :=
    (Surface.CapOff.hasDerivAt_chartFactor ((Cp.isCapOff.mdifferentiableOn _ hs).mdifferentiableAt
      (Cp.map.open_source.mem_nhds hs))).hasFDerivAt.restrictScalars ℝ
  have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Cp.map (Φ z) : ℂ →L[ℝ] ℂ) = L := by
    rw [hd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps,
      fderivWithin_univ]
    exact h1.fderiv
  have hpos : 0 < L.det := by
    rw [det_eq_im_conj_mul]
    have := Complex.normSq_pos.2 (Cp.isCapOff.chartFactor_ne_zero hs)
    simpa [L, Complex.normSq_apply] using this
  exact lt_of_lt_of_eq hpos (congrArg ContinuousLinearMap.det e).symm

namespace FingerPush

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerPush E Pl Pu)

/-- The closed pieces, the rectangles of the fingers and the old circles. -/
def hull : Set E.Surface :=
  (⋃ C, closure (F.piece C)) ∪ (⋃ C, F.chart C '' closure squeezeBox) ∪
    ⋃ j, range (F.source j)

/-- The closure of a piece is compact. -/
theorem isCompact_closure_piece (C : Fin F.count) : IsCompact (closure (F.piece C)) := by
  have : T2Space E.Surface := E.t2Space_surface
  set K := closure (E.inclusion '' F.piece C)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hlevel : K ⊆ {q | E.height q = 0} :=
    closure_minimal (image_subset_iff.2 fun x _ =>
        (E.range_inclusion.subset (mem_range_self x)).2)
      (isClosed_eq E.isGradientLike.2.1.continuous continuous_const)
  have hrange : K ⊆ range E.inclusion := fun q hq => E.range_inclusion.superset
    ⟨((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).2
      (disjoint_left.1 (F.piece_closed C) hq), hlevel hq⟩
  have hpre : IsCompact (E.inclusion ⁻¹' K) := by
    rw [E.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hrange]
    exact hK
  exact hpre.of_isClosed_subset isClosed_closure (closure_minimal
    (fun x hx => subset_closure (mem_image_of_mem _ hx)) hpre.isClosed)

/-- The hull is compact. -/
theorem isCompact_hull : IsCompact F.hull :=
  ((isCompact_iUnion F.isCompact_closure_piece).union (isCompact_iUnion fun C =>
    isCompact_closure_squeezeBox.image_of_continuousOn
      ((F.isDisc C).contMDiffOn.continuousOn.mono closure_squeezeBox_subset))).union
    (isCompact_iUnion fun j =>
      isCompact_range (F.source_isSmoothEmbedding j).isEmbedding.continuous)

/-- In a rectangle the circles of the first family are whole verticals. -/
theorem mem_fixed_of_re_eq {C : Fin F.count} {z w : ℂ} (hz : z ∈ squeezeBox) (hw : w ∈ squeezeBox)
    (hre : w.re = z.re) (h : F.chart C z ∈ ⋃ i ∈ Pl, range (E.lower i)) :
    F.chart C w ∈ ⋃ i ∈ Pl, range (E.lower i) := by
  have : T2Space E.Surface := E.t2Space_surface
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h
  have hlev := (F.mem_lower C z (squeezeBox_subset hz)).1
    (mem_iUnion.2 ⟨i, hzi⟩)
  set γ : ℝ → E.Surface := fun y => F.chart C ⟨z.re, y⟩
  set J := Ioo (-(19 / 20) : ℝ) (19 / 20)
  have hγ : ContinuousOn γ J := by
    refine (F.isDisc C).contMDiffOn.continuousOn.comp ?_
      fun y hy => squeezeBox_subset ⟨hz.1, hy⟩
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  set others : Set E.Surface := ⋃ l ∈ {l | l ≠ i}, range (E.lower l)
  have hoc : IsClosed others := (Set.toFinite _).isClosed_biUnion fun l _ =>
    (isCompact_range (E.isCurveFamily_lower.continuous l)).isClosed
  have hcov : γ '' J ⊆ range (E.lower i) ∪ others := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1
      ((F.mem_lower C ⟨z.re, y⟩ (squeezeBox_subset ⟨hz.1, hy⟩)).2 hlev)
    rcases eq_or_ne l i with rfl | hne
    · exact Or.inl hl
    · exact Or.inr (mem_biUnion hne hl)
  by_contra hno
  have hwmem : γ w.im ∈ γ '' J := mem_image_of_mem _ hw.2
  have hwe : γ w.im = F.chart C w := congrArg (F.chart C) (Complex.ext hre.symm rfl)
  obtain ⟨p, -, hpi, hpo⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Ioo.image _ hγ) (range (E.lower i)) others
    (isCompact_range (E.isCurveFamily_lower.continuous i)).isClosed hoc hcov
    ⟨γ z.im, mem_image_of_mem _ hz.2, hzi⟩
    ⟨γ w.im, hwmem, (hcov hwmem).resolve_left fun hm =>
      hno (mem_iUnion₂.2 ⟨i, hi, hwe ▸ hm⟩)⟩
  obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hpo
  exact disjoint_left.1 (E.lower_pairwise_disjoint hl) hpl hpi

variable {K : Set E.Surface} (Cp : E.Capping K) (hK : F.hull ⊆ K)

/-- The circles of the first family on the capped surface. -/
def cappedFixed (i : Fin Pl.card) : Circle → Cp.Closed :=
  Cp.lower (Pl.equivFin.symm i)

/-- The old circles of the second family on the capped surface. -/
def cappedBefore (j : Fin Pu.card) : Circle → Cp.Closed :=
  Cp.map ∘ F.source (Pu.equivFin.symm j)

/-- The circles of the second family on the capped surface. -/
def cappedAfter (j : Fin Pu.card) : Circle → Cp.Closed :=
  Cp.upper (Pu.equivFin.symm j)

omit F in
/-- The union of the capped circles of a part of a family is the image of the union. -/
theorem iUnion_range_comp_equivFin {P : Finset (Fin E.size)}
    (c : Fin E.size → Circle → E.Surface) :
    ⋃ i : Fin P.card, range (Cp.map ∘ c (P.equivFin.symm i)) =
      Cp.map '' ⋃ i ∈ P, range (c i) := by
  ext y
  simp only [mem_iUnion, range_comp, mem_image, exists_prop]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨x, ⟨_, (P.equivFin.symm i).2, hx⟩, rfl⟩
  · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
    exact ⟨P.equivFin ⟨i, hi⟩, x, by rwa [Equiv.symm_apply_apply], rfl⟩

include hK in
/-- The old circles lie in the open part. -/
theorem range_source_subset (j : Fin E.size) : range (F.source j) ⊆ Cp.map.source := fun _ hx =>
  Cp.subset_source (hK (Or.inr (mem_iUnion.2 ⟨j, hx⟩)))

include hK in
/-- The rectangles lie in the open part. -/
theorem image_squeezeBox_subset (C : Fin F.count) :
    F.chart C '' squeezeBox ⊆ Cp.map.source :=
  (image_mono subset_closure).trans fun _ hx =>
    Cp.subset_source (hK (Or.inl (Or.inr (mem_iUnion.2 ⟨C, hx⟩))))

include hK in
/-- On the capped surface the walls are pushed by the fingers. -/
theorem isWallPush_capped : IsWallPush (fun C => Cp.map ∘ F.chart C)
    (cappedFixed (Pl := Pl) Cp) (F.cappedBefore Cp) (cappedAfter (Pu := Pu) Cp) := by
  have hbox := F.image_squeezeBox_subset Cp hK
  have hsrc := F.range_source_subset Cp hK
  have hPl : (⋃ i ∈ Pl, range (E.lower i)) ⊆ Cp.map.source :=
    iUnion₂_subset fun i _ => Cp.lower_mem_source i
  have hPu : (⋃ j ∈ Pu, range (F.source j)) ⊆ Cp.map.source := iUnion₂_subset fun j _ => hsrc j
  have hPu' : (⋃ j ∈ Pu, range (E.upper j)) ⊆ Cp.map.source :=
    iUnion₂_subset fun j _ => Cp.upper_mem_source j
  have hfix : ⋃ i, range (cappedFixed (Pl := Pl) Cp i) =
      Cp.map '' ⋃ i ∈ Pl, range (E.lower i) := iUnion_range_comp_equivFin Cp E.lower
  have hbef : ⋃ j, range (F.cappedBefore Cp j) = Cp.map '' ⋃ j ∈ Pu, range (F.source j) :=
    iUnion_range_comp_equivFin Cp F.source
  have haft : ⋃ j, range (cappedAfter (Pu := Pu) Cp j) =
      Cp.map '' ⋃ j ∈ Pu, range (E.upper j) := iUnion_range_comp_equivFin Cp E.upper
  have himg : ∀ {s t : Set E.Surface}, Disjoint s t → s ⊆ Cp.map.source →
      t ⊆ Cp.map.source → Disjoint (Cp.map '' s) (Cp.map '' t) := fun h hs ht => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    rw [Cp.map.injOn (ht hy) (hs hx) he] at hy
    exact disjoint_left.1 h hx hy
  have hmem : ∀ (C) {z}, z ∈ squeezeBox → ∀ {s : Set E.Surface}, s ⊆ Cp.map.source →
      (Cp.map (F.chart C z) ∈ Cp.map '' s ↔ F.chart C z ∈ s) := fun C z hz s hs =>
    Cp.map.injOn.mem_image_iff hs (hbox C (mem_image_of_mem _ hz))
  refine ⟨fun C => Cp.isDisc_comp_map ((F.isDisc C).mono isOpen_squeezeBox squeezeBox_subset)
      (hbox C), fun C C' hne => ?_, fun i => Cp.lower_isSmoothEmbedding _,
    fun j => Cp.isCapOff.isSmoothEmbedding_comp (F.source_isSmoothEmbedding _) (hsrc _),
    fun j => Cp.upper_isSmoothEmbedding _, ?_, fun j j' hne => Cp.upper_disjoint
      fun e => hne (Pu.equivFin.symm.injective (Subtype.ext e)),
    fun C => ⟨F.levels C, (F.levels C).finite_toSet, fun z hz h => ?_⟩,
    fun C z hz h w hw hre => ?_, fun C z hz => ?_, fun C z hz => ?_, fun x hx => ?_⟩
  · simp only [image_comp]
    exact himg ((F.chart_disjoint hne).mono
      (image_mono squeezeBox_subset) (image_mono squeezeBox_subset)) (hbox C) (hbox C')
  · intro k k' hne
    induction k using Fin.addCases with
    | left i =>
      induction k' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left]
        exact Cp.lower_disjoint fun e => hne
          (congrArg _ (Pl.equivFin.symm.injective (Subtype.ext e)))
      | right j =>
        simp only [Fin.append_left, Fin.append_right, cappedFixed, cappedBefore,
          BalancedDiagram.Capping.lower, range_comp]
        exact himg (F.separated _ (Pl.equivFin.symm i).2 _ (Pu.equivFin.symm j).2)
          (Cp.lower_mem_source _) (hsrc _)
    | right j =>
      induction k' using Fin.addCases with
      | left i =>
        simp only [Fin.append_left, Fin.append_right, cappedFixed, cappedBefore,
          BalancedDiagram.Capping.lower, range_comp]
        exact (himg (F.separated _ (Pl.equivFin.symm i).2 _ (Pu.equivFin.symm j).2)
          (Cp.lower_mem_source _) (hsrc _)).symm
      | right j' =>
        simp only [Fin.append_right, cappedBefore, range_comp]
        exact himg (F.source_pairwise_disjoint fun e => hne
          (congrArg _ (Pu.equivFin.symm.injective (Subtype.ext e)))) (hsrc _) (hsrc _)
  · rw [comp_apply, hfix, hmem C hz hPl] at h
    exact Finset.mem_coe.2 ((F.mem_lower C z (squeezeBox_subset hz)).1
      (iUnion₂_subset (fun i _ => subset_iUnion (fun i => range (E.lower i)) i) h))
  · rw [comp_apply, hfix, hmem C hz hPl] at h
    rw [comp_apply, hfix, hmem C hw hPl]
    exact F.mem_fixed_of_re_eq hz hw hre h
  · rw [comp_apply, hbef, hmem C hz hPu, mem_iUnion₂]
    exact ⟨fun ⟨j, _, hj⟩ => ((F.mem_source C z (squeezeBox_subset hz) j).1 hj).2, fun h =>
      ⟨F.arc C, F.arc_mem C, (F.mem_source C z (squeezeBox_subset hz) _).2 ⟨rfl, h⟩⟩⟩
  · rw [comp_apply, haft, hmem C hz hPu', mem_iUnion₂]
    exact ⟨fun ⟨j, _, hj⟩ => ((F.mem_upper C z (squeezeBox_subset hz) j).1 hj).2, fun h =>
      ⟨F.arc C, F.arc_mem C, (F.mem_upper C z (squeezeBox_subset hz) _).2 ⟨rfl, h⟩⟩⟩
  · rw [hbef, haft]
    have key : ∀ p ∈ Cp.map.source, Cp.map p = x →
        (p ∈ ⋃ j ∈ Pu, range (F.source j) ↔ p ∈ ⋃ j ∈ Pu, range (E.upper j)) := fun p hp hpx => by
      simp only [mem_iUnion₂]
      refine exists_congr fun j => exists_congr fun _ =>
        F.mem_source_iff_of_notMem (fun C hC => hx (mem_iUnion.2 ⟨C, ?_⟩)) j
      rw [image_comp]
      exact ⟨p, hC, hpx⟩
    exact ⟨fun ⟨p, hp, hpx⟩ => ⟨p, (key p (hPu hp) hpx).1 hp, hpx⟩,
      fun ⟨p, hp, hpx⟩ => ⟨p, (key p (hPu' hp) hpx).2 hp, hpx⟩⟩

include hK in
/-- **The Euler measure of a piece domain.** -/
theorem eulerMeasure_extend_dom (D : Fin F.count) :
    eulerMeasure (range ∘ Cp.lower) (range ∘ Cp.upper) (Cp.extend (F.dom D)) =
      AlgebraicTopology.eulerCharacteristic ↥(F.piece D) := by
  classical
  have : T2Space E.Surface := E.t2Space_surface
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  have hsrc := F.range_source_subset Cp hK
  have hPl : (⋃ i ∈ Pl, range (E.lower i)) ⊆ Cp.map.source :=
    iUnion₂_subset fun i _ => Cp.lower_mem_source i
  have hPu' : (⋃ j ∈ Pu, range (E.upper j)) ⊆ Cp.map.source :=
    iUnion₂_subset fun j _ => Cp.upper_mem_source j
  have hWs : F.walls ⊆ Cp.map.source := union_subset hPl (iUnion₂_subset fun j _ => hsrc j)
  set L : Set E.Surface := closure (F.piece D) ∪ ⋃ C, F.chart C '' closedFingerStrip
  have hLc : IsCompact L :=
    (F.isCompact_closure_piece D).union (isCompact_iUnion F.isCompact_closedStrip)
  have hclP : closure (F.piece D) ⊆ Cp.map.source := fun x hx =>
    Cp.subset_source (hK (Or.inl (Or.inl (mem_iUnion.2 ⟨D, hx⟩))))
  have hLs : L ⊆ Cp.map.source := union_subset hclP (iUnion_subset fun C =>
    (image_mono (closedFingerStrip_subset_squeezeCore.trans squeezeCore_subset)).trans
      (F.image_squeezeBox_subset Cp hK C))
  have hstrip : ∀ {x}, x ∉ (⋃ C, F.chart C '' closedFingerStrip) →
      F.dom D x = (F.piece D).indicator 1 x := fun hx => F.dom_eq_indicator D fun C h =>
    hx (mem_iUnion.2 ⟨C, image_mono fingerStrip_subset h⟩)
  have hf0 : ∀ x ∉ L, F.dom D x = 0 := fun x hx => by
    rw [hstrip fun h => hx (Or.inr h),
      indicator_of_notMem fun h => hx (Or.inl (subset_closure h))]
  have hfull : IsSplit (circleSet Cp.lower) (circleSet Cp.upper) (Cp.extend (F.dom D)) := by
    have h := Cp.isSplit_extend (iUnion_subset Cp.lower_mem_source)
      (iUnion_subset Cp.upper_mem_source) hLc hLs hf0 (F.isSplit_dom D)
    have e₁ : circleSet Cp.lower = Cp.map '' circleSet E.lower := by
      simp [circleSet, BalancedDiagram.Capping.lower, range_comp, image_iUnion]
    have e₂ : circleSet Cp.upper = Cp.map '' circleSet E.upper := by
      simp [circleSet, BalancedDiagram.Capping.upper, range_comp, image_iUnion]
    rw [e₁, e₂]
    exact h
  have hsplit : IsSplit (circleSet (cappedFixed (Pl := Pl) Cp))
      (circleSet (cappedAfter (Pu := Pu) Cp)) (Cp.extend (F.dom D)) := by
    have h := Cp.isSplit_extend hPl hPu' hLc hLs hf0 (F.isSplit_dom_families D)
    rw [← iUnion_range_comp_equivFin Cp E.lower, ← iUnion_range_comp_equivFin Cp E.upper] at h
    exact h
  have hreg : ∀ R ∈ regions (range ∘ Cp.lower) (range ∘ Cp.upper), ∀ x ∈ R,
      Cp.extend (F.dom D) x = regionValue (Cp.extend (F.dom D)) R := by
    rintro R ⟨q, -, rfl⟩ x hx
    rw [regionValue, dif_pos ⟨x, hx⟩]
    exact eq_of_continuousOn_of_isPreconnected hfull.continuousOn
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hx
      (Nonempty.some_mem _)
  set P : Set Cp.Closed := Cp.map '' F.piece D
  have hPs : F.piece D ⊆ Cp.map.source := subset_closure.trans hclP
  have hW : ⋃ k, range (Fin.append (cappedFixed (Pl := Pl) Cp) (F.cappedBefore Cp) k) =
      Cp.map '' F.walls := by
    rw [IsWallPush.iUnion_walls, walls, image_union]
    exact congrArg₂ (· ∪ ·) (iUnion_range_comp_equivFin Cp E.lower)
      (iUnion_range_comp_equivFin Cp F.source)
  have hclPi : closure P ⊆ Cp.map '' closure (F.piece D) :=
    closure_minimal (image_mono subset_closure) ((F.isCompact_closure_piece D).image_of_continuousOn
      (Cp.map.continuousOn.mono hclP)).isClosed
  have hPo : IsOpen P :=
    Cp.map.isOpen_image_of_subset_source (F.isOpen_piece D) hPs
  have hm := (F.isWallPush_capped Cp hK).eulerMeasure_eq Cp.lower_isSmoothEmbedding
    Cp.lower_disjoint Cp.upper_isSmoothEmbedding Cp.upper_disjoint
    (fun i j s t h => Cp.transverse i j s t h) (fun i => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩) hreg hsplit
    (P := P) hPo ?_ (Nonempty.image _ ⟨F.sample D, F.sample_mem D⟩) ?_ ?_
    (o := Cp.base) ?_ ?_
  · refine hm.trans ?_
    exact congrArg (fun n : ℤ => (n : ℚ)) (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      ((Cp.map.homeomorphOfImageSubsetSource hPs rfl)).symm)
  · simp only [P, F.piece_eq] at hPs ⊢
    exact (isPreconnected_connectedComponentIn.image _ (Cp.map.continuousOn.mono hPs) :)
  · rintro _ ⟨x, hx, rfl⟩ h
    rw [hW, Cp.map.injOn.mem_image_iff hWs (hPs hx)] at h
    exact F.piece_subset D hx h
  · rw [hW]
    rintro y ⟨hy, hyi⟩
    obtain ⟨x, hx, rfl⟩ := hclPi hy
    refine mem_image_of_mem _ (by_contra fun hxW => hyi ?_)
    rw [hPo.interior_eq]
    rw [F.piece_eq] at hx
    refine mem_image_of_mem _ ?_
    rw [F.piece_eq]
    exact mem_component_of_mem_closure F.isClosed_walls hx hxW
  · rw [hW]
    rintro (h | ⟨x, hx, he⟩)
    · obtain ⟨x, hx, he⟩ := hclPi h
      exact Cp.base_notMem (he ▸ Cp.map.map_source (hclP hx))
    · exact Cp.base_notMem (he ▸ Cp.map.map_source (hWs hx))
  · intro y hy
    by_cases hyt : y ∈ Cp.map.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Cp.map.source, Cp.map x = y :=
        ⟨_, Cp.map.map_target hyt, Cp.map.right_inv hyt⟩
      rw [Cp.extend_map _ hx, hstrip fun h => hy (by
        obtain ⟨C, hC⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨C, by rw [image_comp]; exact mem_image_of_mem _ hC⟩)]
      simp only [indicator_apply, P, Cp.map.injOn.mem_image_iff hPs hx, Pi.one_apply]
    · rw [Cp.extend_of_notMem _ hyt, indicator_of_notMem fun h => ?_]
      obtain ⟨x, hx, rfl⟩ := h
      exact hyt (Cp.map.map_source (hPs hx))

end FingerPush

end Sutured

end
