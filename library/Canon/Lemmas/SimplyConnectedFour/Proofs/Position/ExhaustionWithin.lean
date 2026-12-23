/-
Finite generation for the complement of crossed surfaces inside an open set with a tame end.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.Exhaustion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The complement of crossed surfaces inside an open set

Let `O` be open, with the property that for every compact `L ⊆ O` a homotopy of `O`, fixed on `L`
and keeping the rest of `O` off `L`, carries `O` into a compact subset.  If `S` is compact in `O`
and is in coordinates a plane or two crossed planes, pushing away from `S` first and then along
this homotopy carries `O \ S` into a compact subset, so its fundamental group is finitely
generated.  The complement of a point of a manifold and the interior of a compact manifold with
boundary have this property.

## Main definitions

* `SimplyConnectedFour.HasTameEnd`: the property of the open set.

## Main results

* `SimplyConnectedFour.fg_fundamentalGroup_diff`: the group is finitely generated.
* `SimplyConnectedFour.hasTameEnd_compl_singleton`: the complement of an interior point.
* `SimplyConnectedFour.hasTameEnd_image_interior`: the interior of a compact manifold.
-/

open Set Topology Filter Metric Module unitInterval

noncomputable section

namespace SimplyConnectedFour

variable {M : Type*} [TopologicalSpace M]

/-- For every compact `L` in `O` a homotopy of `O` from the identity, fixed on `L` and bringing no
other point into `L`, ends in a compact subset of `O`. -/
def HasTameEnd (O : Set M) : Prop :=
  ∀ L ⊆ O, IsCompact L → ∃ (h : I × M → M) (C : Set M),
    ContinuousOn h (univ ×ˢ O) ∧ (∀ t, ∀ x ∈ O, h (t, x) ∈ O) ∧ (∀ x ∈ O, h (0, x) = x) ∧
      (∀ t, ∀ x ∈ L, h (t, x) = x) ∧ (∀ t, ∀ x ∈ O \ L, h (t, x) ∉ L) ∧
      IsCompact C ∧ C ⊆ O ∧ ∀ x ∈ O, h (1, x) ∈ C

/-- A corner chart shrunk into a neighbourhood of its centre. -/
theorem IsCornerChart.exists_range_subset {S : Set M} {c : ℝ} {e : ℂ × ℂ → M}
    (he : IsCornerChart S c e) {O : Set M} (hO : IsOpen O) (h0 : e 0 ∈ O) :
    ∃ e', IsCornerChart S c e' ∧ e' 0 = e 0 ∧ range e' ⊆ O := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage he.isOpenEmbedding.continuous) 0 h0
  let b : ℂ → ℂ := OpenPartialHomeomorph.univBall 0 r
  have hb : IsOpenEmbedding b :=
    OpenPartialHomeomorph.isOpenEmbedding _ (OpenPartialHomeomorph.univBall_source _ _)
  have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hiff : ∀ z, b z = 0 ↔ z = 0 :=
    fun z => ⟨fun h => hb.injective (h.trans hb0.symm), fun h => h ▸ hb0⟩
  refine ⟨e ∘ Prod.map b b, ⟨he.isOpenEmbedding.comp (hb.prodMap hb), he.eq_zero_or_one,
    fun p => by simp [he.mem_iff, hiff]⟩, ?_, ?_⟩
  · show e (b 0, b 0) = e 0
    rw [hb0]
    rfl
  · rintro _ ⟨⟨z, w⟩, rfl⟩
    refine hrO ?_
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, ← mem_ball_zero_iff,
      ← mem_ball_zero_iff]
    exact ⟨(OpenPartialHomeomorph.univBall_target (0 : ℂ) hr).le
      ((OpenPartialHomeomorph.univBall _ r).map_source (by simp)),
      (OpenPartialHomeomorph.univBall_target (0 : ℂ) hr).le
      ((OpenPartialHomeomorph.univBall _ r).map_source (by simp))⟩

/-- **Finite generation inside an open set.**  Let `O` be open with a tame end in a locally
compact Hausdorff space with small simply connected open neighbourhoods, and `S` compact in `O`,
locally a plane or two crossed planes.  The fundamental group of `O \ S` is finitely generated. -/
theorem fg_fundamentalGroup_diff [T2Space M] [LocallyCompactSpace M] {O S : Set M}
    (hO : IsOpen O) (hend : HasTameEnd O) (hS : IsCompact S) (hSO : S ⊆ O)
    (hchart : ∀ y ∈ S, ∃ c e, IsCornerChart S c e ∧ e 0 = y)
    (hsc : ∀ (x : M), ∀ N ∈ 𝓝 x, ∃ U ⊆ N, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U)
    [PathConnectedSpace ↥(O \ S)] (x₀ : ↥(O \ S)) :
    Group.FG (FundamentalGroup ↥(O \ S) x₀) := by
  set T : Set ↥O := Subtype.val ⁻¹' S
  have : LocallyCompactSpace ↥O := hO.locallyCompactSpace
  have hT : IsCompact T := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hSO]
    exact hS
  have hTchart : ∀ y ∈ T, ∃ c e, IsCornerChart T c e ∧ e 0 = y := fun y hy => by
    obtain ⟨c, e, he, hey⟩ := hchart _ hy
    obtain ⟨e', he', h0, hr⟩ := he.exists_range_subset hO (hey ▸ y.2)
    let f : ℂ × ℂ → ↥O := fun z => ⟨e' z, hr (mem_range_self z)⟩
    have hf : IsOpenEmbedding f := by
      refine ⟨he'.isOpenEmbedding.isEmbedding.codRestrict O _, ?_⟩
      have : range f = Subtype.val ⁻¹' range e' := Set.ext fun z =>
        ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
      rw [this]
      exact he'.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
    exact ⟨c, f, ⟨hf, he'.eq_zero_or_one, fun p => he'.mem_iff p⟩,
      Subtype.ext (h0.trans hey)⟩
  obtain ⟨f, hf, hav⟩ := exists_homotopic_avoid hT hTchart
  obtain ⟨L, hLc, hSL, hLO⟩ := exists_compact_between hS hO hSO
  obtain ⟨h, C, hhc, hhO, hh0, hhL, hhoff, hCc, hCO, hh1⟩ := hend L hLO hLc
  -- the end homotopy on the complement of `S`
  have hmem : ∀ (t : I) (x : ↥Tᶜ), h (t, ((x : ↥O) : M)) ∉ S := fun t x hx => by
    by_cases hxL : ((x : ↥O) : M) ∈ L
    · rw [hhL t _ hxL] at hx
      exact x.2 hx
    · exact hhoff t _ ⟨(x : ↥O).2, hxL⟩ (interior_subset (hSL hx))
  let H : C(I × ↥Tᶜ, ↥Tᶜ) := ⟨fun q => ⟨⟨h (q.1, ((q.2 : ↥O) : M)), hhO _ _ (q.2 : ↥O).2⟩,
    hmem q.1 q.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact hhc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))) fun q => ⟨mem_univ _, (q.2 : ↥O).2⟩⟩
  let g : C(↥Tᶜ, ↥Tᶜ) := H.comp ⟨fun x => (1, x), by fun_prop⟩
  have hg : (ContinuousMap.id ↥Tᶜ).Homotopic g := ⟨{
    toContinuousMap := H
    map_zero_left := fun x => Subtype.ext (Subtype.ext (hh0 _ (x : ↥O).2))
    map_one_left := fun _ => rfl }⟩
  -- its range avoids a neighbourhood of `S`
  choose! N hN hNav using hav
  set V : Set ↥O := (⋃ y ∈ T, interior (N y)) ∩ Subtype.val ⁻¹' interior L
  have hV : IsOpen V := (isOpen_biUnion fun y _ => isOpen_interior).inter
    (isOpen_interior.preimage continuous_subtype_val)
  have hTV : T ⊆ V := fun y hy =>
    ⟨mem_biUnion hy (mem_interior_iff_mem_nhds.2 (hN y hy)), hSL hy⟩
  set K : Set ↥Tᶜ := Subtype.val ⁻¹' ((Subtype.val ⁻¹' C) \ V)
  have hK : IsCompact K := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun y (hy : y ∈ (Subtype.val ⁻¹' C) \ V) =>
        show y ∈ Tᶜ from fun hyT => hy.2 (hTV hyT)]
    refine IsCompact.diff ?_ hV
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hCO]
    exact hCc
  have hrK : range (g.comp f) ⊆ K := by
    rintro _ ⟨x, rfl⟩
    refine ⟨hh1 _ ((f x : ↥Tᶜ) : ↥O).2, fun hx => ?_⟩
    obtain ⟨hxN, hxL⟩ := hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxN
    have hfL : (((f x : ↥Tᶜ) : ↥O) : M) ∈ L := by
      by_contra hn
      exact hhoff 1 _ ⟨((f x : ↥Tᶜ) : ↥O).2, hn⟩ (interior_subset hxL)
    have he : ((g.comp f x : ↥Tᶜ) : ↥O) = (f x : ↥Tᶜ) := Subtype.ext (hhL 1 _ hfL)
    exact hNav y hy x (he ▸ interior_subset hxy)
  have hTsc : ∀ (x : ↥O), ∀ N ∈ 𝓝 x, ∃ U ⊆ N, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U :=
    fun x N hN => by
    obtain ⟨U, hUN, hU, hxU, hUsc⟩ :=
      hsc x _ (hO.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hN)
    refine ⟨Subtype.val ⁻¹' U, fun y hy => ?_, hU.preimage continuous_subtype_val, hxU, ?_⟩
    · obtain ⟨z, hz, hzy⟩ := hUN hy
      exact Subtype.ext hzy ▸ hz
    · rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 fun y hy => ?_]
      · exact hUsc
      · obtain ⟨z, -, rfl⟩ := hUN hy
        exact z.2
  -- back to the set
  let φ : ↥Tᶜ ≃ₜ ↥(O \ S) :=
    { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : PathConnectedSpace ↥Tᶜ := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  have hfg : Group.FG (FundamentalGroup ↥Tᶜ (φ.symm x₀)) :=
    fg_fundamentalGroup_compl_of_homotopic hT.isClosed hTsc hK hrK (by simpa using hg.comp hf) _
  exact Group.fg_of_surjective
    (f := FundamentalGroup.map (φ : C(↥Tᶜ, ↥(O \ S))) (φ.symm x₀))
    (FundamentalGroup.map_homeomorph_bijective φ _).2

/-- **The complement of an interior point** of a compact manifold has a tame end. -/
theorem hasTameEnd_compl_singleton {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] {J : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [T2Space M] [CompactSpace M] {p : M} (hp : J.IsInteriorPoint p) :
    HasTameEnd ({p}ᶜ : Set M) := by
  classical
  intro L hL hLc
  obtain ⟨U, hU, hpU, ⟨e⟩⟩ :=
    Manifold.exists_homeomorph_euclideanSpace_of_isInteriorPoint rfl hp
  obtain ⟨r, hr, hrL⟩ := Metric.isOpen_iff.1
    ((hLc.isClosed.isOpen_compl.preimage continuous_subtype_val).preimage e.symm.continuous)
    (e ⟨p, hpU⟩) (by simpa using fun h => hL h rfl)
  let b := OpenPartialHomeomorph.univBall (e ⟨p, hpU⟩) r
  let φ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M := fun y => e.symm (b y)
  have hφ : IsOpenEmbedding φ := hU.isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp
    (b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)))
  have hφ0 : φ 0 = p := by simp [φ, b]
  have hφL : ∀ y, φ y ∉ L := fun y => hrL
    ((OpenPartialHomeomorph.univBall_target _ hr).le (b.map_source (by simp [b])))
  set B := φ '' closedBall 0 1
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  let T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (finrank ℝ E))) M :=
    hφ.toOpenPartialHomeomorph φ
  have hT : ∀ y, T.symm (φ y) = y := fun y => hφ.toOpenPartialHomeomorph_left_inv φ
  let h : I × M → M := fun q =>
    if q.2 ∈ range φ then φ (pushScale (q.1 : ℝ) (T.symm q.2) • T.symm q.2) else q.2
  have hh : ∀ t y, h (t, φ y) = φ (pushScale (t : ℝ) y • y) := fun t y => by
    simp only [h, if_pos (mem_range_self y), hT]
  have hout : ∀ t, ∀ x ∉ B, h (t, x) = x := fun t x hx => by
    by_cases hr' : x ∈ range φ
    · obtain ⟨y, rfl⟩ := hr'
      have hy : 1 < ‖y‖ := lt_of_not_ge fun hy => hx ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩
      rw [hh, pushScale_eq_one t.2.2 (by linarith), one_smul]
    · simp only [h, if_neg hr']
  have hne : ∀ x ∈ ({p}ᶜ : Set M), ∀ y, φ y = x → y ≠ 0 := fun x hx y hy h0 =>
    hx (by rw [← hy, h0, hφ0]; rfl)
  refine ⟨h, (φ '' ball 0 (1 / 2))ᶜ, ?_, fun t x hx => ?_, fun x hx => ?_, fun t x hx => ?_,
    fun t x hx hxL => ?_, (hφ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact,
    fun x hx hxp => hx ⟨0, mem_ball_self one_half_pos, hφ0.trans hxp.symm⟩, fun x hx => ?_⟩
  · intro q hq
    by_cases hr' : q.2 ∈ range φ
    · have hev : {q' : I × M | q'.2 ∈ range φ ∧ q'.2 ≠ p} ∈ 𝓝 q :=
        ((hφ.isOpen_range.inter isOpen_compl_singleton).preimage continuous_snd).mem_nhds
          ⟨hr', hq.2⟩
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.congr (f := fun q' : I × M =>
        φ (pushScale (q'.1 : ℝ) (T.symm q'.2) • T.symm q'.2)) ?_
        (eventually_of_mem hev fun q' hq' => (if_pos hq'.1).symm)
      obtain ⟨y, hy⟩ := hr'
      have hT' : ContinuousAt T.symm q.2 := T.continuousAt_symm (by
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨y, hy⟩)
      have hT'' : ContinuousAt (fun q' : I × M => T.symm q'.2) q := hT'.comp continuousAt_snd
      refine hφ.continuous.continuousAt.comp (ContinuousAt.fun_smul ?_ hT'')
      refine continuousAt_const.sup ((continuous_subtype_val.comp continuous_fst).continuousAt.div
        (continuousAt_const.mul hT''.norm) ?_)
      rw [← hy, hT]
      simpa using hne _ hq.2 y hy
    · refine ContinuousAt.continuousWithinAt (continuousAt_snd.congr ?_)
      filter_upwards [(hB.isOpen_compl.preimage continuous_snd).mem_nhds fun h' => hr'
        (image_subset_range _ _ h')] with q' hq'
      exact (hout q'.1 q'.2 hq').symm
  · by_cases hr' : x ∈ range φ
    · obtain ⟨y, rfl⟩ := hr'
      rw [hh]
      exact fun hp' => smul_ne_zero (pushScale_pos _ _).ne' (hne _ hx y rfl)
        (hφ.injective (hp'.trans hφ0.symm))
    · simpa only [h, if_neg hr'] using hx
  · by_cases hr' : x ∈ range φ
    · obtain ⟨y, rfl⟩ := hr'
      rw [hh, show ((0 : I) : ℝ) = 0 from rfl, pushScale_zero, one_smul]
    · simp only [h, if_neg hr']
  · exact hout t x fun ⟨y, _, hy⟩ => hφL y (hy ▸ hx)
  · by_cases hr' : x ∈ range φ
    · obtain ⟨y, rfl⟩ := hr'
      rw [hh] at hxL
      exact hφL _ hxL
    · simp only [h, if_neg hr'] at hxL
      exact hx.2 hxL
  · by_cases hr' : x ∈ range φ
    · obtain ⟨y, rfl⟩ := hr'
      rw [hh, show ((1 : I) : ℝ) = 1 from rfl]
      rintro ⟨z, hz, hzy⟩
      rw [hφ.injective hzy, mem_ball_zero_iff, norm_pushScale_smul (hne _ hx y rfl)] at hz
      exact not_lt.2 (le_max_right _ _) hz
    · simp only [h, if_neg hr']
      exact fun h' => hr' (image_subset_range _ _ h')

/-- **The interior of a compact manifold** mapped injectively has a tame end in the image. -/
theorem hasTameEnd_image_interior [T2Space M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X]
    [IsManifold J 1 X] {j : X → M} (hjc : Continuous j) (hji : Function.Injective j) :
    HasTameEnd (j '' J.interior X) := by
  intro L hL hLc
  have hj : IsClosedEmbedding j := hjc.isClosedEmbedding hji
  have hLi : j ⁻¹' L ⊆ J.interior X := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hL hx
    exact hji hyx ▸ hy
  obtain ⟨g, hgc, hg0, hgL, hgoff, hgint, hg1⟩ := Manifold.exists_interiorPush_fixing
    (hLc.isClosed.preimage hjc) hLi isCompact_univ
  have hcont : ∀ t, Continuous fun x => g (t, x) := fun t =>
    hgc.comp (continuous_const.prodMk continuous_id)
  classical
  let h : I × M → M := fun q =>
    if hq : q.2 ∈ range j then j (g (q.1, hj.isEmbedding.toHomeomorph.symm ⟨q.2, hq⟩)) else q.2
  have hh : ∀ t x, h (t, j x) = j (g (t, x)) := fun t x => by
    simp only [h, dif_pos (mem_range_self x)]
    exact congrArg (fun y => j (g (t, y))) (hj.isEmbedding.toHomeomorph.symm_apply_apply x)
  refine ⟨h, j '' ((fun x => g (1, x)) '' univ), ?_, ?_, ?_, ?_, ?_,
    (isCompact_univ.image (hcont 1)).image hjc, ?_, ?_⟩
  · have hsub : ((univ : Set I) ×ˢ (j '' J.interior X)) ⊆ {q | q.2 ∈ range j} :=
      fun q hq => image_subset_range _ _ hq.2
    refine ContinuousOn.mono ?_ hsub
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hjc.comp (hgc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (hj.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.2))))).congr
          fun q => Eq.symm (a := h q.1) (dif_pos q.2)
  · rintro t _ ⟨x, hx, rfl⟩
    exact hh t x ▸ mem_image_of_mem j (hgint t x hx)
  · rintro _ ⟨x, -, rfl⟩
    rw [hh, hg0]
  · intro t y hy
    obtain ⟨x, -, rfl⟩ := hL hy
    rw [hh, hgL t x hy]
  · rintro t _ ⟨⟨x, -, rfl⟩, hx⟩
    rw [hh]
    exact hgoff t x hx
  · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact mem_image_of_mem j (hg1 x (mem_univ x))
  · rintro _ ⟨x, -, rfl⟩
    rw [hh]
    exact mem_image_of_mem j (mem_image_of_mem _ (mem_univ x))

end SimplyConnectedFour
