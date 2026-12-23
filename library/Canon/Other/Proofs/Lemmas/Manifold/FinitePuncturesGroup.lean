import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A compact manifold without finitely many points

Pushing away from each removed point inside a small closed ball of a chart deforms a compact
manifold without finitely many points into the compact complement of the open balls. Hence its
fundamental group is finitely generated.
-/

noncomputable section

open Set Filter Metric
open scoped unitInterval Topology Manifold

namespace Canon

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial push away from `c`: at the final time the points nearer to `c` than `ε` reach
distance `ε`, the others stay. -/
private def pushAway (c : E) (ε : ℝ) (s : ℝ) (y : E) : E :=
  c + (1 + s * (max (ε / ‖y - c‖) 1 - 1)) • (y - c)

private lemma pushAway_zero (c : E) (ε : ℝ) (y : E) : pushAway c ε 0 y = y := by
  simp [pushAway]

private lemma pushAway_of_le {c y : E} {ε : ℝ} (s : ℝ) (hε : 0 < ε) (hy : ε ≤ ‖y - c‖) :
    pushAway c ε s y = y := by
  simp [pushAway, max_eq_right ((div_le_one (hε.trans_le hy)).2 hy)]

private lemma continuousAt_pushAway {c y : E} {ε : ℝ} {s : ℝ} (hy : y ≠ c) :
    ContinuousAt (fun q : ℝ × E => pushAway c ε q.1 q.2) (s, y) := by
  have h : ‖y - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  unfold pushAway
  fun_prop (disch := exact h)

private lemma norm_pushAway_sub {c y : E} {ε : ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : y ≠ c) (hyε : ‖y - c‖ ≤ ε) :
    ‖pushAway c ε s y - c‖ = ‖y - c‖ + s * (ε - ‖y - c‖) := by
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : 1 ≤ ε / ‖y - c‖ := (one_le_div hn).2 hyε
  rw [pushAway, add_sub_cancel_left, norm_smul, max_eq_left h1, Real.norm_eq_abs, abs_of_pos
    (by nlinarith [hs.1])]
  field_simp

end Push

variable {S : Type*} [TopologicalSpace S]

/-- A compact manifold without finitely many points is deformed into a compact set by pushing away
from the removed points in charts. -/
theorem exists_homotopic_isCompact_of_finite (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E S] [T2Space S] [CompactSpace S] {V : Set S}
    (hV : V.Finite) :
    ∃ (r : C(↥Vᶜ, ↥Vᶜ)) (C : Set ↥Vᶜ), IsCompact C ∧ range r ⊆ C ∧
      (ContinuousMap.id ↥Vᶜ).Homotopic r := by
  classical
  obtain ⟨W, hW, hWd⟩ := hV.t2_separation
  let e : S → OpenPartialHomeomorph S E := fun v => chartAt E v
  have hopen : ∀ v, IsOpen ((e v).target ∩ (e v).symm ⁻¹' W v) := fun v =>
    (e v).isOpen_inter_preimage_symm (hW v).2
  have hmem : ∀ v, e v v ∈ (e v).target ∩ (e v).symm ⁻¹' W v := fun v =>
    ⟨(e v).map_source (mem_chart_source E v),
      by rw [mem_preimage, (e v).left_inv (mem_chart_source E v)]; exact (hW v).1⟩
  choose ε hε hεsub using fun v =>
    nhds_basis_closedBall.mem_iff.1 ((hopen v).mem_nhds (hmem v))
  let D : S → Set S := fun v => (e v).symm '' closedBall (e v v) (ε v)
  have hDW : ∀ v, D v ⊆ W v := fun v => by
    rintro _ ⟨y, hy, rfl⟩
    exact (hεsub v hy).2
  have hDsrc : ∀ v, D v ⊆ (e v).source := fun v => by
    rintro _ ⟨y, hy, rfl⟩
    exact (e v).map_target (hεsub v hy).1
  have hDc : ∀ v, IsCompact (D v) := fun v => (isCompact_closedBall _ _).image_of_continuousOn
    ((e v).continuousOn_symm.mono fun y hy => (hεsub v hy).1)
  have hDnorm : ∀ v x, x ∈ (e v).source → (x ∈ D v ↔ ‖e v x - e v v‖ ≤ ε v) := by
    intro v x hx
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [(e v).right_inv (hεsub v hy).1]
      exact mem_closedBall_iff_norm.1 hy
    · exact fun h => ⟨e v x, mem_closedBall_iff_norm.2 h, (e v).left_inv hx⟩
  have huniq : ∀ v ∈ V, ∀ w ∈ V, ∀ x, x ∈ D v → x ∈ D w → v = w := fun v hv w hw x hxv hxw =>
    by_contra fun hne => (hWd hv hw hne).ne_of_mem (hDW v hxv) (hDW w hxw) rfl
  let F : ℝ → S → S := fun s x =>
    if h : ∃ v ∈ V, x ∈ D v then
      (e h.choose).symm (pushAway (e h.choose h.choose) (ε h.choose) s (e h.choose x))
    else x
  have hF : ∀ v ∈ V, ∀ s x, x ∈ D v →
      F s x = (e v).symm (pushAway (e v v) (ε v) s (e v x)) := by
    intro v hv s x hx
    have h : ∃ w ∈ V, x ∈ D w := ⟨v, hv, hx⟩
    simp only [F, dif_pos h]
    rw [huniq _ h.choose_spec.1 v hv x h.choose_spec.2 hx]
  have hne : ∀ v, ∀ x ∈ (e v).source, x ≠ v → e v x ≠ e v v := fun v x hx hxv h =>
    hxv ((e v).injOn hx (mem_chart_source E v) h)
  -- the image of a point of a disc stays in the disc, away from its centre
  have hstay : ∀ v ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ D v, x ≠ v → F s x ∈ D v ∧ F s x ≠ v ∧
      ‖e v (F s x) - e v v‖ = ‖e v x - e v v‖ + s * (ε v - ‖e v x - e v v‖) := by
    intro v hv s hs x hx hxv
    have hxs := hDsrc v hx
    have hle := (hDnorm v x hxs).1 hx
    have hnorm := norm_pushAway_sub hs (hne v x hxs hxv) hle
    have hball : pushAway (e v v) (ε v) s (e v x) ∈ closedBall (e v v) (ε v) := by
      rw [mem_closedBall_iff_norm, hnorm]
      nlinarith [hs.1, hs.2]
    have heq : e v (F s x) = pushAway (e v v) (ε v) s (e v x) := by
      rw [hF v hv s x hx, (e v).right_inv (hεsub v hball).1]
    refine ⟨(hF v hv s x hx).symm ▸ ⟨_, hball, rfl⟩, fun h => ?_, by rw [heq, hnorm]⟩
    have hpos : 0 < ‖e v x - e v v‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne v x hxs hxv))
    rw [h] at heq
    rw [← heq, sub_self, norm_zero] at hnorm
    nlinarith [hs.1, mul_nonneg hs.1 (sub_nonneg.2 hle)]
  have hfix : ∀ s x, (∀ v ∈ V, x ∉ D v) → F s x = x := fun s x h =>
    dif_neg fun ⟨v, hv, hx⟩ => h v hv hx
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Vᶜ, F s x ∈ Vᶜ := by
    intro s hs x hx
    by_cases h : ∃ v ∈ V, x ∈ D v
    · obtain ⟨v, hv, hxD⟩ := h
      obtain ⟨hD, hne', -⟩ := hstay v hv s hs x hxD fun hxv => hx (hxv ▸ hv)
      exact fun hw => hne' (huniq v hv _ hw _ hD
        ⟨_, mem_closedBall_self (hε _).le, (e _).left_inv (mem_chart_source E _)⟩).symm
    · rwa [hfix s x fun v hv hxD => h ⟨v, hv, hxD⟩]
  have hcont : Continuous fun q : I × ↥Vᶜ => F q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases h : ∃ v ∈ V, (x : S) ∈ D v
    · obtain ⟨v, hv, hxD⟩ := h
      have hxs := hDsrc v hxD
      let O : Set S := (e v).source ∩ (⋃ w ∈ V \ {v}, D w)ᶜ
      have hO : IsOpen O := (e v).open_source.inter
        ((hV.subset sdiff_subset).isClosed_biUnion fun w _ => (hDc w).isClosed).isOpen_compl
      have hxO : (x : S) ∈ O := ⟨hxs, fun hmem => by
        obtain ⟨w, ⟨hw, hwv⟩, hxw⟩ := mem_iUnion₂.1 hmem
        exact hwv (huniq w hw v hv _ hxw hxD)⟩
      have hev : ∀ᶠ q : I × ↥Vᶜ in 𝓝 (s, x),
          F q.1 q.2 = (e v).symm (pushAway (e v v) (ε v) q.1 (e v q.2)) := by
        have : ∀ᶠ q : I × ↥Vᶜ in 𝓝 (s, x), (q.2 : S) ∈ O :=
          (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
            (hO.mem_nhds hxO)
        filter_upwards [this] with q hq
        by_cases hqD : (q.2 : S) ∈ D v
        · exact hF v hv _ _ hqD
        · rw [hfix _ _ fun w hw hqw => ?_, pushAway_of_le _ (hε v)
            (le_of_not_ge fun hle => hqD ((hDnorm v _ hq.1).2 hle)), (e v).left_inv hq.1]
          rcases eq_or_ne w v with rfl | hwv
          · exact hqD hqw
          · exact hq.2 (mem_iUnion₂.2 ⟨w, ⟨hw, hwv⟩, hqw⟩)
      refine ContinuousAt.congr ?_ (hev.mono fun q hq => hq.symm)
      have hxv : (x : S) ≠ v := fun hxv => x.2 (hxv ▸ hv)
      have hnorm := norm_pushAway_sub s.2 (hne v x hxs hxv) ((hDnorm v x hxs).1 hxD)
      have htgt : pushAway (e v v) (ε v) s (e v x) ∈ (e v).target := by
        refine (hεsub v ?_).1
        rw [mem_closedBall_iff_norm, hnorm]
        nlinarith [s.2.1, s.2.2, (hDnorm v x hxs).1 hxD]
      have hin : ContinuousAt (fun q : I × ↥Vᶜ => ((q.1 : ℝ), e v q.2)) (s, x) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
          (ContinuousAt.comp (f := fun q : I × ↥Vᶜ => (q.2 : S)) (x := (s, x))
            ((e v).continuousAt hxs) (continuous_subtype_val.comp continuous_snd).continuousAt)
      exact ContinuousAt.comp (f := fun q : I × ↥Vᶜ => pushAway (e v v) (ε v) q.1 (e v q.2))
        (x := (s, x)) ((e v).continuousAt_symm htgt)
        (ContinuousAt.comp (f := fun q : I × ↥Vᶜ => ((q.1 : ℝ), e v q.2)) (x := (s, x))
          (continuousAt_pushAway (hne v x hxs hxv)) hin)
    · have hO : IsOpen (⋃ w ∈ V, D w)ᶜ :=
        (hV.isClosed_biUnion fun w _ => (hDc w).isClosed).isOpen_compl
      refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (hO.mem_nhds fun hmem => h (by simpa using hmem))] with q hq
      exact (hfix _ _ fun w hw hqw => hq (mem_iUnion₂.2 ⟨w, hw, hqw⟩)).symm
  -- the core: the complement of the open balls
  let B : S → Set S := fun v => (e v).source ∩ e v ⁻¹' ball (e v v) (ε v)
  let C : Set S := (⋃ v ∈ V, B v)ᶜ
  have hC : IsCompact C :=
    (isOpen_biUnion fun v _ => (e v).isOpen_inter_preimage isOpen_ball).isClosed_compl.isCompact
  have hCV : C ⊆ range (Subtype.val : ↥Vᶜ → S) := fun x hx => ⟨⟨x, fun hxV => hx
    (mem_iUnion₂.2 ⟨x, hxV, mem_chart_source E x, mem_ball_self (hε x)⟩)⟩, rfl⟩
  have hrange : ∀ x : ↥Vᶜ, F 1 x ∈ C := by
    intro x hmem
    obtain ⟨w, hw, hws, hwb⟩ := mem_iUnion₂.1 hmem
    have hwD : F 1 x ∈ D w := (hDnorm w _ hws).2 (mem_ball_iff_norm.1 hwb).le
    by_cases h : ∃ v ∈ V, (x : S) ∈ D v
    · obtain ⟨v, hv, hxD⟩ := h
      obtain ⟨hD, -, hn⟩ := hstay v hv 1 (by simp) x hxD fun hxv => x.2 (hxv ▸ hv)
      obtain rfl := huniq w hw v hv _ hwD hD
      have := mem_ball_iff_norm.1 hwb
      linarith
    · rw [hfix 1 x fun v hv hxD => h ⟨v, hv, hxD⟩] at hwD
      exact h ⟨w, hw, hwD⟩
  let r : C(↥Vᶜ, ↥Vᶜ) := ⟨fun x => ⟨F 1 x, hmaps 1 (by simp) x x.2⟩,
    (hcont.comp (by fun_prop : Continuous fun x : ↥Vᶜ => ((1 : I), x))).subtype_mk _⟩
  refine ⟨r, Subtype.val ⁻¹' C, Topology.IsEmbedding.subtypeVal.isCompact_preimage' hC hCV,
    range_subset_iff.2 hrange, ⟨{
      toFun := fun q => ⟨F q.1 q.2, hmaps _ q.1.2 _ q.2.2⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun x => Subtype.ext ?_
      map_one_left := fun x => rfl }⟩⟩
  show F 0 x = (x : S)
  by_cases h : ∃ v ∈ V, (x : S) ∈ D v
  · obtain ⟨v, hv, hxD⟩ := h
    rw [hF v hv 0 _ hxD, pushAway_zero, (e v).left_inv (hDsrc v hxD)]
  · exact hfix _ _ fun v hv hxD => h ⟨v, hv, hxD⟩

/-- The fundamental group of a space that is homeomorphic to a compact manifold without finitely
many points is finitely generated. -/
theorem fundamentalGroup_fg_of_homeomorph_compl_finite (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S] [T2Space S] [CompactSpace S]
    {V : Set S}
    (hV : V.Finite) {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] (φ : M ≃ₜ ↥Vᶜ)
    (x₀ : M) : Group.FG (FundamentalGroup M x₀) := by
  have hopen : IsOpen Vᶜ := hV.isClosed.isOpen_compl
  let U : TopologicalSpace.Opens S := ⟨Vᶜ, hopen⟩
  have : LocallyCompactSpace U := hopen.locallyCompactSpace
  have : T2Space M := φ.symm.t2Space
  have : LocallyCompactSpace M := φ.isClosedEmbedding.locallyCompactSpace
  obtain ⟨r, C, hC, hrC, hr⟩ := exists_homotopic_isCompact_of_finite E hV
  refine fundamentalGroup_fg_of_homotopic (fun x O hO => ?_) (φ.isCompact_preimage.2 hC)
    ⟨fun x => φ.symm (r (φ x)), by fun_prop⟩
    (range_subset_iff.2 fun x => by simpa using hrC (mem_range_self (φ x))) ?_
  · obtain ⟨W, hWO, hW, hxW, hWsc⟩ := exists_isOpen_isSimplyConnected_subset 𝓘(ℝ, E)
      (N := U) (φ x) (φ '' O) (φ.isOpenMap.image_mem_nhds hO)
    refine ⟨φ ⁻¹' W, fun y hy => ?_, hW.preimage φ.continuous, hxW, ?_⟩
    · obtain ⟨z, hz, hzy⟩ := hWO hy
      rwa [φ.injective hzy] at hz
    · have := hWsc.simplyConnectedSpace
      exact (φ.sets (rfl : φ ⁻¹' W = φ ⁻¹' W)).toHomotopyEquiv.simplyConnectedSpace
  · have h : (ContinuousMap.id M).Homotopic ((φ.symm : C(↥Vᶜ, M)).comp (r.comp (φ : C(M, ↥Vᶜ)))) := by
      have := ((ContinuousMap.Homotopic.refl (φ.symm : C(↥Vᶜ, M))).comp
        (hr.comp (ContinuousMap.Homotopic.refl (φ : C(M, ↥Vᶜ)))))
      convert this using 1
      ext x; simp
    exact h

section Corners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]

/-- The fundamental group of a surface of finite type is finitely generated. -/
theorem IsFiniteTypeSurface.fundamentalGroup_fg [ChartedSpace H F] [PathConnectedSpace F]
    (hF : IsFiniteTypeSurface J F) (x : F) : Group.FG (FundamentalGroup F x) := by
  obtain ⟨-, S, _, _, _, _, -, -, V, ⟨φ⟩⟩ := hF
  exact fundamentalGroup_fg_of_homeomorph_compl_finite (EuclideanSpace ℝ (Fin 2))
    V.finite_toSet φ x

/-- A surface of finite type is a Hausdorff space. -/
theorem IsFiniteTypeSurface.t2Space [ChartedSpace H F] (hF : IsFiniteTypeSurface J F) :
    T2Space F := by
  obtain ⟨-, S, _, _, _, _, -, -, V, ⟨φ⟩⟩ := hF
  exact φ.symm.t2Space

/-- A manifold all of whose points are interior has an atlas of charts with values in open
subsets of the model space. -/
theorem nonempty_chartedSpace_of_interior_eq_univ [ChartedSpace H F]
    (h : J.interior F = Set.univ) : Nonempty (ChartedSpace E F) := by
  let K : OpenPartialHomeomorph H E :=
    { toFun := J, invFun := J.symm, source := J ⁻¹' interior (Set.range J)
      target := interior (Set.range J)
      map_source' := fun y hy => hy
      map_target' := fun y hy => by
        show J (J.symm y) ∈ interior (Set.range J)
        rwa [J.right_inv (interior_subset hy)]
      left_inv' := fun y _ => J.left_inv y
      right_inv' := fun y hy => J.right_inv (interior_subset hy)
      open_source := isOpen_interior.preimage J.continuous
      open_target := isOpen_interior
      continuousOn_toFun := J.continuous.continuousOn
      continuousOn_invFun := J.continuous_symm.continuousOn }
  refine ⟨{ atlas := Set.range fun x => (chartAt H x).trans K
            chartAt := fun x => (chartAt H x).trans K
            mem_chart_source := fun x => ⟨mem_chart_source H x, ?_⟩
            chart_mem_atlas := fun x => Set.mem_range_self x }⟩
  have hx : x ∈ J.interior F := h.symm ▸ Set.mem_univ x
  exact interior_mono (extChartAt_target_subset_range x) (J.isInteriorPoint_iff.1 hx)

/-- The fundamental group of a compact manifold without boundary, less finitely many points, is
finitely generated. -/
theorem fundamentalGroup_fg_of_compl_finite [FiniteDimensional ℝ E] {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [T2Space S] [CompactSpace S]
    (hS : J.interior S = Set.univ) {U : TopologicalSpace.Opens S}
    (hU : (U : Set S)ᶜ.Finite) [PathConnectedSpace U] (x : U) :
    Group.FG (FundamentalGroup U x) := by
  obtain ⟨_⟩ := nonempty_chartedSpace_of_interior_eq_univ hS
  exact fundamentalGroup_fg_of_homeomorph_compl_finite E hU
    (Homeomorph.setCongr (compl_compl _).symm) x

end Corners

end Canon
