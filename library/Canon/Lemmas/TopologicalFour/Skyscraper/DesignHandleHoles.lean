/-
The closed gaps of the design in a handle, thickened by discs.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignHandle
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignHoles

/-!
# Thickened gaps in a handle

In a handle with placed tori and staggered gaps, add to the closed gap of each torus a closed set
of the torus of its node in the slice at the upper end of the gap, its disc; the central closed
gap is the core.  These sets form a null family of pairwise disjoint closed sets, and the closed
set formed by them and their limit points has no interior in the closed set of the design.

* `TopologicalFour.Skyscraper.DesignTree.HandleModel.thickGap`: the sets.
* `TopologicalFour.Skyscraper.DesignTree.HandleModel.pairwise_disjoint_thickGap`,
  `finite_setOf_lt_diam_thickGap`, `isClosed_thickSet`: disjoint, null, with closed union.
* `TopologicalFour.Skyscraper.DesignTree.HandleModel.designSet_subset_closure_compl_thickSet`:
  no interior in the closed set of the design.
-/

open Set Function Metric Filter Topology

namespace TopologicalFour.Skyscraper.DesignTree.HandleModel

universe u v w

variable {V : Type v} [MetricSpace V] [CompactSpace V] {T : DesignTree.{u} V} {H : Type w}
  [MetricSpace H] (M : T.HandleModel H) (A : ∀ n, T.S n → Set V)

/-- The placed torus of `k` in the model. -/
def placedRange (n : ℕ) (k : T.S n) : Set V :=
  M.place n (T.par n k) '' range (T.pat n k)

/-- The closed gaps thickened by their discs: the core for the centre. -/
def thickGap : Option (Σ n, T.S n) → Set H
  | none => M.center
  | some p => M.chart '' holeDisc T.l T.r M.placedRange A p

/-- The thickened gaps with their limit points. -/
def thickSet : Set H :=
  M.center ∪ M.chart '' designBad T.par T.a T.b T.l T.r M.placedRange A

omit [CompactSpace V] in
theorem nodeTorus_placedRange : ∀ n v, nodeTorus M.placedRange n v = range (M.place n v)
  | 0, v => (eq_univ_of_forall (s := range (M.place 0 v)) fun q => ⟨q, M.place_zero v q⟩).symm
  | n + 1, (k, s) => (M.range_place_child n k s).symm

omit [CompactSpace V] in
/-- The placed tori form a tree of tori. -/
theorem isTorusTree (hA : ∀ n k, A n k ⊆ range (M.place n (T.par n k))) :
    IsTorusTree T.par M.placedRange A where
  subset n k := by rw [M.nodeTorus_placedRange]; exact image_subset_range _ _
  disc_subset n k := by rw [M.nodeTorus_placedRange]; exact hA n k
  disjoint n k k' hne hp := by
    simp only [placedRange, ← hp]
    exact disjoint_image_of_injective (M.injective_place n _) (T.disjoint_pat n k k' hne hp)

theorem isClosed_placedRange (n : ℕ) (k : T.S n) : IsClosed (M.placedRange n k) :=
  ((isCompact_range (T.continuous_pat n k)).image (M.continuous_place n _)).isClosed

omit [CompactSpace V] in
/-- A point of the collar in the core is at the lower end. -/
theorem eq_of_chart_mem_center {p : V × ℝ} (hp : p.2 ∈ Icc T.a T.b) (hc : M.chart p ∈ M.center) :
    p.2 = T.a := by
  obtain ⟨q, hq, he⟩ := M.center_inter ⟨hc, mem_image_of_mem _ ⟨mem_univ _, hp⟩⟩
  rw [M.injOn_chart ⟨mem_univ _, hp⟩
    ⟨mem_univ _, by rw [(hq.2 : q.2 = _)]; exact left_mem_Icc.2 T.lt.le⟩ he.symm]
  exact hq.2

/-- The closed gap of a torus with its disc. -/
theorem thickGap_some (n : ℕ) (k : T.S n) : M.thickGap A (some ⟨n, k⟩) =
    M.design.gap (some ⟨n, k⟩) ∪ M.design.frontierSet (some ⟨n, k⟩) ∪
      M.chart '' (A n k ×ˢ {T.r n k}) := by
  rw [M.gap_union_frontierSet, M.image_nodeCollar, ← image_union]
  rfl

variable {ε : ℕ → ℝ}
  (hg : IsGapChoice T.par T.a T.b T.l T.r ε) (hA : ∀ n k, A n k ⊆ range (M.place n (T.par n k)))

omit [CompactSpace V] in
theorem holeDisc_subset_box (p : Σ n, T.S n) :
    holeDisc T.l T.r M.placedRange A p ⊆ univ ×ˢ Ioc T.a T.b := fun z hz => by
  have h := snd_mem_of_mem_holeDisc (T.l_lt_r p.1 p.2).le hz
  refine ⟨mem_univ _, lt_of_lt_of_le ?_ h.1, h.2.trans ?_⟩
  · exact (T.Icc_iv_subset p.1 _ (left_mem_Icc.2 (T.fst_lt_snd _ _).le)).1.trans_lt
      (T.fst_lt_l p.1 p.2)
  · exact (T.r_lt_snd p.1 p.2).le.trans
      (T.Icc_iv_subset p.1 _ (right_mem_Icc.2 (T.fst_lt_snd _ _).le)).2

include hg hA in
omit [CompactSpace V] in
/-- The thickened gaps are pairwise disjoint. -/
theorem pairwise_disjoint_thickGap : Pairwise (Disjoint on M.thickGap A) := by
  have hsub : ∀ p, holeDisc T.l T.r M.placedRange A p ⊆ univ ×ˢ Icc T.a T.b := fun p =>
    (M.holeDisc_subset_box A p).trans (prod_mono subset_rfl Ioc_subset_Icc_self)
  have hc : ∀ p, Disjoint M.center (M.chart '' holeDisc T.l T.r M.placedRange A p) := fun p =>
    disjoint_left.2 fun x hx ⟨z, hz, hzx⟩ => by
      have := M.eq_of_chart_mem_center (hsub p hz).2 (hzx.symm ▸ hx)
      exact ((M.holeDisc_subset_box A p hz).2.1).ne' this
  rintro (_ | p) (_ | q) hne
  · exact absurd rfl hne
  · exact hc q
  · exact (hc p).symm
  · refine disjoint_left.2 fun x ⟨z, hz, hzx⟩ ⟨z', hz', hzx'⟩ => ?_
    obtain rfl := M.injOn_chart (hsub p hz) (hsub q hz') (hzx.trans hzx'.symm)
    exact ((M.isTorusTree A hA).pairwise_disjoint_holeDisc hg T.lt
      fun h => hne (congrArg some h)).notMem_of_mem_left hz hz'

omit [CompactSpace V] in
theorem designBad_subset_box (hg : IsGapChoice T.par T.a T.b T.l T.r ε) :
    designBad T.par T.a T.b T.l T.r M.placedRange A ⊆ univ ×ˢ Icc T.a T.b := by
  rintro z (hz | hz)
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hz
    exact prod_mono subset_rfl Ioc_subset_Icc_self (M.holeDisc_subset_box A p hp)
  · obtain ⟨w, hw⟩ := mem_iUnion.1 (mem_iInter.1 hz 0)
    obtain ⟨h₁, -, h₃⟩ := hg.nodeInterval_mem T.lt 0 w
    exact ⟨mem_univ _, h₁.trans hw.2.1, hw.2.2.trans h₃⟩

omit [CompactSpace V] in
theorem small_nodeTorus (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ v, diam (nodeTorus M.placedRange n v) < δ :=
  (M.small_place δ hδ).mono fun n hn v => by rw [M.nodeTorus_placedRange]; exact hn v

include hg hA in
/-- The thickened gaps form a null family. -/
theorem finite_setOf_lt_diam_thickGap {δ : ℝ} (hδ : 0 < δ) :
    {i | δ < diam (M.thickGap A i)}.Finite := by
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous M.continuousOn_chart)
    δ hδ
  refine ((((M.isTorusTree A hA).finite_setOf_le_diam_holeDisc hg T.lt
    (fun η h => M.small_nodeTorus η h) hη).image some).insert none).subset ?_
  rintro (_ | p) hp
  · exact mem_insert none _
  refine mem_insert_of_mem _ ⟨p, ?_, rfl⟩
  simp only [mem_ofPred_eq] at hp ⊢
  by_contra hlt
  refine hp.not_ge (diam_le_of_forall_dist_le hδ.le ?_)
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  have hsub := (M.holeDisc_subset_box A p).trans (prod_mono subset_rfl Ioc_subset_Icc_self)
  refine (hmod _ (hsub hy) _ (hsub hz) ?_).le
  exact (dist_le_diam_of_mem ((isCompact_univ.prod isCompact_Icc).isBounded.subset hsub)
    hy hz).trans_lt (not_le.1 hlt)

include hg hA in
/-- The thickened gaps and their limit points form a closed set. -/
theorem isClosed_thickSet (hAc : ∀ n k, IsClosed (A n k)) : IsClosed (M.thickSet A) :=
  M.isCompact_center.isClosed.union (((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
    ((M.isTorusTree A hA).isClosed_designBad hg T.lt M.isClosed_placedRange hAc)
    (M.designBad_subset_box A hg)).image_of_continuousOn
      (M.continuousOn_chart.mono (M.designBad_subset_box A hg))).isClosed

omit [CompactSpace V] in
theorem thickGap_subset_thickSet : ∀ i, M.thickGap A i ⊆ M.thickSet A
  | none => subset_union_left
  | some p => (image_mono ((subset_iUnion (holeDisc T.l T.r M.placedRange A) p).trans
      subset_union_left)).trans subset_union_right

/-- Off the thickened gaps a point lies in the closed set of the design. -/
theorem mem_designSet_of_notMem {x : H} (hx : x ∉ M.thickSet A) : x ∈ M.design.designSet := by
  refine (M.design.mem_designSet_or_gap x).resolve_right fun ⟨i, hi⟩ => ?_
  rcases i with _ | ⟨n, k⟩
  · refine hx (M.thickGap_subset_thickSet A none ?_)
    show x ∈ M.center
    rw [← M.central_union_frontierSet]
    exact Or.inl hi
  · exact hx (M.thickGap_subset_thickSet A (some ⟨n, k⟩)
      (by rw [M.thickGap_some]; exact Or.inl (Or.inl hi)))

include hg hA in
/-- **No interior.**  Every point of the closed set of the design is a limit of its points off the
thickened gaps and their limit points. -/
theorem designSet_subset_closure_compl_thickSet (hB : T.boundary.Nonempty)
    (hfront : ∀ n k, ∀ q ∈ T.boundary, T.pat n k q ∈ closure (range (T.pat n k))ᶜ) :
    M.design.designSet ⊆ closure (M.thickSet A)ᶜ := by
  have ht := M.isTorusTree A hA
  intro x hx
  by_cases hxT : x ∈ M.thickSet A
  swap
  · exact subset_closure hxT
  -- the point lies in the collar
  obtain ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩ : x ∈ M.chart '' (univ ×ˢ Icc T.a T.b) := by
    by_contra hband
    refine M.design.notMem_gap_of_mem_designSet hx none ?_
    rw [M.gap_none]
    exact ⟨(M.cover.symm ▸ mem_univ x : x ∈ M.center ∪ _).resolve_right hband, hband⟩
  -- free points of a box
  have hend : ∀ n, (insert T.a {t : ℝ | ∃ m ≤ n, ∃ j, t = T.l m j ∨ t = T.r m j}).Finite :=
    fun n => Set.Finite.insert _ <| ((finite_Iic n).biUnion fun m _ =>
      (finite_range (T.l m)).union (finite_range (T.r m))).subset
      fun t ⟨m, hm, j, hj⟩ => mem_biUnion (show m ∈ Iic n from hm)
        (hj.imp (fun h => ⟨j, h.symm⟩) fun h => ⟨j, h.symm⟩)
  have free : ∀ n v, ∀ y' ∈ range (M.place n v),
      (∀ k, T.par n k = v → y' ∉ M.placedRange n k) → ∀ t ∈ Icc (T.iv n v).1 (T.iv n v).2,
      t ∉ insert T.a {t : ℝ | ∃ m ≤ n, ∃ j, t = T.l m j ∨ t = T.r m j} →
      M.chart (y', t) ∈ (M.thickSet A)ᶜ := by
    intro n v y' hy' hout t ht' hte hmem
    have htI := T.Icc_iv_subset n v ht'
    rcases hmem with hc | ⟨z, hz, hze⟩
    · exact hte (Or.inl (M.eq_of_chart_mem_center (p := (y', t)) htI hc))
    · rw [M.injOn_chart (M.designBad_subset_box A hg hz) ⟨mem_univ _, htI⟩ hze] at hz
      exact ht.notMem_designBad hg T.lt (by rw [M.nodeTorus_placedRange]; exact hy') hout ht'
        (fun m hm j => ⟨fun h => hte (Or.inr ⟨m, hm, j, Or.inl h⟩),
          fun h => hte (Or.inr ⟨m, hm, j, Or.inr h⟩)⟩) hz
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous M.continuousOn_chart)
    δ hδ
  -- a point near the given one in the node, off the tori, gives a free point near the given one
  have finish : ∀ n v, ∀ y' ∈ range (M.place n v),
      (∀ k, T.par n k = v → y' ∉ M.placedRange n k) → dist y y' < η →
      s ∈ Icc (T.iv n v).1 (T.iv n v).2 → ∃ z ∈ (M.thickSet A)ᶜ, dist (M.chart (y, s)) z < δ := by
    intro n v y' hy' hout hd hsv
    have hlt : max (T.iv n v).1 (s - η) < min (T.iv n v).2 (s + η) :=
      max_lt (lt_min (T.fst_lt_snd n v) (by linarith [hsv.1]))
        (lt_min (by linarith [hsv.2]) (by linarith))
    obtain ⟨t, ht', hte⟩ := ((Ioo_infinite hlt).sdiff (hend n)).nonempty
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 ht'.1
    obtain ⟨h₃, h₄⟩ := lt_min_iff.1 ht'.2
    refine ⟨_, free n v y' hy' hout t ⟨h₁.le, h₃.le⟩ hte, ?_⟩
    refine hmod _ ⟨mem_univ _, hs⟩ _ ⟨mem_univ _, T.Icc_iv_subset n v ⟨h₁.le, h₃.le⟩⟩ ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨hd, by linarith, by linarith⟩
  obtain ⟨q₀, hq₀⟩ := hB
  have hout₀ : ∀ n v k, T.par n k = v → M.place n v q₀ ∉ M.placedRange n k := by
    rintro n v k rfl ⟨_, ⟨q, rfl⟩, he⟩
    exact T.pat_notMem n k q (M.injective_place n _ he ▸ hq₀)
  by_cases hL : ∀ n, ∃ v, y ∈ range (M.place n v) ∧ s ∈ Icc (T.iv n v).1 (T.iv n v).2
  · -- a limit point
    obtain ⟨n, hn⟩ := (M.small_place η hη).exists
    obtain ⟨v, hy, hsv⟩ := hL n
    exact finish n v _ (mem_range_self q₀) (hout₀ n v)
      ((dist_le_diam_of_mem (Bornology.IsBounded.all _) hy (mem_range_self q₀)).trans_lt (hn v))
      hsv
  -- the last box which contains the point
  push Not at hL
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hL = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have h0 := Nat.find_spec hL
    rw [h] at h0
    exact h0 PUnit.unit ⟨y, M.place_zero _ y⟩ hs
  obtain ⟨v, hy, hsv⟩ : ∃ v, y ∈ range (M.place n v) ∧ s ∈ Icc (T.iv n v).1 (T.iv n v).2 := by
    simpa using Nat.find_min hL (show n < Nat.find hL by omega)
  have hno : ∀ w, y ∈ range (M.place (n + 1) w) →
      s ∉ Icc (T.iv (n + 1) w).1 (T.iv (n + 1) w).2 := hn ▸ Nat.find_spec hL
  by_cases hk : ∀ k, T.par n k = v → y ∉ M.placedRange n k
  · exact finish n v y hy hk (by rw [dist_self]; exact hη) hsv
  push Not at hk
  obtain ⟨k, rfl, hyk⟩ := hk
  obtain ⟨hl, hr⟩ : T.l n k < s ∧ s < T.r n k := by
    constructor <;> by_contra! hle
    · exact hno (T.child k false) (by rw [M.range_place_child]; exact hyk) ⟨hsv.1, hle⟩
    · exact hno (T.child k true) (by rw [M.range_place_child]; exact hyk) ⟨hle, hsv.2⟩
  obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hyk
  have hq : q ∈ T.boundary := by
    by_contra hq
    refine M.design.notMem_gap_of_mem_designSet hx (some ⟨n, k⟩) ?_
    rw [M.gap_some]
    exact ⟨(T.pat n k q, s), ⟨mem_image_of_mem _ hq, hl, hr⟩, rfl⟩
  -- near the boundary of the torus there are points of the node outside its tori
  have hU : IsOpen (M.place n (T.par n k) '' T.boundaryᶜ \
      ⋃ j ∈ {j | T.par n j = T.par n k ∧ j ≠ k}, M.placedRange n j) :=
    (M.isOpen_place_image n _ _ T.isClosed_boundary.isOpen_compl subset_rfl).sdiff
      ((toFinite _).isClosed_biUnion fun j _ => M.isClosed_placedRange n j)
  have hmemU : M.place n (T.par n k) (T.pat n k q) ∈ M.place n (T.par n k) '' T.boundaryᶜ \
      ⋃ j ∈ {j | T.par n j = T.par n k ∧ j ≠ k}, M.placedRange n j := by
    refine ⟨mem_image_of_mem _ (T.pat_notMem n k q), fun hj => ?_⟩
    obtain ⟨j, ⟨hjp, hjk⟩, hj⟩ := mem_iUnion₂.1 hj
    exact ((M.isTorusTree A hA).disjoint n j k hjk hjp).notMem_of_mem_left hj
      (mem_image_of_mem _ (mem_range_self q))
  have hcl : M.place n (T.par n k) (T.pat n k q) ∈ closure (M.placedRange n k)ᶜ :=
    map_mem_closure (M.continuous_place n _) (hfront n k q hq) fun z hz ⟨z', hz', he⟩ =>
      hz (M.injective_place n _ he ▸ hz')
  obtain ⟨y', ⟨hyU, hyb⟩, hyk'⟩ := _root_.mem_closure_iff.1 hcl _
    (hU.inter (isOpen_ball (x := M.place n (T.par n k) (T.pat n k q)) (ε := η)))
    ⟨hmemU, mem_ball_self hη⟩
  refine finish n (T.par n k) y' (image_subset_range _ _ hyU.1) (fun j hj hyj => ?_)
    (by rw [dist_comm]; exact hyb) hsv
  by_cases hjk : j = k
  · exact hyk' (hjk ▸ hyj)
  · exact hyU.2 (mem_iUnion₂.2 ⟨j, ⟨hj, hjk⟩, hyj⟩)

end TopologicalFour.Skyscraper.DesignTree.HandleModel
