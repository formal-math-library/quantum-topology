import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.DoubleSaddle
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.Runs
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The fibres near a fibre through two saddles

Near the fibre through two saddles a fibre lies in thin neighbourhoods of the arcs of the cut
fibre and in the halves of the boxes into which each resolution splits them. Over values that keep
a resolution the unions of these open sets along a run are relatively closed. So a component of a
nearby fibre from an end either runs through both saddles to the end of the run, or stays out of
one of the boxes, also over a set of values that crosses the fold of that saddle.

## Main results

* `Canon.GordonLuecke.DoubleSaddle.exists_nhds_component`
-/

noncomputable section

open Set Metric Filter Topology Function

namespace Canon.GordonLuecke.DoubleSaddle

variable {X : Type*} [MetricSpace X] (J : DoubleSaddle X)

/-- A value near the double one is on the side of a fold on which its saddle has the resolution
`b`. -/
def IsResolved (q : ℝ × ℝ) (c b : Bool) : Prop :=
  0 < (bif b then -1 else 1) * saddleSign c * (q.2 - J.value.2 - J.fold c (q.1 - J.value.1))

/-- The form whose sign separates the two branches in a resolution of a saddle. -/
def branchForm (b : Bool) (t : ℝ × ℝ × ℝ) : ℝ := t.2.1 + (bif b then -1 else 1) * t.2.2

theorem continuous_branchForm (b : Bool) : Continuous (branchForm b) := by
  unfold branchForm; fun_prop

/-- The closed half of a box on the side of the branch through the exit at a half edge. -/
def half (b : Bool) (h : HalfEdge) : Set X :=
  (J.chart h.1).symm '' (closedBall 0 J.radius ∩
    {t | 0 ≤ branchForm b t * branchForm b (J.exitCoord h)})

/-- The open half of a box on the side of the branch through the exit at a half edge. -/
def openHalf (b : Bool) (h : HalfEdge) : Set X :=
  J.openBox h.1 ∩ (J.chart h.1) ⁻¹' {t | 0 < branchForm b t * branchForm b (J.exitCoord h)}

theorem branchForm_exitCoord_ne (b : Bool) (h : HalfEdge) :
    branchForm b (J.exitCoord h) ≠ 0 := by
  obtain ⟨c, i⟩ := h
  have hr := J.radius_pos.ne'
  cases b <;> fin_cases i <;> simp [branchForm, exitCoord, hr]

theorem isClosed_half (b : Bool) (h : HalfEdge) : IsClosed (J.half b h) :=
  (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
    ((continuous_branchForm b).mul continuous_const))).image_of_continuousOn
      ((J.chart h.1).continuousOn_symm.mono
        (inter_subset_left.trans (J.cube_subset h.1)))).isClosed

theorem half_subset_box (b : Bool) (h : HalfEdge) : J.half b h ⊆ J.box h.1 :=
  image_mono inter_subset_left

theorem isOpen_openHalf (b : Bool) (h : HalfEdge) : IsOpen (J.openHalf b h) := by
  have hsub : J.openBox h.1 ⊆ (J.chart h.1).source := fun x hx => (J.mem_openBox_iff.1 hx).1
  exact ((J.chart h.1).continuousOn.mono hsub).isOpen_inter_preimage (J.isOpen_openBox _)
    (isOpen_lt continuous_const ((continuous_branchForm b).mul continuous_const))

theorem openHalf_subset_half (b : Bool) (h : HalfEdge) : J.openHalf b h ⊆ J.half b h := by
  rintro x ⟨hx, hp⟩
  obtain ⟨hs, hn⟩ := J.mem_openBox_iff.1 hx
  rw [mem_preimage, mem_ofPred_eq] at hp
  exact ⟨J.chart h.1 x, ⟨mem_closedBall_zero_iff.2 hn.le, hp.le⟩,
    (J.chart h.1).left_inv hs⟩

/-- An exit in a closed half is one of the two joined there. -/
theorem eq_or_eq_of_exit_mem_half {res : Bool → Bool} {h k : HalfEdge}
    (hk : J.exit k ∈ J.half (res h.1) h) : k = h ∨ k = resolve res h := by
  have hc : k.1 = h.1 := by
    by_contra hne
    exact disjoint_left.1 (J.disjoint_boxes hne) (J.exit_mem_box k) (J.half_subset_box _ _ hk)
  obtain ⟨t, ⟨htb, ht⟩, hte⟩ := hk
  have : t = J.exitCoord k := by
    rw [← J.chart_exit k, hc, ← hte, (J.chart h.1).right_inv (J.cube_subset _ htb)]
  subst this
  obtain ⟨c, i⟩ := h
  obtain ⟨c', j⟩ := k
  obtain rfl : c' = c := hc
  have hr := mul_pos J.radius_pos J.radius_pos
  cases hb : res c' <;> fin_cases i <;> fin_cases j <;>
    simp [branchForm, exitCoord, resolve, hb] at ht ⊢ <;> linarith

/-- A point of a box is in one of its closed halves. -/
theorem exists_mem_half {c : Bool} {x : X} (b : Bool) (hx : x ∈ J.box c) :
    ∃ i, x ∈ J.half b (c, i) := by
  obtain ⟨t, ht, rfl⟩ := hx
  rcases le_total 0 (branchForm b t) with h | h
  · refine ⟨0, t, ⟨ht, ?_⟩, rfl⟩
    exact mul_nonneg h (by cases b <;> simp [branchForm, exitCoord, J.radius_pos.le])
  · refine ⟨2, t, ⟨ht, ?_⟩, rfl⟩
    exact mul_nonneg_of_nonpos_of_nonpos h
      (by cases b <;> simp [branchForm, exitCoord, J.radius_pos.le])

/-- Over a resolved value the open box splits into the open halves. -/
theorem mem_openHalf_of_isResolved {b : Bool} {h : HalfEdge} {x : X}
    (hx : x ∈ J.openBox h.1) (hh : x ∈ J.half b h) (hq : J.IsResolved (J.map x) h.1 b) :
    x ∈ J.openHalf b h := by
  obtain ⟨hs, -⟩ := J.mem_openBox_iff.1 hx
  refine ⟨hx, ?_⟩
  obtain ⟨t, ⟨htb, ht⟩, rfl⟩ := hh
  have hT := J.cube_subset h.1 htb
  rw [mem_preimage, mem_ofPred_eq, (J.chart h.1).right_inv hT]
  rw [mem_ofPred_eq] at ht
  refine ht.lt_of_ne' (mul_ne_zero (fun h0 => ?_) (J.branchForm_exitCoord_ne b h))
  rw [IsResolved, J.map_chart _ _ hT] at hq
  simp only [add_sub_cancel_left] at hq
  rw [show J.value.2 + J.fold h.1 t.1 + saddleSign h.1 * (t.2.1 * t.2.2) - J.value.2 -
    J.fold h.1 t.1 = saddleSign h.1 * (t.2.1 * t.2.2) by ring] at hq
  have hσ : saddleSign h.1 * saddleSign h.1 = 1 := by cases h.1 <;> simp [saddleSign]
  have hv : t.2.1 = -((bif b then -1 else 1) * t.2.2) := eq_neg_of_add_eq_zero_left h0
  rw [hv] at hq
  generalize saddleSign h.1 = σ at hq hσ
  have hw := mul_self_nonneg t.2.2
  cases b <;> simp only [cond_true, cond_false] at hq
  all_goals
    ring_nf at hq
    rw [show σ ^ 2 = 1 by rw [sq]; exact hσ] at hq
    nlinarith [hq, hw]

/-- The arc of the cut fibre through a point. -/
def arc (a : J.cut) : Set X := Subtype.val '' connectedComponent a

theorem isCompact_arc (a : J.cut) : IsCompact (J.arc a) :=
  isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem mem_arc_self (a : J.cut) : (a : X) ∈ J.arc a := mem_image_of_mem _ mem_connectedComponent

/-- A thickness at which distinct arcs of the cut fibre have disjoint neighbourhoods. -/
theorem exists_thickness : ∃ δ > 0, ∀ a b : J.cut, J.arc a ≠ J.arc b →
    Disjoint (thickening δ (J.arc a)) (thickening δ (J.arc b)) := by
  have hfin : (range J.arc).Finite := by
    rw [show range J.arc = (fun s => Subtype.val '' s) '' range connectedComponent from
      range_comp (fun s : Set J.cut => Subtype.val '' s) connectedComponent]
    exact J.oneManifoldBoundary_cut.finite_components.image _
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A ∈ range J.arc, ∀ B ∈ range J.arc, A ≠ B →
      Disjoint (thickening δ A) (thickening δ B) := by
    refine (eventually_all_finite hfin).2 fun A hA => (eventually_all_finite hfin).2 fun B hB => ?_
    by_cases hAB : A = B
    · exact Eventually.of_forall fun _ h => absurd hAB h
    obtain ⟨a, rfl⟩ := hA
    obtain ⟨b, rfl⟩ := hB
    have hdisj : Disjoint (J.arc a) (J.arc b) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      obtain rfl := Subtype.ext e
      exact hAB (congrArg (fun s => Subtype.val '' s)
        ((connectedComponent_eq hu).trans (connectedComponent_eq hv).symm))
    obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings (J.isCompact_arc a) (J.isCompact_arc b).isClosed
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη using fun _ =>
      hd.mono (thickening_mono hη.2.le _) (thickening_mono hη.2.le _)
  obtain ⟨δ, hδ, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, hpos, fun a b h => hδ _ (mem_range_self a) _ (mem_range_self b) h⟩

/-- The thin neighbourhood of an arc of the cut fibre, off the halves of boxes that it misses. -/
def arcNhd (a : J.cut) : Set X :=
  thickening J.exists_thickness.choose (J.arc a) ∩
    ⋂ p : {p : Bool × HalfEdge // Disjoint (J.arc a) (J.half p.1 p.2)}, (J.half p.1.1 p.1.2)ᶜ

theorem isOpen_arcNhd (a : J.cut) : IsOpen (J.arcNhd a) :=
  isOpen_thickening.inter (isOpen_iInter_of_finite fun _ => (J.isClosed_half _ _).isOpen_compl)

theorem arc_subset_arcNhd (a : J.cut) : J.arc a ⊆ J.arcNhd a := fun x hx =>
  ⟨self_subset_thickening J.exists_thickness.choose_spec.1 _ hx,
    mem_iInter.2 fun p => disjoint_left.1 p.2 hx⟩

theorem disjoint_arcNhd {a b : J.cut} (h : b ∉ connectedComponent a) :
    Disjoint (J.arcNhd a) (J.arcNhd b) := by
  refine (J.exists_thickness.choose_spec.2 a b fun e => h ?_).mono inter_subset_left
    inter_subset_left
  obtain ⟨u, hu, hub⟩ : (b : X) ∈ J.arc a := e ▸ J.mem_arc_self b
  exact Subtype.ext hub ▸ hu

/-- Where a neighbourhood of an arc meets a half of a box, the arc has an exit there. -/
theorem exists_exit_of_mem_arcNhd {a : J.cut} {x : X} {b : Bool} {h : HalfEdge}
    (hx : x ∈ J.arcNhd a) (hh : x ∈ J.half b h) :
    ∃ k, J.cutExit k ∈ connectedComponent a ∧ J.exit k ∈ J.half b h := by
  have hnd : ¬ Disjoint (J.arc a) (J.half b h) := fun hd =>
    mem_iInter.1 hx.2 ⟨(b, h), hd⟩ hh
  obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := not_disjoint_iff.1 hnd
  obtain ⟨i, hi⟩ := J.eq_exit_of_mem_cut_box u.2 (J.half_subset_box b h hy)
  exact ⟨(h.1, i), (Subtype.ext hi : u = J.cutExit (h.1, i)) ▸ hu, hi ▸ hy⟩

/-- The points off an open set that contains the double fibre are off the nearby fibres. -/
theorem eventually_subset {K U : Set X} (hK : IsCompact K) (hKd : K ⊆ J.domain) (hU : IsOpen U)
    (h : K ∩ J.map ⁻¹' {J.value} ⊆ U) : ∀ᶠ q in 𝓝 J.value, K ∩ J.map ⁻¹' {q} ⊆ U := by
  have hc : IsClosed (J.map '' (K \ U)) :=
    ((hK.diff hU).image_of_continuousOn
      (J.continuousOn_map.mono (sdiff_subset.trans hKd))).isClosed
  have hne : J.value ∉ J.map '' (K \ U) := fun ⟨x, hx, e⟩ => hx.2 (h ⟨hx.1, e⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hne] with q hq x hx
  by_contra hxU
  exact hq ⟨x, ⟨hx.1, hxU⟩, hx.2⟩

/-- Along a union of arcs and halves closed under the resolution a component over resolved values
stays in the union, and out of the box of a saddle none of whose halves is among them. -/
theorem component_subset {res : Bool → Bool} {M : Set HalfEdge} {A : Set J.cut}
    (hres : ∀ h ∈ M, resolve res h ∈ M) (hA : ∀ a ∈ A, connectedComponent a ⊆ A)
    (hexit : ∀ h, J.cutExit h ∈ A ↔ h ∈ M) {T : Set (ℝ × ℝ)}
    (hcover : J.domain ∩ J.map ⁻¹' T ⊆ (⋃ a, J.arcNhd a) ∪ ⋃ c, J.openBox c)
    (hT : ∀ q ∈ T, ∀ h ∈ M, J.IsResolved q h.1 (res h.1)) {z : X}
    (hz : z ∈ ⋃ a ∈ A, J.arcNhd a) :
    connectedComponentIn (J.domain ∩ J.map ⁻¹' T) z ⊆
        (⋃ a ∈ A, J.arcNhd a) ∪ ⋃ h ∈ M, J.openHalf (res h.1) h ∧
      ∀ c, (∀ h ∈ M, h.1 ≠ c) →
        Disjoint (connectedComponentIn (J.domain ∩ J.map ⁻¹' T) z) (J.openBox c) := by
  set W := (⋃ a ∈ A, J.arcNhd a) ∪ ⋃ h ∈ M, J.openHalf (res h.1) h
  set W' := (⋃ a ∈ Aᶜ, J.arcNhd a) ∪
    ⋃ c, (J.openBox c ∩ (⋃ h ∈ {h ∈ M | h.1 = c}, J.half (res c) h)ᶜ)
  -- an arc of the union meets a box only in halves of the union
  have hkey : ∀ a ∈ A, ∀ c, ∀ x ∈ J.arcNhd a, x ∈ J.box c →
      x ∈ ⋃ h ∈ {h ∈ M | h.1 = c}, J.half (res c) h := by
    intro a ha c x hx hb
    obtain ⟨i, hi⟩ := J.exists_mem_half (res c) hb
    obtain ⟨k, hk, hkh⟩ := J.exists_exit_of_mem_arcNhd hx hi
    have hkM : k ∈ M := (hexit k).1 (hA a ha hk)
    refine mem_biUnion (show (c, i) ∈ {h ∈ M | h.1 = c} from ⟨?_, rfl⟩) hi
    rcases J.eq_or_eq_of_exit_mem_half (res := res) (h := (c, i)) hkh with e | e
    · exact e ▸ hkM
    · have := hres k hkM
      rwa [e, SaddleJoins.resolve_resolve] at this
  have hsub : J.domain ∩ J.map ⁻¹' T ⊆ W ∪ W' := by
    rintro x ⟨hxd, hxT⟩
    rcases hcover ⟨hxd, hxT⟩ with h | h
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      by_cases haA : a ∈ A
      · exact Or.inl (Or.inl (mem_biUnion haA ha))
      · exact Or.inr (Or.inl (mem_biUnion (show a ∈ Aᶜ from haA) ha))
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      by_cases hh : x ∈ ⋃ h ∈ {h ∈ M | h.1 = c}, J.half (res c) h
      · obtain ⟨h', ⟨hM, rfl⟩, hx'⟩ := mem_iUnion₂.1 hh
        exact Or.inl (Or.inr (mem_biUnion hM
          (J.mem_openHalf_of_isResolved hc hx' (hT _ hxT h' hM))))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨c, hc, hh⟩))
  have hdisj : Disjoint W W' := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases hx with hx | hx <;> obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx <;> rcases hx' with hx' | hx'
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 (J.disjoint_arcNhd fun h => hb (hA a ha h)) hxa hxb
    · obtain ⟨c, hc, hn⟩ := mem_iUnion.1 hx'
      exact hn (hkey a ha c x hxa (J.openBox_subset_box c hc))
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx'
      obtain ⟨k, hk, hkh⟩ := J.exists_exit_of_mem_arcNhd hxb (J.openHalf_subset_half _ _ hxa)
      have hkM : k ∈ M := by
        rcases J.eq_or_eq_of_exit_mem_half hkh with e | e
        exacts [e ▸ ha, e ▸ hres a ha]
      exact hb (hA _ ((hexit k).2 hkM) (connectedComponent_eq hk ▸ mem_connectedComponent))
    · obtain ⟨c, hc, hn⟩ := mem_iUnion.1 hx'
      obtain rfl : a.1 = c := by
        by_contra hne
        exact disjoint_left.1 (J.disjoint_boxes hne) (J.openBox_subset_box _ hxa.1)
          (J.openBox_subset_box _ hc)
      exact hn (mem_biUnion (show a ∈ {h ∈ M | h.1 = a.1} from ⟨ha, rfl⟩)
        (J.openHalf_subset_half _ _ hxa))
  have hWo : IsOpen W := (isOpen_biUnion fun a _ => J.isOpen_arcNhd a).union
    (isOpen_biUnion fun h _ => J.isOpen_openHalf _ h)
  have hW'o : IsOpen W' := (isOpen_biUnion fun a _ => J.isOpen_arcNhd a).union
    (isOpen_iUnion fun c => (J.isOpen_openBox c).inter
      ((toFinite _).isClosed_biUnion fun h _ => J.isClosed_half _ h).isOpen_compl)
  have hcc : connectedComponentIn (J.domain ∩ J.map ⁻¹' T) z ⊆ W := by
    by_cases hzF : z ∈ J.domain ∩ J.map ⁻¹' T
    · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hWo hW'o hdisj
        ((connectedComponentIn_subset _ _).trans hsub)
        ⟨z, mem_connectedComponentIn hzF, Or.inl hz⟩
    · simp [connectedComponentIn_eq_empty hzF]
  refine ⟨hcc, fun c hc => disjoint_left.2 fun x hx hxb => ?_⟩
  rcases hcc hx with h | h
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 h
    obtain ⟨h', ⟨hM, hh'⟩, -⟩ := mem_iUnion₂.1 (hkey a ha c x hxa (J.openBox_subset_box c hxb))
    exact hc h' hM hh'
  · obtain ⟨h', hM, hx'⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (J.disjoint_boxes (hc h' hM)) (J.openBox_subset_box _ hx'.1)
      (J.openBox_subset_box _ hxb)

/-- A half edge with an end on its arc has no next one, and the end is the only one. -/
theorem IsEndOf.next_eq_none {J : DoubleSaddle X} {h : HalfEdge} {e : X} (he : J.IsEndOf h e) :
    J.next h = none := by
  obtain ⟨hend, b, rfl, hb⟩ := he
  cases hn : J.next h with
  | none => rfl
  | some k =>
    obtain ⟨hne, hk⟩ := J.next_eq_some_iff.1 hn
    have hnf : ∀ k', b ≠ J.cutExit k' := fun k' e =>
      J.notMem_box_of_mem_frontier hend.1 k'.1 ((congrArg Subtype.val e : (b : X) = J.exit k') ▸
        J.exit_mem_box k')
    rcases J.eq_or_eq_or_eq_of_marks (J.exit_mem_marks h) (J.exit_mem_marks k)
      (J.markDist_eq_zero.2 (Or.inr hend)) hk hb with e | e | e
    exacts [absurd (J.exit_injective (congrArg Subtype.val e)).symm hne, absurd e.symm (hnf h),
      absurd e.symm (hnf k)]

/-- The end on the arc of a half edge is unique. -/
theorem IsEndOf.unique {J : DoubleSaddle X} {h : HalfEdge} {e e' : X} (he : J.IsEndOf h e)
    (he' : J.IsEndOf h e') : e = e' := by
  obtain ⟨hend, b, rfl, hb⟩ := he
  obtain ⟨hend', b', rfl, hb'⟩ := he'
  have hnf : ∀ v : J.cut, (v : X) ∈ J.ends → J.cutExit h ≠ v := fun v hv e =>
    J.notMem_box_of_mem_frontier hv.1 h.1 (e ▸ J.exit_mem_box h)
  rcases J.eq_or_eq_or_eq_of_marks (J.exit_mem_marks h) (J.markDist_eq_zero.2 (Or.inr hend))
    (J.markDist_eq_zero.2 (Or.inr hend')) hb hb' with e | e | e
  exacts [absurd e (hnf b hend), absurd e (hnf b' hend'), congrArg Subtype.val e]

/-- Near an end the frontier meets each fibre once. -/
theorem exists_nhds_injOn_map {e : X} (he : e ∈ J.ends) :
    ∃ N, IsOpen N ∧ e ∈ N ∧ InjOn J.map (N ∩ frontier J.domain) := by
  obtain ⟨φ, hφ, hfst, hdom⟩ := J.frontier_chart e he.1 he.2
  refine ⟨φ.source, φ.open_source, hφ, fun x hx y hy hxy => φ.injOn hx.1 hy.1 ?_⟩
  have hz : ∀ w ∈ φ.source ∩ frontier J.domain, (φ w).2 = 0 := fun w hw => by
    refine le_antisymm (not_lt.1 fun h => hw.2.2 ?_)
      ((hdom w hw.1).1 (J.isClosed_domain.frontier_subset hw.2))
    exact mem_interior.2 ⟨φ.source ∩ φ ⁻¹' {q | 0 < q.2}, fun v hv => (hdom v hv.1).2 hv.2.le,
      φ.continuousOn.isOpen_inter_preimage φ.open_source
        (isOpen_lt continuous_const continuous_snd), hw.1, h⟩
  exact Prod.ext ((hfst x hx.1).trans (hxy.trans (hfst y hy.1).symm))
    ((hz x hx).trans (hz y hy).symm)

/-- Near the double value a component of a resolved fibre from the frontier either stays out of
the box of one saddle, also over values across the fold of that saddle, or runs from the end of
one half edge to that of the other end of a run through both. -/
theorem exists_nhds_component {O : X → Set X} (hO : ∀ e ∈ J.ends, O e ∈ 𝓝 e) :
    ∃ V ∈ 𝓝 J.value, ∀ res : Bool → Bool, ∀ q ∈ V, (∀ c, J.IsResolved q c (res c)) →
      ∀ z ∈ frontier J.domain, J.map z = q →
        (∃ c, ∀ T ⊆ V, (∀ q' ∈ T, J.IsResolved q' (!c) (res !c)) →
          Disjoint (connectedComponentIn (J.domain ∩ J.map ⁻¹' T) z) (J.openBox c)) ∨
        ∃ s o e e', SaddleJoins.IsThrough J.next res s o ∧ J.IsEndOf s e ∧ J.IsEndOf o e' ∧
          z ∈ O e ∧ ∀ z' ∈ frontier J.domain,
            z' ∈ connectedComponentIn (J.domain ∩ J.map ⁻¹' {q}) z → z' ≠ z → z' ∈ O e' := by
  classical
  choose! N hNo hNe hNinj using fun e he => J.exists_nhds_injOn_map (e := e) he
  -- the neighbourhood of an end inside the given one, its arc's and a chart
  let Ne : J.ends → Set X := fun e =>
    interior (O e) ∩ J.arcNhd ⟨e, J.mem_cut_of_mem_ends e.2⟩ ∩ N e
  have hNeo : ∀ e, IsOpen (Ne e) := fun e =>
    (isOpen_interior.inter (J.isOpen_arcNhd _)).inter (hNo e e.2)
  have hNem : ∀ e : J.ends, (e : X) ∈ Ne e := fun e =>
    ⟨⟨mem_interior_iff_mem_nhds.2 (hO e e.2), J.arc_subset_arcNhd _ (J.mem_arc_self ⟨e, _⟩)⟩,
      hNe e e.2⟩
  have hcov := J.eventually_subset J.isCompact_domain Subset.rfl
    ((isOpen_iUnion fun a => J.isOpen_arcNhd a).union (isOpen_iUnion fun c => J.isOpen_openBox c))
    (fun x hx => by
      by_cases h : ∀ c, x ∉ J.openBox c
      · exact Or.inl (mem_iUnion.2 ⟨⟨x, hx.1, hx.2, h⟩,
          J.arc_subset_arcNhd _ (J.mem_arc_self ⟨x, hx.1, hx.2, h⟩)⟩)
      · obtain ⟨c, hc⟩ := not_forall.1 h
        exact Or.inr (mem_iUnion.2 ⟨c, not_not.1 hc⟩))
  have hfr := J.eventually_subset
    (J.isCompact_domain.of_isClosed_subset isClosed_frontier J.isClosed_domain.frontier_subset)
    J.isClosed_domain.frontier_subset (isOpen_iUnion hNeo)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hNem ⟨x, hx⟩⟩)
  refine ⟨_, hcov.and hfr, fun res q hq hres z hz hzq => ?_⟩
  obtain ⟨e₀, ⟨⟨hzO, hza⟩, hzN⟩⟩ := mem_iUnion.1 (hq.2 ⟨hz, hzq⟩)
  set a₀ : J.cut := ⟨e₀, J.mem_cut_of_mem_ends e₀.2⟩
  -- the cover over a set of nearby values
  have hcover : ∀ T ⊆ {q | J.domain ∩ J.map ⁻¹' {q} ⊆ (⋃ a, J.arcNhd a) ∪ ⋃ c, J.openBox c},
      J.domain ∩ J.map ⁻¹' T ⊆ (⋃ a, J.arcNhd a) ∪ ⋃ c, J.openBox c :=
    fun T hT x hx => hT hx.2 ⟨hx.1, rfl⟩
  by_cases hex : ∃ h, J.cutExit h ∈ connectedComponent a₀
  swap
  · refine Or.inl ⟨false, fun T hT _ => ?_⟩
    have h := J.component_subset (res := res) (M := ∅) (A := connectedComponent a₀) (by simp)
      (fun a ha => (connectedComponent_eq ha).ge)
      (fun h => ⟨fun hh => absurd ⟨h, hh⟩ hex, fun hh => absurd hh (notMem_empty h)⟩)
      (hcover T fun x hx => (hT hx).1) (by simp) (z := z)
      (mem_biUnion mem_connectedComponent hza)
    exact h.2 false (by simp)
  obtain ⟨s, hs⟩ := hex
  have hsend : J.IsEndOf s e₀ :=
    ⟨e₀.2, a₀, rfl, connectedComponent_eq hs ▸ mem_connectedComponent⟩
  have hs0 := hsend.next_eq_none
  have hsym : ∀ a b, J.next a = some b → J.next b = some a := fun a b => J.next_symm
  set l := SaddleJoins.follow J.next res 4 s
  have hsl : s ∈ l := by simp [l, SaddleJoins.follow]
  set M : Set HalfEdge := {h | h ∈ l ∨ resolve res h ∈ l}
  set A : Set J.cut := {a | ∃ h ∈ M, a ∈ connectedComponent (J.cutExit h)}
  -- a half edge of the union with no next one is one of the two ends
  obtain ⟨o, ho, ho0, hlast⟩ :=
    SaddleJoins.exists_getLast (res := res) hsym J.next_irrefl hs0
  have hM : ∀ h ∈ M, (∀ k, J.next h = some k → k ∈ M) ∧ (J.next h = none → h = s ∨ h = o) := by
    rintro h (hh | hh)
    · rcases SaddleJoins.eq_or_exists_of_mem_follow hh with rfl | ⟨h₀, hh₀, e⟩
      · exact ⟨fun k hk => absurd (hs0.symm.trans hk) (by simp), fun _ => Or.inl rfl⟩
      · refine ⟨fun k hk => ?_, fun hn => absurd (hn.symm.trans (hsym _ _ e)) (by simp)⟩
        obtain rfl : resolve res h₀ = k := Option.some.inj ((hsym _ _ e).symm.trans hk)
        exact Or.inr ((SaddleJoins.resolve_resolve res h₀).symm ▸ hh₀)
    · have hr : resolve res (resolve res h) = h := SaddleJoins.resolve_resolve res h
      refine ⟨fun k hk => Or.inl (SaddleJoins.mem_follow hsym J.next_irrefl hs0 hh (hr.symm ▸ hk)),
        fun hn => Or.inr ?_⟩
      have := hlast _ hh (hr.symm ▸ hn)
      rwa [hr] at this
  have hcs : ∀ T ⊆ {q | J.domain ∩ J.map ⁻¹' {q} ⊆ (⋃ a, J.arcNhd a) ∪ ⋃ c, J.openBox c},
      (∀ q' ∈ T, ∀ h ∈ M, J.IsResolved q' h.1 (res h.1)) →
      connectedComponentIn (J.domain ∩ J.map ⁻¹' T) z ⊆
          (⋃ a ∈ A, J.arcNhd a) ∪ ⋃ h ∈ M, J.openHalf (res h.1) h ∧
        ∀ c, (∀ h ∈ M, h.1 ≠ c) →
          Disjoint (connectedComponentIn (J.domain ∩ J.map ⁻¹' T) z) (J.openBox c) := by
    intro T hT hTres
    refine J.component_subset (res := res) (M := M) (A := A) ?_ ?_ ?_ (hcover T hT) hTres
      (mem_biUnion (show a₀ ∈ A from ⟨s, Or.inl hsl, connectedComponent_eq hs ▸
        mem_connectedComponent⟩) hza)
    · rintro h (hh | hh)
      exacts [Or.inr ((SaddleJoins.resolve_resolve res h).symm ▸ hh), Or.inl hh]
    · rintro a ⟨h, hh, ha⟩ b hb
      exact ⟨h, hh, connectedComponent_eq ha ▸ hb⟩
    · refine fun k => ⟨?_, fun hk => ⟨k, hk, mem_connectedComponent⟩⟩
      rintro ⟨h, hh, hk⟩
      rcases eq_or_ne k h with rfl | hne
      · exact hh
      · exact (hM h hh).1 k (J.next_eq_some_iff.2 ⟨hne, hk⟩)
  by_cases hboth : ∀ c, ∃ h ∈ l, h.1 = c
  swap
  · obtain ⟨c, hc⟩ := not_forall.1 hboth
    have hMc : ∀ h ∈ M, h.1 ≠ c := by
      rintro h (hh | hh) e
      exacts [hc ⟨h, hh, e⟩, hc ⟨_, hh, e⟩]
    refine Or.inl ⟨c, fun T hT hTres =>
      (hcs T (fun x hx => (hT hx).1) fun q' hq' h hh => ?_).2 c hMc⟩
    rw [Bool.eq_not.2 (hMc h hh)]
    exact hTres q' hq'
  obtain ⟨e', he'⟩ := J.exists_isEndOf ho0
  refine Or.inr ⟨s, o, e₀, e', ⟨hs0, ho0, ho, hboth⟩, hsend, he', interior_subset hzO,
    fun z' hz' hzz hne => ?_⟩
  obtain ⟨hsub, -⟩ := hcs {q} (singleton_subset_iff.2 hq.1)
    (fun q' hq' h _ => (mem_singleton_iff.1 hq').symm ▸ hres h.1)
  have hz'q : J.map z' = q := (connectedComponentIn_subset _ _ hzz).2
  obtain ⟨e₁, ⟨⟨hz'O, hz'a⟩, hz'N⟩⟩ := mem_iUnion.1 (hq.2 ⟨hz', hz'q⟩)
  set a₁ : J.cut := ⟨e₁, J.mem_cut_of_mem_ends e₁.2⟩
  rcases hsub hzz with h | h
  · obtain ⟨a, ⟨k, hk, hka⟩, hz'a'⟩ := mem_iUnion₂.1 h
    have ha₁ : a₁ ∈ connectedComponent a := by
      by_contra hn
      exact disjoint_left.1 (J.disjoint_arcNhd hn) hz'a' hz'a
    have hk1 : J.IsEndOf k e₁ := ⟨e₁.2, a₁, rfl, connectedComponent_eq hka ▸ ha₁⟩
    rcases (hM k hk).2 hk1.next_eq_none with rfl | rfl
    · refine absurd (hNinj e₀ e₀.2 ?_ ⟨hzN, hz⟩ (hz'q.trans hzq.symm)) hne
      exact ⟨(hk1.unique hsend) ▸ hz'N, hz'⟩
    · exact hk1.unique he' ▸ interior_subset hz'O
  · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 h
    exact absurd (J.openBox_subset_box _ hk.1) (J.notMem_box_of_mem_frontier hz' k.1)

end Canon.GordonLuecke.DoubleSaddle

end
