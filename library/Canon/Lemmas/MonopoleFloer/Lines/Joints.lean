/-
Lines between data are joined in long necks.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Later
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OverlappingHalves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.OuterEnds

/-!
# Joined lines exist

A line to a datum and a line from this datum to a third one are put one after the other.  Between
them both metrics and both spin-c structures are those of the cylinder over the datum.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_joint`: joints with necks of any length.
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.PropertyP (lateTime lateTime_of_ge lateTime_of_nonpos lateTime_nonpos
  lateTime_lt_iff lateTime_pos_iff)

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot

/-- The time on an end which begins later. -/
private theorem isLaterTime {L : Type*} (g : L → ℝ) {a : ℝ} (ha : 0 < a) :
    IsLaterTime a (fun x => lateTime (g x)) fun x => lateTime (g x - a) where
  eq_sub x hx := by
    have h1 := lateTime_pos_iff.1 (ha.trans_le hx)
    change a ≤ lateTime (g x) at hx
    rw [lateTime_of_ge h1.le] at hx
    show lateTime (g x - a) = lateTime (g x) - a
    rw [lateTime_of_ge h1.le, lateTime_of_ge (by linarith)]
    ring
  nonpos x hx := lateTime_nonpos <| not_lt.1 fun h1 => by
    change lateTime (g x) ≤ a at hx
    rw [lateTime_of_ge (by linarith)] at hx
    linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The time on an end of a product with the line. -/
private theorem isEndTime {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {κ : Type*}
    {e : κ → T.End (𝓡 3)} {τ s : ℝ × Y → ℝ} (h : IsEndSystem τ e) (k : κ) {a : ℝ}
    {g : (e k).Slice → Y} (hg : Function.Surjective g)
    (he : ∀ t y, 0 < (e k).sign * t → (e k).map (t, y) = (a + t, g y))
    (hs : ∀ p, s p = lateTime ((e k).sign * (p.1 - a) - 1)) :
    IsEndTime (fun _ : Unit => e k) s := by
  obtain ⟨u, hu⟩ := h.exists_isEndTime fun _ : Unit => k
  obtain rfl : s = u := by
    funext ⟨t, y⟩
    rw [hs]
    by_cases ht : 0 < (e k).sign * (t - a)
    · obtain ⟨z, rfl⟩ := hg y
      have h1 := hu.apply_map () (t - a, z) (((e k).mem_source_map _).2 ht)
      rw [he _ _ ht, add_sub_cancel] at h1
      exact h1.symm
    · refine (lateTime_of_nonpos (by linarith)).trans (hu.eq_neg_one _ fun h1 => ht ?_).symm
      obtain ⟨⟨t', z⟩, h2, h3⟩ := (e k).map.image_source_eq_target.ge (by simpa using h1)
      have h4 := ((e k).mem_source_map _).1 h2
      rw [he _ _ h4] at h3
      obtain rfl : a + t' = t := congrArg Prod.fst h3
      rwa [add_sub_cancel_left]
  exact hu

variable {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f') (V' : D'.Line D'' f' f'') {r : ℝ}

/-- One line after the other. -/
private theorem exists_isNeckOf (hr : 0 < r) :
    ∃ (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4) (S : SpincBundle T)
      (X : LongNeck V.frame (fun p => lateTime (1 * (p.1 - V.stop) - 1)) V'.frame
        (fun p => lateTime (-1 * (p.1 - V'.start) - 1)) T r),
      IsNeckOf X S V.cylinders.swap V'.cylinders ∧ (∀ p, X.left p = p) ∧
        ∀ p, X.right p = (p.1 + (V.stop - V'.start + (2 * r + 6)), p.2) := by
  set c := V.stop - V'.start + (2 * r + 6) with hc
  let Φ (k : Unit) := (V.cylinders.swap.toEnd (.inl k)).toMetricEnd
  let Φ' (k : Unit) := (V'.cylinders.toEnd (.inl k)).toMetricEnd
  have hs : IsEndTime Φ fun p => lateTime (1 * (p.1 - V.stop) - 1) :=
    isEndTime V.cylinders.swap.isEndSystem (.inl ()) f'.surjective
      (fun t y ht => V.map_inr t y (ht.trans_eq (one_mul t))) fun _ => rfl
  have hs' : IsEndTime Φ' fun p => lateTime (-1 * (p.1 - V'.start) - 1) :=
    isEndTime V'.cylinders.isEndSystem (.inl ()) f'.surjective
      (fun t y ht => V'.map_inl t y (neg_pos.1 (ht.trans_eq (neg_one_mul t)))) fun _ => rfl
  let j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y) :=
    .ofSet {p | lateTime (1 * (p.1 - V.stop) - 1) < 2 * r}
      (isOpen_lt hs.contMDiff.continuous continuous_const)
  let j' := (translate Y c).restrOpen {p | lateTime (-1 * (p.1 - V'.start) - 1) < 2 * r}
    (isOpen_lt hs'.contMDiff.continuous continuous_const)
  have hj (p : ℝ × Y) : p ∈ j.source ↔ p.1 < V.stop + (2 * r + 3) :=
    (lateTime_lt_iff (by linarith)).trans (by constructor <;> intro h <;> linarith)
  have hj' (p : ℝ × Y) : p ∈ j'.source ↔ V'.start - (2 * r + 3) < p.1 :=
    (and_iff_right trivial).trans
      ((lateTime_lt_iff (by linarith)).trans (by constructor <;> intro h <;> linarith))
  have ht' (p : ℝ × Y) : p ∈ j'.target ↔ V.stop + 3 < p.1 :=
    (hj' (p.1 + -c, p.2)).trans (by rw [hc]; constructor <;> intro h <;> linarith)
  have hΦ : AreOpposite Φ Φ' fun _ => .refl D'.Slice :=
    ⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim, fun _ => rfl,
      fun _ => MetricFrame.isIdentification_refl_iff.2 rfl⟩
  have st : IsStretched Φ Φ' (fun _ => .refl D'.Slice) id (translate Y c)
      (fun _ p => (V.stop + (2 * r + 6) * p.1, f' p.2)) r j j' fun t => t / (2 * r + 6) :=
    { apply_left := fun p hp => ⟨(hs.eq_neg_one p hp).trans_lt (by linarith), rfl⟩
      apply_right := fun p hp => ⟨⟨trivial, (hs'.eq_neg_one p hp).trans_lt (by linarith)⟩, rfl⟩
      abs_lt_one := fun t ht => by
        rw [abs_of_pos (div_pos ht.1 (by linarith)), div_lt_one (by linarith)]
        exact ht.2
      apply_map_left := fun _ t y ht => by
        have h1 := V.map_inr (1 * t) y (by linarith [ht.1])
        refine ⟨(hj _).2 ((congrArg Prod.fst h1).trans_lt (by linarith [ht.2])),
          h1.trans (Prod.ext ?_ rfl)⟩
        show V.stop + 1 * t = V.stop + (2 * r + 6) * (1 * (t / (2 * r + 6)))
        rw [one_mul, one_mul, mul_div_cancel₀ _ (by linarith)]
      apply_map_right := fun _ t y ht => by
        have h1 := V'.map_inl (1 * (t - (2 * r + 6))) y (by linarith [ht.2])
        refine ⟨(hj' _).2 (lt_of_lt_of_eq (by linarith [ht.1]) (congrArg Prod.fst h1).symm),
          (congrArg (translate Y c) h1).trans (Prod.ext ?_ rfl)⟩
        show V'.start + 1 * (t - (2 * r + 6)) + c = V.stop + (2 * r + 6) * (1 * (t / (2 * r + 6)))
        rw [one_mul, one_mul, mul_div_cancel₀ _ (by linarith), hc]
        ring
      exists_of_mem_source := fun p hp => by
        have h1 := (hj p).1 hp.1
        have h2 := (ht' p).1 hp.2
        refine ⟨(), p.1 - V.stop, ⟨by linarith, by linarith⟩, f'.symm p.2, ?_⟩
        refine Eq.trans ?_ (V.map_inr (1 * (p.1 - V.stop)) (f'.symm p.2) (by linarith)).symm
        exact Prod.ext (by ring) (f'.apply_symm_apply p.2).symm }
  have hcov : j.target ∪ j'.target = univ := eq_univ_of_forall fun p => by
    rcases lt_or_ge p.1 (V.stop + (2 * r + 3)) with h | h
    exacts [.inl ((hj p).2 h), .inr ((ht' p).2 (by linarith))]
  have htr (a : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1 + a, p.2) := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  obtain ⟨hU, X, hX, hX'⟩ := st.exists_longNeck hΦ hs hs' hr rfl (univ_inter _) contMDiffOn_id
    contMDiffOn_id (htr c).contMDiffOn (htr (-c)).contMDiffOn hcov
  let B := (sliceSpinors D'.isLocalFrameOn D'.contMDiff_field D'.field_ne_zero).toMetricBundle
  have hi {F : MetricBundle V.frame ℍ[ℝ]} {F' : MetricBundle V'.frame ℍ[ℝ]}
      (h : ∀ k, B.cylinder.IsIdentification F (Φ k).map)
      (h' : ∀ k, B.cylinder.IsIdentification F' (Φ' k).map) :
      F.IsIdentification F' (j.trans j'.symm) :=
    st.isIdentification hΦ h h' fun _ => B.isIdentification_refl
  have hp := hi (fun _ => V.cylinders.isIdentification_plus (.inr ()))
    fun _ => V'.cylinders.isIdentification_plus (.inl ())
  have hm := hi (fun _ => V.cylinders.isIdentification_minus (.inr ()))
    fun _ => V'.cylinders.isIdentification_minus (.inl ())
  refine ⟨_, V.bundle.union hU V'.bundle hp hm, X, ⟨?_, ?_, ?_, ?_, hs, hs', fun _ => rfl,
    fun k t y ht => ?_⟩, fun p => by rw [hX]; rfl, fun p => by rw [hX']; rfl⟩
  · rw [hX]; exact MetricBundle.isIdentification_union_left hU hp
  · rw [hX]; exact MetricBundle.isIdentification_union_left hU hm
  · rw [hX']; exact MetricBundle.isIdentification_union_right hU hp
  · rw [hX']; exact MetricBundle.isIdentification_union_right hU hm
  · rw [hX, hX']
    exact (st.apply_map_left k t y ⟨by linarith [ht.1], ht.2⟩).2.trans
      (st.apply_map_right k t y ⟨ht.1, by linarith [ht.2]⟩).2.symm

/-- The joined line.  Its form is that of one line after the other. -/
private theorem exists_joinedLine (hr : 0 < r) : ∃ (L : D.Line D'' f f'')
    (X : LongNeck V.frame (fun p => lateTime (1 * (p.1 - V.stop) - 1)) V'.frame
      (fun p => lateTime (-1 * (p.1 - V'.start) - 1)) L.frame (r + 20)),
    IsNeckOf X L.bundle V.cylinders.swap V'.cylinders ∧
      HasOuterEnds X V.cylinders.swap V'.cylinders L.cylinders ∧
      (∀ p, V.timeAfter p < 2 * r → L.base (X.left p) = V.base p) ∧
      ∀ p, V'.timeBefore p < 2 * r → L.base (X.right p) = V'.base p := by
  have : T2Space Y := f.toHomeomorph.t2Space
  obtain ⟨T, S, X, hS, hX, hX'⟩ := V.exists_isNeckOf V' (r := r + 20) (by linarith)
  obtain ⟨W, hW⟩ := hS.exists_hasOuterEnds
  set c := V.stop - V'.start + (2 * (r + 20) + 6) with hc
  have hV := V.start_lt_stop
  have hV' := V'.start_lt_stop
  let b (p : ℝ × Y) : PairSpace := V.base p + V'.base (p.1 - c, p.2)
  have hb {p : ℝ × Y} (hp : p.1 < V.stop + 2 * r + 24) : b (X.left p) = V.base p := by
    have h1 : V'.base (p.1 - c, p.2) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      linarith [show V'.start - 22 ≤ p.1 - c from (V'.tsupport_base_subset h).1.1]
    rw [hX]
    exact (congrArg (V.base p + ·) h1).trans (add_zero _)
  have hb' {p : ℝ × Y} (hp : V.stop + 22 < p.1 + c) : b (X.right p) = V'.base p := by
    have h1 : V.base (p.1 + c, p.2) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      (V.tsupport_base_subset h).1.2.not_gt hp
    rw [hX']
    refine (congrArg (· + V'.base (p.1 + c - c, p.2)) h1).trans ((zero_add _).trans ?_)
    rw [add_sub_cancel_right]
  have hs {p : ℝ × Y} (hp : p.1 < V.stop + 2 * r + 24) : S.targets.IsSmoothAt b (X.left p) := by
    have h1 := SpincBundle.isIdentification_targets hS.isIdentification_minus_left
    refine (h1.isSmoothAt_comp_iff (X.isNeckHalf_left.source_eq.ge
      ((lateTime_lt_iff (by linarith)).2 (by linarith)))).1
        ((V.isForm_base.isSmooth.isSmoothAt p).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq using hb hq
  have hs' {p : ℝ × Y} (hp : V.stop + 22 < p.1 + c) : S.targets.IsSmoothAt b (X.right p) := by
    have h1 := SpincBundle.isIdentification_targets hS.isIdentification_minus_right
    refine (h1.isSmoothAt_comp_iff (X.isNeckHalf_right.source_eq.ge
      ((lateTime_lt_iff (by linarith)).2 (by linarith)))).1
        ((V'.isForm_base.isSmooth.isSmoothAt p).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_const (continuous_fst.add continuous_const)).mem_nhds hp]
      with q hq using hb' hq
  have hp (p : ℝ × Y) : (∃ q : ℝ × Y, q.1 < V.stop + 2 * r + 24 ∧ X.left q = p) ∨
      ∃ q : ℝ × Y, V.stop + 22 < q.1 + c ∧ X.right q = p := by
    rcases lt_or_ge p.1 (V.stop + 2 * r + 24) with h | h
    · exact .inl ⟨p, h, hX p⟩
    · exact .inr ⟨(p.1 - c, p.2), by linarith [sub_add_cancel p.1 c],
        (hX' _).trans (Prod.ext (sub_add_cancel _ _) rfl)⟩
  refine ⟨{
    frame := T
    bundle := S
    base := b
    isForm_base :=
      { isSmooth := MetricBundle.isSmooth_iff.2 fun p => by
          obtain ⟨q, h1, rfl⟩ | ⟨q, h1, rfl⟩ := hp p
          exacts [hs h1, hs' h1]
        hasCompactSupport := V.isForm_base.hasCompactSupport.add
          (V'.isForm_base.hasCompactSupport.comp_homeomorph
            ((Homeomorph.subRight c).prodCongr (Homeomorph.refl Y)))
        eq_zero := fun p => ⟨(congrArg₂ (· + ·) (V.isForm_base.eq_zero p).1
          (V'.isForm_base.eq_zero _).1).trans (add_zero 0), (congrArg₂ (· + ·)
            (V.isForm_base.eq_zero p).2 (V'.isForm_base.eq_zero _).2).trans (add_zero 0)⟩ }
    start := V.start
    stop := V'.stop + c
    start_lt_stop := by linarith
    cylinders := W
    map_inl := fun t y ht => (hW.apply_left () (t, y) ((W.mem_source_map (.inl ()) _).2
      ((neg_pos.2 ht).trans_eq (neg_one_mul t).symm))).trans ((hX _).trans (V.map_inl t y ht))
    map_inr := fun t y ht => (hW.apply_right () (t, y) ((W.mem_source_map (.inr ()) _).2
      (ht.trans_eq (one_mul t).symm))).trans ((congrArg X.right (V'.map_inr t y ht)).trans
        ((hX' _).trans (Prod.ext (add_right_comm _ _ _) rfl)))
    tsupport_base_subset := closure_minimal (fun p h => ⟨?_, trivial⟩)
      (isClosed_Icc.prod isClosed_univ) }, X, hS, hW, fun p h => hb ?_, fun p h => hb' ?_⟩
  · obtain ⟨q, h1, rfl⟩ | ⟨q, h1, rfl⟩ := hp p
    · rw [Function.mem_support, hb h1] at h
      obtain ⟨h2, h3⟩ := (V.tsupport_base_subset (subset_tsupport _ h)).1
      rw [hX]
      exact ⟨h2, by linarith⟩
    · rw [Function.mem_support, hb' h1] at h
      obtain ⟨h2, h3⟩ := (V'.tsupport_base_subset (subset_tsupport _ h)).1
      rw [hX']
      exact ⟨by linarith, by linarith⟩
  · linarith [(lateTime_lt_iff (by linarith)).1 h]
  · linarith [(lateTime_lt_iff (by linarith)).1 h]

/-- **Joined lines exist**, with necks of any length. -/
theorem exists_joint (hr : 0 < r) : ∃ J : V.Joint V', J.radius = r := by
  obtain ⟨L, X, hS, hW, hb, hb'⟩ := V.exists_joinedLine V' hr
  have hs : IsEndTime (fun k => (V.ends.swap.toEnd (.inl k)).toMetricEnd) V.timeAfter :=
    isEndTime V.ends.swap.isEndSystem (.inl ()) (a := V.stop + 20) f'.surjective
      (fun t y ht => (V.map_inr (t + 1 * 20) y (by linarith [ht.trans_eq (one_mul t)])).trans
        (Prod.ext (by ring) rfl)) fun p => congrArg (fun t => lateTime (t - 1)) (one_mul _).symm
  have hs' : IsEndTime (fun k => (V'.ends.toEnd (.inl k)).toMetricEnd) V'.timeBefore :=
    isEndTime V'.ends.isEndSystem (.inl ()) (a := V'.start - 20) f'.surjective
      (fun t y ht => (V'.map_inl (t + -1 * 20) y (by linarith [ht.trans_eq (neg_one_mul t)])).trans
        (Prod.ext (by ring) rfl)) fun p => congrArg (fun t => lateTime (t - 1))
          ((neg_one_mul _).trans (neg_sub _ _)).symm
  have ho := isOpen_lt hs.contMDiff.continuous (continuous_const (y := 2 * r))
  have ho' := isOpen_lt hs'.contMDiff.continuous (continuous_const (y := 2 * r))
  have hlt : IsLaterTime 20 (fun p => lateTime (1 * (p.1 - V.stop) - 1)) V.timeAfter := by
    convert isLaterTime (fun p : ℝ × Y => 1 * (p.1 - V.stop) - 1) (a := 20) (by norm_num) using 1
    exact funext fun p => congrArg lateTime (by ring)
  have hlt' : IsLaterTime 20 (fun p => lateTime (-1 * (p.1 - V'.start) - 1)) V'.timeBefore := by
    convert isLaterTime (fun p : ℝ × Y => -1 * (p.1 - V'.start) - 1) (a := 20) (by norm_num) using 1
    exact funext fun p => congrArg lateTime (by ring)
  refine ⟨{
    line := L
    radius := r
    neck := X.later hr (by norm_num) hlt hlt' hs.toIsNeckTime hs'.toIsNeckTime
    isNeckOf :=
      { isIdentification_plus_left := hS.isIdentification_plus_left.restrOpen ho
        isIdentification_minus_left := hS.isIdentification_minus_left.restrOpen ho
        isIdentification_plus_right := hS.isIdentification_plus_right.restrOpen ho'
        isIdentification_minus_right := hS.isIdentification_minus_right.restrOpen ho'
        isEndTime_left := hs
        isEndTime_right := hs'
        sign_eq := fun _ => rfl
        apply_neck := fun k t y ht => ?_ }
    hasOuterEnds := ⟨fun k p hp => ?_, fun k p hp => ?_⟩
    base_left := fun p hp => hb p hp.2
    base_right := fun p hp => hb' p hp.2 }, rfl⟩
  · have h1 := hS.apply_neck k (t + 20) y ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : 1 * (t + 20) = 1 * t + 1 * 20 := mul_add 1 t 20
    have h3 : 1 * (t + 20 - (2 * (r + 20) + 6)) = 1 * (t - (2 * r + 6)) + -1 * 20 := by ring
    rw [h2, h3] at h1
    exact h1
  · have h1 : 0 < -1 * p.1 := (L.ends.mem_source_map (.inl k) p).1 hp
    exact hW.apply_left k (p.1 + -1 * 20, p.2) ((L.cylinders.mem_source_map (.inl k) _).2
      (show 0 < -1 * (p.1 + -1 * 20) by linarith))
  · have h1 : 0 < 1 * p.1 := (L.ends.mem_source_map (.inr k) p).1 hp
    exact hW.apply_right k (p.1 + 1 * 20, p.2) ((L.cylinders.mem_source_map (.inr k) _).2
      (show 0 < 1 * (p.1 + 1 * 20) by linarith))

end FurtherProofs.MonopoleKnot.SliceDatum.Line
