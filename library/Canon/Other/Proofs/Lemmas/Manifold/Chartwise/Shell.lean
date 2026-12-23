import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Crossing

/-!
# The shell of a thickened graph

The shell of a thickened graph consists of the points of height strictly between zero and one. A
tube meets it in a punctured disc times the interval, and the round circles of this product are
the meridians of the edge. Bands of tubes are closed among the points of height less than one, so
the shell without the middle slices of some edges is open.

## Main definitions

* `Canon.GraphThickening.shell`, `Canon.GraphThickening.cutShell`;
* `Canon.GraphThickening.layer`: the part of a tube in the shell over given progress;
* `Canon.GraphThickening.meridian`, `Canon.GraphThickening.meridianLoop`: the round circle of
  radius one half at given progress, and the same as a loop in a set that holds it;
* `Canon.GraphThickening.sideProgress`: the progress just before and just after the middle slice.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Real

namespace Canon

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] (T : GraphThickening X)

/-- The points of height strictly between zero and one. -/
def shell : Set X :=
  T.height ⁻¹' Ioo 0 1

/-- The shell without the middle slices of the given edges. -/
def cutShell (E : Set (Fin T.edgeCount)) : Set X :=
  T.shell \ ⋃ i ∈ E, T.midSlice i

/-- The part of a tube in the shell at the given progress. -/
def layer (i : Fin T.edgeCount) (J : Set ℝ) : Set X :=
  T.tube i '' ((ball 0 1 \ {0}) ×ˢ J)

/-- The round circle of radius one half of a tube at progress `t`, once round in unit time. -/
def meridian (i : Fin T.edgeCount) (t s : ℝ) : X :=
  T.tube i (!₂[Real.cos (2 * π * s) / 2, Real.sin (2 * π * s) / 2], t)

/-- The progress of the two sides of a middle slice: a quarter and three quarters. -/
def sideProgress (b : Bool) : ℝ :=
  cond b (3 / 4) (1 / 4)

theorem sideProgress_mem (b : Bool) : sideProgress b ∈ Ioo (0 : ℝ) 1 \ {1 / 2} := by
  cases b <;> norm_num [sideProgress]

variable {T}
variable {i : Fin T.edgeCount} {J : Set ℝ} {E : Set (Fin T.edgeCount)} {x : X}

theorem mem_tube_source_iff {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ (T.tube i).source ↔ ‖p.1‖ < 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  simp [T.source_tube, mem_prod]

/-- In the coordinates of a tube the progress is the second one. -/
theorem progress_eq_snd (hx : x ∈ (T.tube i).target) :
    T.progress i x = ((T.tube i).symm x).2 := by
  conv_lhs => rw [← (T.tube i).right_inv hx]
  exact T.progress_tube i _ ((T.tube i).map_target hx)

/-- In the coordinates of a tube the height is the norm of the first one. -/
theorem height_eq_norm (hx : x ∈ (T.tube i).target) :
    T.height x = ‖((T.tube i).symm x).1‖ := by
  conv_lhs => rw [← (T.tube i).right_inv hx]
  exact T.height_tube i _ ((T.tube i).map_target hx)

theorem progress_mem_Ioo (hx : x ∈ (T.tube i).target) : T.progress i x ∈ Ioo (0 : ℝ) 1 := by
  rw [progress_eq_snd hx]
  exact (mem_tube_source_iff.1 ((T.tube i).map_target hx)).2

theorem height_lt_one (hx : x ∈ (T.tube i).target) : T.height x < 1 := by
  rw [height_eq_norm hx]
  exact (mem_tube_source_iff.1 ((T.tube i).map_target hx)).1

/-- A point of a layer is a point of its tube in the shell with progress in the given set. -/
theorem mem_layer (hJ : J ⊆ Ioo 0 1) :
    x ∈ T.layer i J ↔ x ∈ (T.tube i).target ∧ x ∈ T.shell ∧ T.progress i x ∈ J := by
  constructor
  · rintro ⟨p, ⟨⟨hp, hp0⟩, hpJ⟩, rfl⟩
    have hs : p ∈ (T.tube i).source :=
      mem_tube_source_iff.2 ⟨mem_ball_zero_iff.1 hp, hJ hpJ⟩
    refine ⟨(T.tube i).map_source hs, ?_, (T.progress_tube i p hs).symm ▸ hpJ⟩
    change T.height (T.tube i p) ∈ Ioo (0 : ℝ) 1
    rw [T.height_tube i p hs]
    exact ⟨norm_pos_iff.2 hp0, mem_ball_zero_iff.1 hp⟩
  · rintro ⟨hx, hs, hJx⟩
    refine ⟨(T.tube i).symm x, ⟨⟨mem_ball_zero_iff.2 (height_eq_norm hx ▸ hs.2), fun h => ?_⟩,
      progress_eq_snd hx ▸ hJx⟩, (T.tube i).right_inv hx⟩
    have := hs.1
    rw [height_eq_norm hx, mem_singleton_iff.1 h, norm_zero] at this
    exact this.false

/-- A point of a middle slice is a point of its tube at progress one half. -/
theorem mem_midSlice : x ∈ T.midSlice i ↔ x ∈ (T.tube i).target ∧ T.progress i x = 1 / 2 := by
  constructor
  · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
    have hs : p ∈ (T.tube i).source := mem_tube_source_iff.2
      ⟨mem_ball_zero_iff.1 hp, by rw [mem_singleton_iff.1 hp2]; norm_num⟩
    exact ⟨(T.tube i).map_source hs, (T.progress_tube i p hs).trans hp2⟩
  · rintro ⟨hx, h2⟩
    exact ⟨(T.tube i).symm x, ⟨mem_ball_zero_iff.2 (mem_tube_source_iff.1
      ((T.tube i).map_target hx)).1, (progress_eq_snd hx).symm.trans h2⟩,
      (T.tube i).right_inv hx⟩

/-- A band of a tube is closed among the points of height less than one. -/
theorem mem_target_of_mem_closure_band {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hx : T.height x < 1)
    (h : x ∈ closure {y | y ∈ (T.tube i).target ∧ T.progress i y ∈ Icc a b}) :
    x ∈ (T.tube i).target ∧ T.progress i x ∈ Icc a b := by
  set A := {y | y ∈ (T.tube i).target ∧ T.progress i y ∈ Icc a b}
  obtain ⟨v, hv⟩ := T.exists_mem_star hx
  obtain ⟨y, hyv, hy, -⟩ := mem_closure_iff_nhds.1 h _ ((T.isOpen_star v).mem_nhds hv)
  have hxs : x ∈ T.star (T.src i) ∪ T.star (T.tgt i) := by
    rcases T.mem_ends_of_mem_target hy hyv with rfl | rfl
    exacts [.inl hv, .inr hv]
  have hc : ContinuousWithinAt (T.progress i) A x :=
    ((T.continuousOn_progress i).continuousAt
      ((T.isOpen_star _).union (T.isOpen_star _) |>.mem_nhds hxs)).continuousWithinAt
  have hp : T.progress i x ∈ Icc a b :=
    isClosed_Icc.closure_subset (hc.mem_closure h fun z hz => hz.2)
  refine ⟨?_, hp⟩
  by_contra hx'
  rcases hxs with h1 | h1
  · rw [T.progress_src i x ⟨h1, hx'⟩] at hp
    linarith [hp.1]
  · rw [T.progress_tgt i x ⟨h1, hx'⟩] at hp
    linarith [hp.2]

/-- The shell is open. -/
theorem isOpen_shell (T : GraphThickening X) : IsOpen T.shell :=
  isOpen_Ioo.preimage T.height.continuous

/-- The shell without middle slices is open. -/
theorem isOpen_cutShell (T : GraphThickening X) (E : Set (Fin T.edgeCount)) :
    IsOpen (T.cutShell E) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h : ∀ i ∈ E, (closure (T.midSlice i))ᶜ ∈ 𝓝 x := fun i hi => by
    refine isClosed_closure.isOpen_compl.mem_nhds fun hc => hx.2 (mem_biUnion hi ?_)
    have := mem_target_of_mem_closure_band (i := i) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) hx.1.2 (closure_mono (fun y hy => show _ ∧ _ from
        ⟨(mem_midSlice.1 hy).1, (mem_midSlice.1 hy).2 ▸ left_mem_Icc.2 le_rfl⟩) hc)
    exact mem_midSlice.2 ⟨this.1, le_antisymm this.2.2 this.2.1⟩
  filter_upwards [T.isOpen_shell.mem_nhds hx.1, (biInter_mem E.toFinite).2 h] with y hy hy'
  refine ⟨hy, fun hm => ?_⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hm
  exact mem_iInter₂.1 hy' i hi (subset_closure hyi)

theorem layer_subset_shell (hJ : J ⊆ Ioo 0 1) : T.layer i J ⊆ T.shell :=
  fun _ hx => ((mem_layer hJ).1 hx).2.1

/-- A layer away from progress one half misses all middle slices. -/
theorem layer_subset_cutShell (hJ : J ⊆ Ioo 0 1 \ {1 / 2}) : T.layer i J ⊆ T.cutShell E := by
  intro x hx
  obtain ⟨hx, hs, hxJ⟩ := (mem_layer (hJ.trans sdiff_subset)).1 hx
  refine ⟨hs, fun hm => ?_⟩
  obtain ⟨j, -, hxj⟩ := mem_iUnion₂.1 hm
  obtain ⟨hxj, hh⟩ := mem_midSlice.1 hxj
  rcases eq_or_ne i j with rfl | hij
  · exact (hJ hxJ).2 hh
  · exact (T.disjoint_tube hij).notMem_of_mem_left hx hxj

variable (T i)

theorem norm_meridianPoint (s : ℝ) :
    ‖(!₂[Real.cos (2 * π * s) / 2, Real.sin (2 * π * s) / 2] : EuclideanSpace ℝ (Fin 2))‖ =
      1 / 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linear_combination (1 / 4) * Real.cos_sq_add_sin_sq (2 * π * s)

theorem continuous_meridian {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Continuous (T.meridian i t) := by
  refine (T.tube i).continuousOn.comp_continuous ?_ fun s => mem_tube_source_iff.2
    ⟨by rw [norm_meridianPoint]; norm_num, ht⟩
  fun_prop

theorem meridian_periodic (t s : ℝ) : T.meridian i t (s + 1) = T.meridian i t s := by
  simp only [meridian, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

variable {T i}

theorem meridian_mem_layer {t : ℝ} (ht : t ∈ J) (s : ℝ) : T.meridian i t s ∈ T.layer i J :=
  ⟨_, ⟨⟨mem_ball_zero_iff.2 (by rw [norm_meridianPoint]; norm_num), fun h => by
    have := congrArg norm (mem_singleton_iff.1 h)
    rw [norm_meridianPoint, norm_zero] at this
    norm_num at this⟩, ht⟩, rfl⟩

/-- The meridians of the two sides lie in every cut shell. -/
theorem meridian_side_mem_cutShell (b : Bool) (s : ℝ) :
    T.meridian i (sideProgress b) s ∈ T.cutShell E :=
  layer_subset_cutShell (J := {sideProgress b}) (by simpa using sideProgress_mem b)
    (meridian_mem_layer (mem_singleton _) s)

/-- A meridian as a loop in a set that holds it. -/
def meridianLoop (T : GraphThickening X) (i : Fin T.edgeCount) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Set X} (h : ∀ s, T.meridian i t s ∈ S) :
    Path (X := S) ⟨T.meridian i t 0, h 0⟩ ⟨T.meridian i t 0, h 0⟩ where
  toFun s := ⟨T.meridian i t s, h s⟩
  continuous_toFun :=
    Continuous.subtype_mk (f := fun s : unitInterval => T.meridian i t s.1)
      ((T.continuous_meridian i ht).comp continuous_subtype_val) fun s => h s.1
  source' := Subtype.ext (congrArg (T.meridian i t) Set.Icc.coe_zero)
  target' := Subtype.ext <| by
    change T.meridian i t ((1 : unitInterval) : ℝ) = T.meridian i t 0
    rw [Set.Icc.coe_one, ← T.meridian_periodic i t 0, zero_add]

end GraphThickening

end Canon
