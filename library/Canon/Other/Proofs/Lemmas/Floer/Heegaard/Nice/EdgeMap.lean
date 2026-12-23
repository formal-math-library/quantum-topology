import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Frame

/-!
# The edges of a transverse system as involutions of its darts

An edge joins two crossings that are neighbours on a circle. Going along it on one side sends the
dart at one end to the dart at the other, with the same region and the other parity; this is a
free involution which commutes with crossing the circle.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.edgeStep`: the involution of a family;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.dartRegion_edgeStep`: it keeps the region;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.OnEdge`: the darts at the ends of the edge through
  a point, with their existence and uniqueness up to the involution.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (F : H.CurveFrame o)

/-- No crossing is strictly between `t` and the time `t'` in direction `σ` from it. -/
def FreeBetween (a : Bool) (i : Fin m) (σ : Bool) (t t' : ℝ) : Prop :=
  ∀ x, 0 < sgn σ * (x - t) → 0 < sgn σ * (t' - x) → x ∉ F.times a i

/-- Two darts at the ends of one edge of the family, on one side of it. -/
def Joined (a : Bool) (d d' : H.Dart) : Prop :=
  ∃ i t t' σ v, 0 < sgn σ * (t' - t) ∧ F.FreeBetween a i σ t t' ∧
    F.DartAt a i t σ v d ∧ F.DartAt a i t' (!σ) v d'

/-- The dart `d` is at an end of the edge through the time `u`, on side `v` of it. -/
def OnEdge (a : Bool) (i : Fin m) (u : ℝ) (v : Bool) (d : H.Dart) : Prop :=
  u ∉ F.times a i ∧
    ∃ t σ, 0 < sgn σ * (u - t) ∧ F.FreeBetween a i σ t u ∧ F.DartAt a i t σ v d

variable {F}

theorem sgn_not (σ : Bool) : sgn (!σ) = -sgn σ := by cases σ <;> simp

theorem Joined.symm {a : Bool} {d d' : H.Dart} (h : F.Joined a d d') : F.Joined a d' d := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ := h
  refine ⟨i, t', t, !σ, v, ?_, fun x h1 h2 => ?_, hd', by simpa using hd⟩
  · rw [sgn_not]; linarith
  · rw [sgn_not] at h1 h2
    exact hfree x (by linarith) (by linarith)

/-- The first crossing in a direction is unique. -/
theorem FreeBetween.eq {a : Bool} {i : Fin m} {σ : Bool} {t x y : ℝ}
    (hx : F.FreeBetween a i σ t x) (hy : F.FreeBetween a i σ t y)
    (hxt : 0 < sgn σ * (x - t)) (hyt : 0 < sgn σ * (y - t))
    (hxT : x ∈ F.times a i) (hyT : y ∈ F.times a i) : x = y := by
  rcases lt_trichotomy (sgn σ * x) (sgn σ * y) with h | h | h
  · exact absurd hxT (hy x hxt (by linarith))
  · exact mul_left_cancel₀ (by cases σ <;> simp) h
  · exact absurd hyT (hx y hyt (by linarith))

theorem Joined.eq {a : Bool} {d d' d'' : H.Dart} (h : F.Joined a d d') (h' : F.Joined a d d'') :
    d' = d'' := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ := h
  obtain ⟨j, s, s', τ, w, hlt', hfree', hs, hs'⟩ := h'
  obtain ⟨rfl, rfl, rfl, n, rfl⟩ := hd.rep_eq hs
  have hfree'' : F.FreeBetween a j τ (t + n) (t' + n) := fun x h1 h2 hx => by
    refine hfree (x - n) (by linarith) (by linarith) ?_
    rwa [← F.times_add_int n, sub_add_cancel]
  have hlt'' : 0 < sgn τ * (t' + n - (t + n)) := by linarith
  obtain rfl : t' + n = s' :=
    hfree''.eq hfree' hlt'' hlt' (hd'.add_int n).mem_times hs'.mem_times
  exact (hd'.add_int n).eq hs'

theorem Joined.flipDart {a : Bool} {d d' : H.Dart} (h : F.Joined a d d') :
    F.Joined a (H.flipDart a d) (H.flipDart a d') := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ := h
  exact ⟨i, t, t', σ, !v, hlt, hfree, hd.flip_side, hd'.flip_side⟩

variable [T2Space S]

variable (F) in
theorem exists_joined (a : Bool) (d : H.Dart) : ∃ d', F.Joined a d d' := by
  obtain ⟨i, t, σ, v, hd⟩ := F.exists_dartAt a d
  obtain ⟨t', ht', hlt, hfree⟩ := F.exists_next ⟨t, hd.mem_times⟩ t σ
  obtain ⟨s, hs⟩ := F.exists_sign a i ht'
  exact ⟨_, i, t, t', σ, v, hlt, hfree, hd, hs (!σ) v⟩

variable (F) in
/-- The dart at the other end of the edge of a family, on the same side. -/
def edgeStep (a : Bool) (d : H.Dart) : H.Dart :=
  (F.exists_joined a d).choose

theorem joined_edgeStep (a : Bool) (d : H.Dart) : F.Joined a d (F.edgeStep a d) :=
  (F.exists_joined a d).choose_spec

theorem edgeStep_eq {a : Bool} {d d' : H.Dart} (h : F.Joined a d d') : F.edgeStep a d = d' :=
  (joined_edgeStep a d).eq h

variable (F) in
theorem involutive_edgeStep (a : Bool) : Involutive (F.edgeStep a) :=
  fun d => edgeStep_eq (joined_edgeStep a d).symm

theorem edgeStep_flipDart (a : Bool) (d : H.Dart) :
    F.edgeStep a (H.flipDart a d) = H.flipDart a (F.edgeStep a d) :=
  edgeStep_eq (joined_edgeStep a d).flipDart

theorem edgeStep_mod_two (a : Bool) (d : H.Dart) :
    (F.edgeStep a d).2.val % 2 ≠ d.2.val % 2 := by
  obtain ⟨i, t, t', σ, v, -, -, hd, hd'⟩ := joined_edgeStep (F := F) a d
  rw [hd.parity, hd'.parity]
  cases a <;> cases σ <;> cases v <;> simp

theorem edgeStep_ne (a : Bool) (d : H.Dart) : F.edgeStep a d ≠ d :=
  fun h => edgeStep_mod_two a d (by rw [h])

omit [T2Space S] in
/-- A time just past a crossing, in a given direction and closer than a given length. -/
theorem DartAt.exists_sideMem {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) {L : ℝ} (hL : 0 < L) :
    ∃ x, 0 < sgn σ * (x - t) ∧ sgn σ * (x - t) < L ∧
      F.SideMem a i x v (dartRegion F.isTransverse d) := by
  obtain ⟨w, ⟨hw, hpos⟩, hwL⟩ :=
    ((((tendsto_sgn_mul σ).eventually h.eventually_sideMem).and
      (eventually_sgn_mul_pos σ)).and (Ioo_mem_nhdsGT hL)).exists
  refine ⟨t + sgn σ * w, ?_, ?_, hw hpos⟩ <;>
    rw [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
  exacts [hwL.1, hwL.2]

theorem dartRegion_edgeStep (a : Bool) (d : H.Dart) :
    dartRegion F.isTransverse (F.edgeStep a d) = dartRegion F.isTransverse d := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ := joined_edgeStep (F := F) a d
  obtain ⟨x, hx1, hx2, hx⟩ := hd.exists_sideMem hlt
  obtain ⟨y, hy1, hy2, hy⟩ := hd'.exists_sideMem hlt
  refine F.sideMem_unique hy (F.sideMem_congr (fun z hz => ?_) hx)
  rw [sgn_not] at hy1 hy2
  obtain ⟨hz1, hz2⟩ := hz
  cases σ <;> simp only [sgn_true, sgn_false] at hx1 hx2 hy1 hy2 hlt <;>
    refine hfree z ?_ ?_ <;> simp only [sgn_true, sgn_false] <;>
    rcases le_total x y with hxy | hxy <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hxy] at hz1 hz2 <;> linarith

theorem OnEdge.dartRegion {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) : F.SideMem a i u v (dartRegion F.isTransverse d) := by
  obtain ⟨hu, t, σ, hlt, hfree, hd⟩ := h
  obtain ⟨x, hx1, hx2, hx⟩ := hd.exists_sideMem hlt
  refine F.sideMem_congr (fun z hz => ?_) hx
  by_cases hzu : z = u
  · rwa [hzu]
  rcases lt_or_gt_of_ne hzu with hzu | hzu <;> obtain ⟨hz1, hz2⟩ := hz <;>
    cases σ <;> simp only [sgn_true, sgn_false] at hx1 hx2 hlt <;>
    rcases le_total x u with hxu | hxu <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hxu] at hz1 hz2 <;>
    first
      | exfalso; linarith
      | (refine hfree z ?_ ?_ <;> simp only [sgn_true, sgn_false] <;> linarith)

variable (F) in
/-- Every point off the crossings of a crossed circle is on an edge. -/
theorem exists_onEdge {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i)
    (hne : (F.times a i).Nonempty) (v : Bool) : ∃ d, F.OnEdge a i u v d := by
  obtain ⟨t, ht, hlt, hfree⟩ := F.exists_next hne u false
  obtain ⟨s, hs⟩ := F.exists_sign a i ht
  refine ⟨_, hu, t, true, by simp at hlt ⊢; linarith, fun x h1 h2 => ?_, hs true v⟩
  simp at h1 h2
  exact hfree x (by simp; linarith) (by simp; linarith)

/-- The darts on one side of the edge through a point are its two ends. -/
theorem OnEdge.eq_or_eq_edgeStep {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d d' : H.Dart}
    (h : F.OnEdge a i u v d) (h' : F.OnEdge a i u v d') : d' = d ∨ d' = F.edgeStep a d := by
  obtain ⟨hu, t, σ, hlt, hfree, hd⟩ := h
  obtain ⟨-, t', σ', hlt', hfree', hd'⟩ := h'
  obtain rfl | rfl : σ' = σ ∨ σ' = !σ := by cases σ <;> cases σ' <;> simp
  · refine Or.inl ?_
    obtain rfl : t = t' := by
      rcases lt_trichotomy (sgn σ' * t) (sgn σ' * t') with h | h | h
      · exact absurd hd'.mem_times (hfree t' (by linarith) (by linarith))
      · exact mul_left_cancel₀ (by cases σ' <;> simp) h
      · exact absurd hd.mem_times (hfree' t (by linarith) (by linarith))
    exact hd'.eq hd
  · refine Or.inr (edgeStep_eq ⟨i, t, t', σ, v, ?_, fun x h1 h2 => ?_, hd, hd'⟩).symm
    · rw [sgn_not] at hlt'; linarith
    · rw [sgn_not] at hlt'
      rcases lt_trichotomy (sgn σ * x) (sgn σ * u) with h | h | h
      · exact hfree x h1 (by linarith)
      · rwa [mul_left_cancel₀ (by cases σ <;> simp) h]
      · exact hfree' x (by rw [sgn_not]; linarith) (by rw [sgn_not]; linarith)

omit [T2Space S] in
theorem OnEdge.add_int {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) (n : ℤ) : F.OnEdge a i (u + n) v d := by
  obtain ⟨hu, t, σ, hlt, hfree, hd⟩ := h
  refine ⟨(F.times_add_int n).not.2 hu, t + n, σ, by linarith, fun x h1 h2 hx => ?_, hd.add_int n⟩
  refine hfree (x - n) (by linarith) (by linarith) ?_
  rwa [← F.times_add_int n, sub_add_cancel]

omit [T2Space S] in
theorem OnEdge.flip_side {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) : F.OnEdge a i u (!v) (H.flipDart a d) := by
  obtain ⟨hu, t, σ, hlt, hfree, hd⟩ := h
  exact ⟨hu, t, σ, hlt, hfree, hd.flip_side⟩

omit [T2Space S] in
/-- An edge goes on as long as no crossing is met. -/
theorem OnEdge.congr {a : Bool} {i : Fin m} {u u' : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) (hfree : ∀ x ∈ uIcc u u', x ∉ F.times a i) :
    F.OnEdge a i u' v d := by
  obtain ⟨hu, t, σ, hlt, hft, hd⟩ := h
  have htm := hd.mem_times
  refine ⟨hfree u' right_mem_uIcc, t, σ, ?_, fun x h1 h2 => ?_, hd⟩
  · by_contra! hle
    refine hfree t ?_ htm
    cases σ <;> simp at hlt hle
    exacts [mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)]
  · by_cases hxu : 0 < sgn σ * (u - x)
    · exact hft x h1 hxu
    · refine hfree x ?_
      cases σ <;> simp at h2 hxu
      exacts [mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩),
        mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)]

/-- The times just past a crossing are on the edge of its dart. -/
theorem DartAt.eventually_onEdge {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) :
    ∀ᶠ u in 𝓝[≠] 0, 0 < sgn σ * u → F.OnEdge a i (t + u) v d := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (F.eventually_notMem_times a i t)
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℝ) hδ)] with u hu hpos
  obtain ⟨hne, hu⟩ := hu
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hu
  have key : ∀ y, 0 < sgn σ * y → sgn σ * y ≤ sgn σ * u → t + y ∉ F.times a i := fun y h1 h2 => by
    refine hsub ⟨?_, fun (hy : y = 0) => by simp [hy] at h1⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    cases σ <;> simp only [sgn_true, sgn_false] at h1 h2 hpos <;> constructor <;> linarith [hu.1,
      hu.2]
  refine ⟨key u hpos le_rfl, t, σ, by simpa using hpos, fun x h1 h2 => ?_, h⟩
  have := key (x - t) h1 (by linarith)
  rwa [add_sub_cancel] at this

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
