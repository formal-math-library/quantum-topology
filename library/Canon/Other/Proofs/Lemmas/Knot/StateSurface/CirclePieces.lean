import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Circles
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sides

/-!
# The circles of the all-`A` state are made of edges and corners

Between two crossings the circles of the all-`A` state follow an edge of the shadow, and inside a
square they follow the two arcs of the corners. Two of these pieces meet only at the common slot,
so the circle through a slot is the union of the pieces of its class under following edges and
`A`-smoothing.

## Main results

* `Canon.StateSurface.Crossings.square_mem_stateCurves_iff`: the circles in a square.
* `Canon.StateSurface.Crossings.exists_mem_stateCircle`: the circles through the slots are all.
* `Canon.StateSurface.Crossings.stateCircle_eq_iff_stateSetoid`: two slots have one circle exactly
  when they are on one circle of the code.
* `Canon.StateSurface.Crossings.isCompact_stateCircle`
-/

noncomputable section

open Set

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- Slots are on one state circle of the code exactly when they are joined by edges and arcs. -/
theorem circleAt_eq_iff_stateSetoid {x y : Fin D.numCrossings × Fin 4} :
    D.circleAt x = D.circleAt y ↔ D.stateSetoid ∅ x y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hrel : ∀ {u v : Fin D.numCrossings × Fin 4}, D.side u = D.side v →
        D.stateSetoid ∅ u v := fun {u v} h =>
      Quotient.exact (apply_eq_of_side_eq (F := Quotient.mk (D.stateSetoid ∅)) h fun z _ =>
        Quotient.sound (.symm _ _ (.trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl)))))
    rcases circleAt_eq_iff.1 h with h | h
    · exact (hrel h).symm
    · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (hrel h).symm
  · induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact (circleAt_edge a).symm
      · exact (circleAt_arcPartner a).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

end Canon.UnorientedDiagram

namespace Canon.StateSurface

/-! ### The arcs of the corners -/

/-- The closed square of half side `2`. -/
def innerSquare : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc (-2) 2

/-- The closed square of half side `3`. -/
def outerSquare : Set (ℝ × ℝ) := Icc (-3) 3 ×ˢ Icc (-3) 3

/-- The inner square lies in the outer one. -/
lemma innerSquare_subset_outerSquare : innerSquare ⊆ outerSquare :=
  prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) (Icc_subset_Icc (by norm_num)
      (by norm_num))

/-- The sign of a quadrant squares to one. -/
lemma side_mul_side (σ : Bool) : side σ * side σ = 1 := by
  cases σ <;> simp [side]

/-- Coordinates in which the arc of a corner is the second axis. -/
def cornerCoord (σ : Bool) : (ℝ × ℝ) ≃ₜ ℝ × ℝ where
  toFun u := (side σ * (u.1 + u.2) - max |u.1 - u.2| 1, u.1 - u.2)
  invFun v := ((side σ * (v.1 + max |v.2| 1) + v.2) / 2, (side σ * (v.1 + max |v.2| 1) - v.2) / 2)
  left_inv u := by
    cases σ <;> simp only [side, if_true, if_false, Bool.false_eq_true] <;> ext <;> ring
  right_inv v := by
    cases σ <;> simp only [side, if_true, if_false, Bool.false_eq_true] <;> ext <;>
      ring_nf
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An arc is where the first coordinate of its corner vanishes. -/
lemma mem_cornerArc_iff (σ : Bool) (u : ℝ × ℝ) :
    u ∈ cornerArc σ ↔ (cornerCoord σ u).1 = 0 := by
  simp [cornerArc, cornerCoord, sub_eq_zero]

/-- An arc is closed. -/
lemma isClosed_cornerArc (σ : Bool) : IsClosed (cornerArc σ) :=
  isClosed_eq (by fun_prop) (by fun_prop)

/-- The two arcs are apart. -/
lemma cornerArc_unique {σ τ : Bool} {u : ℝ × ℝ} (h : u ∈ cornerArc σ) (h' : u ∈ cornerArc τ) :
    σ = τ := by
  simp only [cornerArc, mem_ofPred_eq] at h h'
  have h1 : 1 ≤ max |u.1 - u.2| 1 := le_max_right _ _
  cases σ <;> cases τ <;> simp only [side, if_true, if_false, Bool.false_eq_true] at h h' <;>
    first | rfl | linarith

/-- The part of an arc in the inner square. -/
lemma cornerArc_inter_innerSquare (σ : Bool) :
    cornerArc σ ∩ innerSquare = (fun p => (cornerCoord σ).symm (0, p)) '' Icc (-2) 2 := by
  ext u
  constructor
  · rintro ⟨hu, ⟨a1, a2⟩, a3, a4⟩
    refine ⟨u.1 - u.2, ?_, ?_⟩
    · simp only [cornerArc, mem_ofPred_eq] at hu
      have := le_abs_self (u.1 - u.2)
      have := neg_abs_le (u.1 - u.2)
      have := le_max_left |u.1 - u.2| (1 : ℝ)
      rcases max_choice |u.1 - u.2| (1 : ℝ) with e | e <;> rw [e] at hu
      · rcases abs_cases (u.1 - u.2) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at hu <;>
          cases σ <;> simp only [side, if_true, if_false, Bool.false_eq_true] at hu <;>
          constructor <;> linarith
      · constructor <;> linarith
    · rw [(cornerCoord σ).symm_apply_eq]
      exact Prod.ext ((mem_cornerArc_iff σ u).1 hu).symm rfl
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨(mem_cornerArc_iff σ _).2 (by simp), ?_⟩
    have h1 : max |p| 1 ≤ 2 := max_le (abs_le.2 ⟨hp1, hp2⟩) (by norm_num)
    have h2 : 1 ≤ max |p| 1 := le_max_right _ _
    cases σ <;> simp only [innerSquare, cornerCoord, Homeomorph.symm, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_symm_mk, side, if_true, if_false, Bool.false_eq_true,
      mem_prod, mem_Icc, zero_add] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Outside the diamond the axes are on the arcs. -/
lemma mem_cornerArc_of_axis {t : ℝ} (h : 1 ≤ |t|) :
    (t, 0) ∈ cornerArc true ∪ cornerArc false ∧ (0, t) ∈ cornerArc true ∪ cornerArc false := by
  rcases abs_cases t with ⟨e, ht⟩ | ⟨e, ht⟩ <;> rw [e] at h
  · refine ⟨Or.inl ?_, Or.inl ?_⟩ <;>
      simp only [cornerArc, mem_ofPred_eq, side, if_true, one_mul, zero_sub, sub_zero, abs_neg,
        abs_of_nonneg (zero_le_one.trans h), max_eq_left h, zero_add, add_zero]
  · refine ⟨Or.inr ?_, Or.inr ?_⟩ <;>
      simp only [cornerArc, mem_ofPred_eq, side, Bool.false_eq_true, if_false, neg_one_mul,
        zero_sub, sub_zero, abs_neg, abs_of_neg ht, max_eq_left h, zero_add, add_zero]

/-- A slot is on the arc of its corner. -/
lemma slotCoord_mem_cornerArc_iff {σ : Bool} {s : Fin 4} :
    slotCoord s ∈ cornerArc σ ↔ (σ = true ↔ s.val < 2) := by
  fin_cases s <;> cases σ <;> simp [slotCoord, cornerArc, side] <;> norm_num

/-- A slot is in the inner square. -/
lemma slotCoord_mem_innerSquare (s : Fin 4) : slotCoord s ∈ innerSquare := by
  fin_cases s <;> simp [slotCoord, innerSquare]

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-! ### The axes of the squares -/

/-- A point is in one square only, with one pair of coordinates. -/
lemma square_eq_square {c d : Fin D.numCrossings} {u w : ℝ × ℝ} (hu : u ∈ outerSquare)
    (hw : w ∈ outerSquare) (h : X.square d w = X.square c u) : d = c ∧ w = u := by
  obtain rfl : d = c := by
    by_contra hne
    exact disjoint_left.1 (X.disjoint_chart d c hne) ⟨w, hw, rfl⟩ ⟨u, hu, h.symm⟩
  exact ⟨rfl, X.injOn_chart d hw hu h⟩

/-- The closed diamond is in the outer square. -/
lemma mem_outerSquare_of_norm_le {w : ℝ × ℝ} (h : |w.1| + |w.2| ≤ 1) : w ∈ outerSquare :=
  ⟨abs_le.1 (by linarith [abs_nonneg w.2]), abs_le.1 (by linarith [abs_nonneg w.1])⟩

/-- The chart of a square is continuous. -/
lemma continuous_square (c : Fin D.numCrossings) : Continuous (X.square c) := by
  have hs : ∀ i, Continuous (L.shadow i) := fun i => (L.contDiff_shadow i).continuous
  unfold square LinkDiagram.Visits.scaledChart Link.crossingChart
  fun_prop

/-- The sign of a crossing squares to one. -/
lemma sign_mul_self (c : Fin D.numCrossings) : (D.sign c : ℝ) * D.sign c = 1 := by
  cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]

variable (D) in
/-- The coordinates of the point of a strand at a time after its visit, in units of the chart. -/
def axisPoint (x : Fin D.numCrossings × Bool) (a : ℝ) : ℝ × ℝ :=
  if x.2 then ((D.sign x.1 : ℝ) * a, 0) else (0, -a)

/-- The strands follow the axes of their square. -/
lemma shadow_axisPoint (x : Fin D.numCrossings × Bool) (k : ℤ) (a : ℝ) :
    L.shadow (X.comp x) (X.time x + k + X.radius * a) = X.square x.1 (axisPoint D x a) := by
  obtain ⟨c, b⟩ := x
  rw [add_right_comm, L.shadow_add_int]
  cases b
  · have := Link.crossingChart_snd (L := L) (p := X.strand (c, true)) (q := X.strand (c, false))
      (X.meets c) (X.radius * a)
    simpa [square, LinkDiagram.Visits.scaledChart, axisPoint] using this.symm
  · have := Link.crossingChart_fst L (X.strand (c, true)) (X.strand (c, false)) (X.radius * a)
    have e : (D.sign c : ℝ) * (X.radius * ((D.sign c : ℝ) * a)) = X.radius * a := by
      linear_combination X.radius * a * sign_mul_self (D := D) c
    simpa [square, LinkDiagram.Visits.scaledChart, axisPoint, e] using this.symm

/-- Points of the axes at distance at most `3` are in the outer square. -/
lemma axisPoint_mem {x : Fin D.numCrossings × Bool} {a : ℝ} (ha : |a| ≤ 3) :
    axisPoint D x a ∈ outerSquare := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  cases h : D.isPositive x.1 <;> unfold axisPoint <;> split_ifs <;>
    simp [outerSquare, LinkDiagram.sign, h] <;> constructor <;> linarith

/-- The length of a point of an axis. -/
lemma axisPoint_norm (x : Fin D.numCrossings × Bool) (a : ℝ) :
    |(axisPoint D x a).1| + |(axisPoint D x a).2| = |a| := by
  cases h : D.isPositive x.1 <;> unfold axisPoint <;> split_ifs <;> simp [LinkDiagram.sign, h]

/-- The slot where a strand leaves a crossing is on its axis. -/
lemma slotCoord_outSlot (x : Fin D.numCrossings × Bool) :
    slotCoord (D.outSlot x.1 x.2) = axisPoint D x 2 := by
  obtain ⟨c, b⟩ := x
  cases b <;> cases h : D.isPositive c <;>
    simp [slotCoord, axisPoint, LinkDiagram.outSlot, LinkDiagram.sign, h]

/-- The slot where a strand enters a crossing is on its axis. -/
lemma slotCoord_inSlot (x : Fin D.numCrossings × Bool) :
    slotCoord (D.inSlot x.1 x.2) = axisPoint D x (-2) := by
  obtain ⟨c, b⟩ := x
  cases b <;> cases h : D.isPositive c <;>
    simp [slotCoord, axisPoint, LinkDiagram.inSlot, LinkDiagram.sign, h]

/-- Over a square the shadow is the strands of its crossing. -/
lemma exists_axis {c : Fin D.numCrossings} {u : ℝ × ℝ} (hu : u ∈ outerSquare)
    {i : Fin L.numComponents} {t : ℝ} (h : L.shadow i t = X.square c u) :
    ∃ (b : Bool) (k : ℤ) (a : ℝ), |a| ≤ 3 ∧ X.comp (c, b) = i ∧
      t = X.time (c, b) + k + X.radius * a ∧ u = axisPoint D (c, b) a := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have hs := sign_mul_self (D := D) c
  rcases X.meets_chart c u ⟨⟨h1, h2⟩, h3, h4⟩ (i, t) h with ⟨h0, hi, k, hk⟩ | ⟨h0, hi, k, hk⟩
  · refine ⟨true, -k, (D.sign c : ℝ) * u.1, ?_, hi.symm, ?_, ?_⟩
    · rw [abs_mul]
      have : |(D.sign c : ℝ)| = 1 := by cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]
      rw [this, one_mul]
      exact abs_le.2 ⟨h1, h2⟩
    · simp only at hk
      simp only [LinkDiagram.Visits.time]
      push_cast
      linear_combination -hk
    · simp [axisPoint, ← mul_assoc, hs, Prod.ext_iff, h0]
  · refine ⟨false, -k, -u.2, ?_, hi.symm, ?_, ?_⟩
    · rw [abs_neg]
      exact abs_le.2 ⟨h3, h4⟩
    · simp only at hk
      simp only [LinkDiagram.Visits.time]
      push_cast
      linear_combination -hk
    · simp [axisPoint, Prod.ext_iff, h0]

/-- A parameter is near one visit only, in one way. -/
lemma near_unique {x y : Fin D.numCrossings × Bool} {k m : ℤ} {a a' : ℝ}
    (hc : X.comp x = X.comp y)
    (ht : X.time x + k + X.radius * a = X.time y + m + X.radius * a')
    (ha : |a| ≤ 3) (ha' : |a'| ≤ 3) : x = y ∧ k = m ∧ a = a' := by
  have hp : X.square x.1 (axisPoint D x a) = X.square y.1 (axisPoint D y a') := by
    rw [← X.shadow_axisPoint x k, ← X.shadow_axisPoint y m, hc, ht]
  obtain ⟨c, b⟩ := x
  obtain ⟨d, b'⟩ := y
  obtain ⟨rfl, he⟩ := X.square_eq_square (axisPoint_mem ha') (axisPoint_mem ha) hp
  rcases eq_or_ne b b' with rfl | hb
  · have haa : a = a' := by
      have hs : (D.sign c : ℝ) ≠ 0 := fun h0 => by simpa [h0] using sign_mul_self (D := D) c
      cases b <;> simpa [axisPoint, hs] using he
    subst haa
    exact ⟨rfl, (X.eq_of_time_eq rfl (show X.time (c, b) + (k : ℝ) = X.time (c, b) + (m : ℝ) by
      linarith)).2, rfl⟩
  · have h0 : a = 0 ∧ a' = 0 := by
      have hs : (D.sign c : ℝ) ≠ 0 := fun h0 => by simpa [h0] using sign_mul_self (D := D) c
      cases b <;> cases b' <;>
        simp_all [axisPoint, Prod.ext_iff, eq_comm]
    rw [h0.1, h0.2, mul_zero, add_zero, add_zero] at ht
    exact absurd (X.eq_of_time_eq hc ht).1 (by simp [hb])

/-- An edge is longer than two windows. -/
lemma six_radius_lt_edgeLength (x : Fin D.numCrossings × Bool) :
    6 * X.radius < X.edgeLength x := by
  obtain ⟨hpos, -, ⟨j, hj⟩, -⟩ := X.edgeLength_spec x
  have hr := X.radius_pos
  by_contra h
  set a := X.edgeLength x / (2 * X.radius) with ha
  have hra : X.radius * a = X.edgeLength x / 2 := by rw [ha]; field_simp
  have ha3 : |a| ≤ 3 := by
    rw [abs_of_nonneg (by positivity), ha, div_le_iff₀ (by positivity)]
    linarith
  have := (X.near_unique (x := x) (y := X.nextVisit x) (k := 0) (m := j) (a := a) (a' := -a)
    (X.comp_nextVisit x).symm (by push_cast; linear_combination hj + 2 * hra) ha3
    (by rwa [abs_neg])).2.2
  have : a = 0 := by linarith
  rw [this, mul_zero] at hra
  linarith

/-- An edge meets a square only in its two windows. -/
lemma edge_cases {x : Fin D.numCrossings × Bool} {k : ℤ} {u : ℝ}
    (hu : u ∈ Icc (X.time x + k) (X.time x + k + X.edgeLength x)) {c : Fin D.numCrossings}
    {v : ℝ × ℝ} (hv : v ∈ outerSquare) (h : L.shadow (X.comp x) u = X.square c v) :
    (∃ a ∈ Icc (0 : ℝ) 3, u = X.time x + k + X.radius * a ∧ c = x.1 ∧ v = axisPoint D x a) ∨
      ∃ a ∈ Icc (0 : ℝ) 3, u = X.time x + k + X.edgeLength x - X.radius * a ∧
        c = (X.nextVisit x).1 ∧ v = axisPoint D (X.nextVisit x) (-a) := by
  obtain ⟨hpos, -, ⟨j, hj⟩, -⟩ := X.edgeLength_spec x
  have hr := X.radius_pos
  obtain ⟨b, m, a, ha, hc, hu', hv'⟩ := X.exists_axis hv h
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hT : X.time (c, b) + m ≤ X.time x + k ∨
      X.time x + k + X.edgeLength x ≤ X.time (c, b) + m := by
    by_contra hne
    rw [not_or, not_le, not_le] at hne
    exact X.not_isDoublePoint_edge x hne (hc ▸ X.isDoublePoint_time (c, b) m)
  rcases hT with hT | hT
  · refine Or.inl ⟨(u - (X.time x + k)) / X.radius, ⟨div_nonneg (by linarith [hu.1]) hr.le, ?_⟩,
      by field_simp; ring, ?_⟩
    · rw [div_le_iff₀ hr]; nlinarith
    set a' := (u - (X.time x + k)) / X.radius with ha'
    have hra : X.radius * a' = u - (X.time x + k) := by rw [ha']; field_simp
    obtain ⟨e, -, rfl⟩ := X.near_unique (x := (c, b)) (y := x) (k := m) (m := k) (a := a) (a' := a')
      hc (by linarith) ha (abs_le.2 ⟨by nlinarith [hu.1], by nlinarith⟩)
    exact ⟨congrArg Prod.fst e, e ▸ hv'⟩
  · refine Or.inr ⟨(X.time x + k + X.edgeLength x - u) / X.radius,
      ⟨div_nonneg (by linarith [hu.2]) hr.le, ?_⟩, by field_simp; ring, ?_⟩
    · rw [div_le_iff₀ hr]; nlinarith
    set a' := (X.time x + k + X.edgeLength x - u) / X.radius with ha'
    have hra : X.radius * a' = X.time x + k + X.edgeLength x - u := by rw [ha']; field_simp
    obtain ⟨e, -, rfl⟩ := X.near_unique (x := (c, b)) (y := X.nextVisit x) (k := m) (m := k + j)
      (a := a) (a' := -a') (hc.trans (X.comp_nextVisit x).symm)
      (by push_cast; linarith) ha (by rw [abs_neg]; exact abs_le.2 ⟨by nlinarith [hu.2],
          by nlinarith⟩)
    exact ⟨congrArg Prod.fst e, e ▸ hv'⟩

/-- The shadow passes through the inside of an edge once. -/
lemma sameParam_of_shadow_eq {x : Fin D.numCrossings × Bool} {k : ℤ} {u : ℝ}
    (hu : u ∈ Ioo (X.time x + k) (X.time x + k + X.edgeLength x)) {i : Fin L.numComponents}
    {t : ℝ} (h : L.shadow i t = L.shadow (X.comp x) u) :
    i = X.comp x ∧ ∃ m : ℤ, t = u + m := by
  by_contra hne
  refine X.not_isDoublePoint_edge x hu ⟨(i, Int.fract t), ⟨Int.fract_nonneg t,
    Int.fract_lt_one t⟩, fun ⟨hi, m, hm⟩ => hne ⟨hi, ⌊t⌋ - m, ?_⟩, ?_⟩
  · simp only [Int.fract] at hm
    push_cast
    linarith
  · simp only [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]
    exact h

/-! ### The circles in a square -/

/-- In a square the circles are the two arcs of the corners. -/
theorem square_mem_stateCurves_iff (c : Fin D.numCrossings) {u : ℝ × ℝ} (hu : u ∈ outerSquare) :
    X.square c u ∈ X.stateCurves ↔ u ∈ cornerArc true ∪ cornerArc false := by
  constructor
  · rintro (⟨hs, hd⟩ | hcut)
    · obtain ⟨i, t, ht⟩ : ∃ i t, L.shadow i t = X.square c u := by simpa using hs
      obtain ⟨b, k, a, -, -, -, rfl⟩ := X.exists_axis hu ht
      have h1 : 1 ≤ |a| := by
        by_contra hlt
        exact hd (mem_iUnion.2 ⟨c, _, (axisPoint_norm (c, b) a).trans_lt (not_le.1 hlt), rfl⟩)
      have hsa : |(D.sign c : ℝ) * a| = |a| := by
        cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]
      cases b
      · simpa [axisPoint] using (mem_cornerArc_of_axis (t := -a) (by rwa [abs_neg])).2
      · simpa [axisPoint] using
          (mem_cornerArc_of_axis (t := (D.sign c : ℝ) * a) (by rwa [hsa])).1
    · obtain ⟨d, σ, w, ⟨hw, hw1⟩, he⟩ : ∃ d σ w, (w ∈ cornerArc σ ∧ |w.1| + |w.2| ≤ 1) ∧
          X.square d w = X.square c u := by simpa [cuts] using hcut
      obtain ⟨rfl, rfl⟩ := X.square_eq_square hu (mem_outerSquare_of_norm_le hw1) he
      cases σ <;> simp [hw]
  · intro h
    obtain ⟨σ, hσ⟩ : ∃ σ, u ∈ cornerArc σ := h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    rcases le_or_gt (|u.1| + |u.2|) 1 with h1 | h1
    · exact Or.inr (mem_iUnion₂.2 ⟨c, σ, u, ⟨hσ, h1⟩, rfl⟩)
    refine Or.inl ⟨?_, fun hd => ?_⟩
    · have h0 : u.1 = 0 ∨ u.2 = 0 := by
        simp only [cornerArc, mem_ofPred_eq] at hσ
        rcases max_choice |u.1 - u.2| (1 : ℝ) with e | e <;> rw [e] at hσ
        · rcases abs_cases (u.1 - u.2) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at hσ <;>
            cases σ <;> simp only [side, if_true, if_false, Bool.false_eq_true] at hσ <;>
            first | (left; linarith) | (right; linarith)
        · have hle : |u.1 - u.2| ≤ 1 := e ▸ le_max_left _ _
          obtain ⟨a1, a2⟩ := abs_le.1 hle
          exfalso
          rcases abs_cases u.1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases u.2 with ⟨e2, -⟩ | ⟨e2,
              -⟩ <;>
            rw [e1, e2] at h1 <;> cases σ <;>
            simp only [side, if_true, if_false, Bool.false_eq_true] at hσ <;> linarith
      rcases h0 with h0 | h0
      · refine mem_iUnion.2 ⟨X.comp (c, false), X.time (c, false) + (0 : ℤ) + X.radius * -u.2, ?_⟩
        rw [X.shadow_axisPoint]
        congr 1
        simp [axisPoint, Prod.ext_iff, h0]
      · refine mem_iUnion.2 ⟨X.comp (c, true),
          X.time (c, true) + (0 : ℤ) + X.radius * ((D.sign c : ℝ) * u.1), ?_⟩
        rw [X.shadow_axisPoint]
        congr 1
        simp [axisPoint, Prod.ext_iff, h0, ← mul_assoc, sign_mul_self]
    · obtain ⟨d, w, hw, he⟩ : ∃ d w, |w.1| + |w.2| < 1 ∧ X.square d w = X.square c u := by
        simpa [diamonds] using hd
      obtain ⟨rfl, rfl⟩ := X.square_eq_square hu (mem_outerSquare_of_norm_le hw.le) he
      linarith

/-! ### The pieces -/

/-- The part of an edge outside the inner squares, or the part of an arc in an inner square. -/
def piece : (Fin D.numCrossings × Bool) ⊕ (Fin D.numCrossings × Bool) → Set (ℝ × ℝ)
  | .inl x => L.shadow (X.comp x) ''
      Icc (X.time x + 2 * X.radius) (X.time x + X.edgeLength x - 2 * X.radius)
  | .inr x => X.square x.1 '' (cornerArc x.2 ∩ innerSquare)

variable (D) in
/-- A slot at an end of a piece. -/
def pieceSlot : (Fin D.numCrossings × Bool) ⊕ (Fin D.numCrossings × Bool) →
    Fin D.numCrossings × Fin 4
  | .inl x => (x.1, D.outSlot x.1 x.2)
  | .inr x => (x.1, if x.2 then 0 else 2)

/-- A piece is compact. -/
lemma isCompact_piece (P) : IsCompact (X.piece P) := by
  rcases P with x | x
  · exact isCompact_Icc.image (L.contDiff_shadow _).continuous
  · exact ((isCompact_Icc.prod isCompact_Icc).inter_left (isClosed_cornerArc _)).image
      (X.continuous_square _)

/-- A piece is connected. -/
lemma isPreconnected_piece (P) : IsPreconnected (X.piece P) := by
  rcases P with x | x
  · exact isPreconnected_Icc.image _ (L.contDiff_shadow _).continuous.continuousOn
  · simp only [piece, cornerArc_inter_innerSquare, image_image]
    exact isPreconnected_Icc.image _ (((X.continuous_square _).comp
      ((cornerCoord _).symm.continuous.comp (by fun_prop : Continuous fun p : ℝ => ((0 : ℝ), p)))
      ).continuousOn)

/-- The arc of a corner goes through its slots. -/
lemma slotPoint_mem_corner (c : Fin D.numCrossings) (σ : Bool) {s : Fin 4}
    (h : σ = true ↔ s.val < 2) : X.slotPoint (c, s) ∈ X.piece (.inr (c, σ)) :=
  mem_image_of_mem _ ⟨slotCoord_mem_cornerArc_iff.2 h, slotCoord_mem_innerSquare s⟩

/-- An edge goes through the slot where it starts. -/
lemma slotPoint_outSlot_mem (x : Fin D.numCrossings × Bool) :
    X.slotPoint (x.1, D.outSlot x.1 x.2) ∈ X.piece (.inl x) := by
  have := X.six_radius_lt_edgeLength x
  have := X.radius_pos
  refine ⟨X.time x + 2 * X.radius, ⟨le_rfl, by linarith⟩, ?_⟩
  rw [slotPoint, slotCoord_outSlot, ← X.shadow_axisPoint x 0]
  simp [mul_comm]

/-- An edge goes through the slot where it ends. -/
lemma slotPoint_edge_mem (x : Fin D.numCrossings × Bool) :
    X.slotPoint (D.edge (x.1, D.outSlot x.1 x.2)) ∈ X.piece (.inl x) := by
  obtain ⟨-, -, ⟨j, hj⟩, -⟩ := X.edgeLength_spec x
  have := X.six_radius_lt_edgeLength x
  have := X.radius_pos
  refine ⟨X.time x + X.edgeLength x - 2 * X.radius, ⟨by linarith, le_rfl⟩, ?_⟩
  rw [X.edge_outSlot, slotPoint, slotCoord_inSlot, ← X.shadow_axisPoint _ j, X.comp_nextVisit]
  congr 1
  linarith

/-- The slot of a piece is on it. -/
lemma slotPoint_pieceSlot_mem (P) : X.slotPoint (pieceSlot D P) ∈ X.piece P := by
  rcases P with x | ⟨c, σ⟩
  · exact X.slotPoint_outSlot_mem x
  · exact X.slotPoint_mem_corner c σ (by cases σ <;> simp)

/-- The slots of a corner are joined. -/
lemma stateSetoid_corner (c : Fin D.numCrossings) {σ : Bool} {s : Fin 4}
    (h : σ = true ↔ s.val < 2) :
    D.stateSetoid ∅ (c, s) (pieceSlot D (.inr (c, σ))) := by
  cases σ <;> fin_cases s <;> simp at h <;>
    first
    | exact .refl _
    | exact .rel _ _ (Or.inr (by simp [pieceSlot, UnorientedDiagram.smoothPartner]))

/-- An edge meets a corner only at one of their slots. -/
lemma rel_of_edge_corner {x : Fin D.numCrossings × Bool} {c : Fin D.numCrossings} {σ : Bool}
    {z : ℝ × ℝ} (hz : z ∈ X.piece (.inl x)) (hz' : z ∈ X.piece (.inr (c, σ))) :
    D.stateSetoid ∅ (pieceSlot D (.inl x)) (pieceSlot D (.inr (c, σ))) := by
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨v, ⟨hvσ, hv⟩, he⟩ := hz'
  have hr := X.radius_pos
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hv
  rcases X.edge_cases (x := x) (k := 0) (u := u)
      (by push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (innerSquare_subset_outerSquare ⟨⟨v1, v2⟩, v3, v4⟩) he.symm with
    ⟨a, ha, hua, rfl, hva⟩ | ⟨a, ha, hua, rfl, hva⟩
  · have h2 : 2 ≤ a := by push_cast at hua; nlinarith [hu.1]
    have : a ≤ 2 := by
      have hn := axisPoint_norm (D := D) x a
      rw [← hva, abs_of_nonneg ha.1] at hn
      have h0 : v.1 = 0 ∨ v.2 = 0 := by subst hva; unfold axisPoint; split_ifs <;> simp
      rcases h0 with h0 | h0 <;> rw [h0] at hn <;> simp at hn <;>
        linarith [abs_le.2 ⟨v1, v2⟩, abs_le.2 ⟨v3, v4⟩]
    obtain rfl : a = 2 := le_antisymm this h2
    rw [hva, ← slotCoord_outSlot] at hvσ
    exact stateSetoid_corner x.1 (slotCoord_mem_cornerArc_iff.1 hvσ)
  · have h2 : 2 ≤ a := by push_cast at hua; nlinarith [hu.2]
    have : a ≤ 2 := by
      have hn := axisPoint_norm (D := D) (X.nextVisit x) (-a)
      rw [← hva, abs_neg, abs_of_nonneg ha.1] at hn
      have h0 : v.1 = 0 ∨ v.2 = 0 := by subst hva; unfold axisPoint; split_ifs <;> simp
      rcases h0 with h0 | h0 <;> rw [h0] at hn <;> simp at hn <;>
        linarith [abs_le.2 ⟨v1, v2⟩, abs_le.2 ⟨v3, v4⟩]
    obtain rfl : a = 2 := le_antisymm this h2
    rw [hva, ← slotCoord_inSlot] at hvσ
    refine .trans _ _ _ (.rel _ _ (Or.inl ?_))
      (stateSetoid_corner _ (slotCoord_mem_cornerArc_iff.1 hvσ))
    exact X.edge_outSlot x

/-- Pieces that meet belong to one class. -/
lemma rel_of_mem_piece {P Q} {z : ℝ × ℝ} (hP : z ∈ X.piece P) (hQ : z ∈ X.piece Q) :
    D.stateSetoid ∅ (pieceSlot D P) (pieceSlot D Q) := by
  rcases P with x | ⟨c, σ⟩ <;> rcases Q with y | ⟨d, τ⟩
  · obtain ⟨u, hu, rfl⟩ := hP
    obtain ⟨w, hw, he⟩ := hQ
    have hr := X.radius_pos
    have hu' : u ∈ Ioo (X.time x + (0 : ℤ)) (X.time x + (0 : ℤ) + X.edgeLength x) := by
      push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨hi, m, hm⟩ := X.sameParam_of_shadow_eq hu' he
    have hy : X.OnEdge y (X.comp y) w :=
      ⟨rfl, 0, by push_cast; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
    have hx : X.OnEdge x (X.comp y) w :=
      ⟨hi.symm, m, by constructor <;> linarith [hu.1, hu.2]⟩
    rw [hx.unique hy]
  · exact X.rel_of_edge_corner hP hQ
  · exact (X.rel_of_edge_corner hQ hP).symm
  · obtain ⟨u, ⟨huσ, hu⟩, rfl⟩ := hP
    obtain ⟨w, ⟨hwτ, hw⟩, he⟩ := hQ
    obtain ⟨rfl, rfl⟩ := X.square_eq_square (innerSquare_subset_outerSquare hu)
      (innerSquare_subset_outerSquare hw) he
    obtain rfl : τ = σ := cornerArc_unique hwτ huσ
    exact Setoid.refl' _ _

/-- The pieces lie on the circles. -/
lemma piece_subset_stateCurves (P) : X.piece P ⊆ X.stateCurves := by
  rcases P with x | x
  · rintro _ ⟨u, hu, rfl⟩
    refine Or.inl ⟨mem_iUnion.2 ⟨_, u, rfl⟩, fun hd => ?_⟩
    obtain ⟨d, w, hw, he⟩ : ∃ d w, |w.1| + |w.2| < 1 ∧
        X.square d w = L.shadow (X.comp x) u := by
      simpa [diamonds] using hd
    have hr := X.radius_pos
    have hw' := mem_outerSquare_of_norm_le hw.le
    rcases X.edge_cases (x := x) (k := 0) (u := u)
      (by push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩) hw' he.symm with
      ⟨a, ha, hua, -, rfl⟩ | ⟨a, ha, hua, -, rfl⟩ <;>
      rw [axisPoint_norm] at hw <;> push_cast at hua <;>
      nlinarith [abs_lt.1 hw, hu.1, hu.2]
  · rintro _ ⟨u, hu, rfl⟩
    refine (X.square_mem_stateCurves_iff x.1 (innerSquare_subset_outerSquare hu.2)).2 ?_
    cases hσ : x.2 <;> simp [← hσ, hu.1]

/-- When every component has a crossing the pieces cover the circles. -/
theorem stateCurves_eq_iUnion_piece (hfree : ∀ i, ∃ x, X.comp x = i) :
    X.stateCurves = ⋃ P, X.piece P := by
  refine subset_antisymm (fun z hz => ?_) (iUnion_subset X.piece_subset_stateCurves)
  have hr := X.radius_pos
  have corner : ∀ c, ∀ v ∈ innerSquare, X.square c v ∈ X.stateCurves →
      X.square c v ∈ ⋃ P, X.piece P := fun c v hv h => by
    rcases (X.square_mem_stateCurves_iff c (innerSquare_subset_outerSquare hv)).1 h with h | h
    · exact mem_iUnion.2 ⟨.inr (c, true), v, ⟨h, hv⟩, rfl⟩
    · exact mem_iUnion.2 ⟨.inr (c, false), v, ⟨h, hv⟩, rfl⟩
  rcases hz with hz | hz
  · obtain ⟨i, t, rfl⟩ : ∃ i t, L.shadow i t = z := by simpa using hz.1
    obtain ⟨x, rfl, k, ht⟩ := X.exists_onEdge (hfree i) t
    obtain ⟨-, -, ⟨j, hj⟩, -⟩ := X.edgeLength_spec x
    have hinner : ∀ y a, |a| ≤ 2 → axisPoint D y a ∈ innerSquare := fun y a ha => by
      obtain ⟨h1, h2⟩ := abs_le.1 ha
      cases h : D.isPositive y.1 <;> unfold axisPoint <;> split_ifs <;>
        simp [innerSquare, LinkDiagram.sign, h] <;> constructor <;> linarith
    rcases le_or_gt t (X.time x + k + 2 * X.radius) with h1 | h1
    · have e : L.shadow (X.comp x) t =
          X.square x.1 (axisPoint D x ((t - (X.time x + k)) / X.radius)) := by
        rw [← X.shadow_axisPoint x k]; congr 1; field_simp; ring
      have hz' : L.shadow (X.comp x) t ∈ X.stateCurves := Or.inl hz
      rw [e] at hz' ⊢
      refine corner _ _ (hinner _ _ ?_) hz'
      rw [abs_of_nonneg (div_nonneg (by linarith [ht.1]) hr.le), div_le_iff₀ hr]
      linarith
    rcases le_or_gt (X.time x + k + X.edgeLength x - 2 * X.radius) t with h2 | h2
    · have e : L.shadow (X.comp x) t = X.square (X.nextVisit x).1 (axisPoint D (X.nextVisit x)
          ((t - (X.time (X.nextVisit x) + ((k + j : ℤ)))) / X.radius)) := by
        rw [← X.shadow_axisPoint _ (k + j), X.comp_nextVisit]; congr 1; field_simp; ring
      have hz' : L.shadow (X.comp x) t ∈ X.stateCurves := Or.inl hz
      rw [e] at hz' ⊢
      refine corner _ _ (hinner _ _ ?_) hz'
      push_cast
      rw [abs_le, le_div_iff₀ hr, div_le_iff₀ hr]
      constructor <;> linarith [ht.2]
    · refine mem_iUnion.2 ⟨.inl x, t - k, ⟨by linarith, by linarith⟩, ?_⟩
      rw [show t - (k : ℝ) = t + ((-k : ℤ) : ℝ) by push_cast; ring, L.shadow_add_int]
  · obtain ⟨c, σ, v, ⟨hv, hv1⟩, rfl⟩ : ∃ c σ v, (v ∈ cornerArc σ ∧ |v.1| + |v.2| ≤ 1) ∧
        X.square c v = z := by simpa [cuts] using hz
    have := abs_nonneg v.1
    have := abs_nonneg v.2
    exact mem_iUnion.2 ⟨.inr (c, σ), v,
      ⟨hv, abs_le.1 (by linarith), abs_le.1 (by linarith)⟩, rfl⟩

/-! ### The circles through the slots -/

/-- The point of a slot is on the circles. -/
lemma slotPoint_mem_stateCurves (x : Fin D.numCrossings × Fin 4) :
    X.slotPoint x ∈ X.stateCurves :=
  X.piece_subset_stateCurves _
    (X.slotPoint_mem_corner x.1 (decide (x.2.val < 2)) (by simp))

/-- Slots of one class have one circle. -/
theorem stateCircle_eq_of_rel {x y : Fin D.numCrossings × Fin 4} (h : D.stateSetoid ∅ x y) :
    X.stateCircle x = X.stateCircle y := by
  have key : ∀ {P} {a b}, X.slotPoint a ∈ X.piece P → X.slotPoint b ∈ X.piece P →
      X.stateCircle a = X.stateCircle b := fun {P a b} ha hb =>
    connectedComponentIn_eq ((X.isPreconnected_piece P).subset_connectedComponentIn ha
      (X.piece_subset_stateCurves P) hb)
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · rcases D.exists_slot_eq a with ⟨c, hc⟩ | ⟨c, hc⟩
      · rw [hc]
        exact key (X.slotPoint_outSlot_mem (a.1, c)) (X.slotPoint_edge_mem (a.1, c))
      · rcases D.exists_slot_eq (D.edge a) with ⟨c', hc'⟩ | ⟨c', hc'⟩
        · have ha := X.slotPoint_edge_mem ((D.edge a).1, c')
          simp only [← hc', D.edge_edge] at ha
          have hb := X.slotPoint_outSlot_mem ((D.edge a).1, c')
          simp only [← hc'] at hb
          exact key ha hb
        · have h := D.isOutgoing_edge a
          rw [hc', D.isOutgoing_inSlot, hc, D.isOutgoing_inSlot] at h
          simp at h
    · obtain ⟨c, s⟩ := a
      refine key (X.slotPoint_mem_corner c (decide (s.val < 2)) (by simp))
        (X.slotPoint_mem_corner c (decide (s.val < 2)) ?_)
      fin_cases s <;> simp
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- When every component has a crossing the circle of a slot is the union of its pieces. -/
theorem stateCircle_eq_biUnion (hfree : ∀ i, ∃ x, X.comp x = i)
    (x : Fin D.numCrossings × Fin 4) :
    X.stateCircle x = ⋃ P ∈ {P | D.stateSetoid ∅ x (pieceSlot D P)}, X.piece P := by
  set A := ⋃ P ∈ {P | D.stateSetoid ∅ x (pieceSlot D P)}, X.piece P
  set B := ⋃ P ∈ {P | ¬ D.stateSetoid ∅ x (pieceSlot D P)}, X.piece P
  have hcl : ∀ S : Set ((Fin D.numCrossings × Bool) ⊕ (Fin D.numCrossings × Bool)),
      IsClosed (⋃ P ∈ S, X.piece P) := fun S =>
    (Set.toFinite S).isClosed_biUnion fun P _ => (X.isCompact_piece P).isClosed
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro z hzA hzB
    obtain ⟨P, hP, hzP⟩ := mem_iUnion₂.1 hzA
    obtain ⟨Q, hQ, hzQ⟩ := mem_iUnion₂.1 hzB
    exact hQ (Setoid.trans' _ hP (X.rel_of_mem_piece hzP hzQ))
  have hx : X.slotPoint x ∈ A := mem_iUnion₂.2
    ⟨.inr (x.1, decide (x.2.val < 2)), stateSetoid_corner x.1 (by simp),
      X.slotPoint_mem_corner _ _ (by simp)⟩
  refine subset_antisymm ?_ (iUnion₂_subset fun P hP => ?_)
  · intro z hz
    by_contra hzA
    have hsub : X.stateCircle x ⊆ A ∪ B := fun w hw => by
      obtain ⟨P, hP⟩ := mem_iUnion.1
        ((X.stateCurves_eq_iUnion_piece hfree) ▸ connectedComponentIn_subset _ _ hw)
      by_cases hp : D.stateSetoid ∅ x (pieceSlot D P)
      · exact Or.inl (mem_iUnion₂.2 ⟨P, hp, hP⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨P, hp, hP⟩)
    obtain ⟨w, -, hw⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A B
      (hcl _) (hcl _) hsub
      ⟨_, mem_connectedComponentIn (X.slotPoint_mem_stateCurves x), hx⟩
      ⟨z, hz, (hsub hz).resolve_left hzA⟩
    exact disjoint_left.1 hAB hw.1 hw.2
  · rw [X.stateCircle_eq_of_rel (show D.stateSetoid ∅ x (pieceSlot D P) from hP)]
    exact (X.isPreconnected_piece P).subset_connectedComponentIn (X.slotPoint_pieceSlot_mem P)
      (X.piece_subset_stateCurves P)

/-- Two slots have the same circle exactly when they are in one class. -/
theorem stateCircle_eq_iff_stateSetoid (hfree : ∀ i, ∃ x,
    X.comp x = i) {x y : Fin D.numCrossings × Fin 4} :
    X.stateCircle x = X.stateCircle y ↔ D.stateSetoid ∅ x y := by
  refine ⟨fun h => ?_, X.stateCircle_eq_of_rel⟩
  have hy : X.slotPoint y ∈ X.stateCircle x :=
    h ▸ mem_connectedComponentIn (X.slotPoint_mem_stateCurves y)
  rw [X.stateCircle_eq_biUnion hfree] at hy
  obtain ⟨P, hP, hyP⟩ := mem_iUnion₂.1 hy
  exact Setoid.trans' _ hP (Setoid.trans' _
    (X.rel_of_mem_piece hyP (X.slotPoint_mem_corner y.1 (decide (y.2.val < 2)) (by simp)))
    (Setoid.symm' _ (stateSetoid_corner y.1 (by simp))))

/-- A circle lies in the curves of the state. -/
lemma stateCircle_subset_stateCurves (x : Fin D.numCrossings × Fin 4) :
    X.stateCircle x ⊆ X.stateCurves :=
  connectedComponentIn_subset _ _

/-- Different circles are disjoint. -/
lemma disjoint_stateCircle {x y : Fin D.numCrossings × Fin 4}
    (h : X.stateCircle x ≠ X.stateCircle y) : Disjoint (X.stateCircle x) (X.stateCircle y) :=
  disjoint_left.2 fun _ hx hy =>
    h ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

/-- In an open square a circle is the arcs of the corners whose slots are on it. -/
theorem square_mem_stateCircle_iff (c : Fin D.numCrossings) {u : ℝ × ℝ}
    (hu : u ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3) (x : Fin D.numCrossings × Fin 4) :
    X.square c u ∈ X.stateCircle x ↔
      u ∈ cornerArc true ∧ X.stateCircle x = X.stateCircle (c, 1) ∨
        u ∈ cornerArc false ∧ X.stateCircle x = X.stateCircle (c, 3) := by
  have hu' : u ∈ outerSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu
  have key : ∀ (σ : Bool) {s : Fin 4}, (σ = true ↔ s.val < 2) → u ∈ cornerArc σ →
      X.square c u ∈ X.stateCircle (c, s) := fun σ s hs hσ => by
    -- the stretch of the arc in the square joins the point to the slot
    have hsub : (fun p => X.square c ((cornerCoord σ).symm (0, p))) '' Icc (-3) 3 ⊆
        X.stateCurves := by
      rintro _ ⟨p, hp, rfl⟩
      have harc : (cornerCoord σ).symm (0, p) ∈ cornerArc σ :=
        (mem_cornerArc_iff σ _).2 (by simp)
      have hin : (cornerCoord σ).symm (0, p) ∈ outerSquare := by
        obtain ⟨hp1, hp2⟩ := hp
        have h1 : max |p| 1 ≤ 3 := max_le (abs_le.2 ⟨hp1, hp2⟩) (by norm_num)
        have h2 : 1 ≤ max |p| 1 := le_max_right _ _
        cases σ <;> simp only [outerSquare, cornerCoord, Homeomorph.symm,
          Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_symm_mk, side, if_true, if_false,
          Bool.false_eq_true, mem_prod, mem_Icc, zero_add] <;>
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      refine (X.square_mem_stateCurves_iff c hin).2 ?_
      cases σ <;> simp [harc]
    have hcont : Continuous fun p : ℝ => X.square c ((cornerCoord σ).symm (0, p)) :=
      (X.continuous_square c).comp ((cornerCoord σ).symm.continuous.comp (by fun_prop))
    have hmem : ∀ v ∈ cornerArc σ, v ∈ outerSquare →
        X.square c v ∈ (fun p => X.square c ((cornerCoord σ).symm (0, p))) '' Icc (-3) 3 := by
      intro v hv ⟨⟨a1, a2⟩, a3, a4⟩
      refine ⟨v.1 - v.2, ?_, congrArg _ ((cornerCoord σ).symm_apply_eq.2
        (Prod.ext ((mem_cornerArc_iff σ v).1 hv).symm rfl))⟩
      simp only [cornerArc, mem_ofPred_eq] at hv
      rcases max_choice |v.1 - v.2| (1 : ℝ) with e | e <;> rw [e] at hv
      · rcases abs_cases (v.1 - v.2) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at hv <;>
          cases σ <;> simp only [side, if_true, if_false, Bool.false_eq_true] at hv <;>
          constructor <;> linarith
      · have hle : |v.1 - v.2| ≤ 1 := e ▸ le_max_left _ _
        exact abs_le.1 (hle.trans (by norm_num))
    exact (isPreconnected_Icc.image _ hcont.continuousOn).subset_connectedComponentIn
      (hmem _ (slotCoord_mem_cornerArc_iff.2 hs)
        (innerSquare_subset_outerSquare (slotCoord_mem_innerSquare s))) hsub (hmem _ hσ hu')
  constructor
  · intro h
    have hs : X.stateCircle x = connectedComponentIn X.stateCurves (X.square c u) :=
      connectedComponentIn_eq h
    rcases (X.square_mem_stateCurves_iff c hu').1 (X.stateCircle_subset_stateCurves x h) with
      hσ | hσ
    · exact Or.inl ⟨hσ, hs.trans (connectedComponentIn_eq (key true (by decide) hσ)).symm⟩
    · exact Or.inr ⟨hσ, hs.trans (connectedComponentIn_eq (key false (by decide) hσ)).symm⟩
  · rintro (⟨hσ, hx⟩ | ⟨hσ, hx⟩)
    · exact hx ▸ key true (by decide) hσ
    · exact hx ▸ key false (by decide) hσ

/-- The circle of a slot is compact. -/
theorem isCompact_stateCircle (hfree : ∀ i, ∃ x, X.comp x = i)
    (x : Fin D.numCrossings × Fin 4) : IsCompact (X.stateCircle x) := by
  rw [X.stateCircle_eq_biUnion hfree]
  exact (Set.toFinite _).isCompact_biUnion fun P _ => X.isCompact_piece P

/-- Every point of the circles is on the circle of some slot. -/
theorem exists_mem_stateCircle (hfree : ∀ i, ∃ x, X.comp x = i) {z : ℝ × ℝ}
    (hz : z ∈ X.stateCurves) : ∃ x, z ∈ X.stateCircle x := by
  obtain ⟨P, hP⟩ := mem_iUnion.1 ((X.stateCurves_eq_iUnion_piece hfree) ▸ hz)
  refine ⟨pieceSlot D P, ?_⟩
  rw [X.stateCircle_eq_biUnion hfree]
  exact mem_iUnion₂.2 ⟨P,
      show D.stateSetoid ∅ (pieceSlot D P) (pieceSlot D P) from Setoid.refl' _ _,
    hP⟩

end Crossings

end Canon.StateSurface
