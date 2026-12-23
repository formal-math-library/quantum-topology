import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Frame

/-!
# The beta edges after a band slide

Away from the circle slid the beta edges are kept. Off the two edges at the feet of the bridge
the edges of the slid circle are those of the two feet, and at the bridge it passes from an end
of the one edge to the end on the same side of the bridge of the other.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.footDart`: the dart along the slid circle of a
  dart of a foot.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.edgeStep_false_oldDart`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.edgeStep_false_footDart`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.edgeStep_false_bridge`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (site : H.SlideSite o) {F : H.CurveFrame o}

omit [T2Space S] in
/-- The times over the points of a foot are monotone in its direction. -/
theorem slidTime_lt {b : Bool} {x y : ℝ} (hx : ∀ n : ℤ, site.width / 2 ≤ |x - n|)
    (hx01 : x ∈ Ioo (0 : ℝ) 1) (hy : ∀ n : ℤ, site.width / 2 ≤ |y - n|)
    (hy01 : y ∈ Ioo (0 : ℝ) 1) (h : x < y) :
    0 < sgn b * (site.slidTime b y - site.slidTime b x) := by
  have hx' : loopX site.width (2 * π * site.slidTime b x) = x :=
    congrArg Prod.fst (site.loop_slidTime b hx hx01)
  have hy' : loopX site.width (2 * π * site.slidTime b y) = y :=
    congrArg Prod.fst (site.loop_slidTime b hy hy01)
  rcases lt_trichotomy 0 (sgn b * (site.slidTime b y - site.slidTime b x)) with h1 | h1 | h1
  · exact h1
  · exfalso
    have he : site.slidTime b y = site.slidTime b x :=
      sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left (by cases b <;> simp))
    rw [he, hx'] at hy'
    exact h.ne hy'
  · exfalso
    have := site.loopX_lt (site.slidTime_mem_Icc b y) (site.slidTime_mem_Icc b x)
      (show 0 < sgn b * (site.slidTime b x - site.slidTime b y) by linarith)
    rw [hx', hy'] at this
    linarith

omit [T2Space S] in
/-- The time over a crossing of a foot is strictly within its half. -/
theorem slidTime_mem_half (hf : site.HasFootBands F) {b : Bool} {x : ℝ}
    (hx01 : x ∈ Ioo (0 : ℝ) 1) (hx : x ∈ F.times false (site.foot b)) :
    (∀ n : ℤ, site.width / 2 ≤ |x - n|) ∧
      site.slidTime b x ∈ bif b then Ioo 0 (1 / 2 : ℝ) else Ioo (1 / 2) 1 := by
  have h : ∀ n : ℤ, site.width / 2 ≤ |x - n| := fun n => by
    linarith [site.width_le_of_mem_alpha ((site.mem_times_foot hf b x).1 hx) n, site.width_pos]
  exact ⟨h, site.slidTime_mem_Ioo b h hx01⟩

variable (F) in
/-- Away from the circle slid the beta edges are kept. -/
theorem edgeStep_false_oldDart {d : H.Dart} (hd : (F.sideOf false d).1 ≠ site.src) :
    (site.slidFrame F).edgeStep false (site.oldDart F d) =
      site.oldDart F (F.edgeStep false d) := by
  obtain ⟨l, t, t', σ, v, hlt, hfree, h, h'⟩ := CurveFrame.joined_edgeStep (F := F) false d
  rw [h.sideOf_eq] at hd
  refine CurveFrame.edgeStep_eq ⟨l, t, t', σ, v, hlt, fun z h1 h2 hz => hfree z h1 h2 ?_,
    site.oldDart_dartAt hd h, site.oldDart_dartAt hd h'⟩
  have hzc : (site.slidFrame F).core false l z ∈ site.slidSystem.crossings := hz
  rw [site.slidFrame_core_of_ne F hd, site.crossings_slidSystem] at hzc
  refine hzc.resolve_right ?_
  rintro ⟨x, hx, he⟩
  have hx' : ∀ n : ℤ, site.width / 2 ≤ |x - n| := fun n => by
    linarith [site.width_le_of_mem_alpha (b := true) hx n, site.width_pos]
  have hs : site.map (x, 5 / 2) ∈ site.slidCircle :=
    (site.mem_slidCircle_iff_of_forall (Or.inr (Or.inl (by norm_num))) hx').2 (Or.inr rfl)
  exact Set.disjoint_left.1 (site.disjoint_slidCircle_beta (F.disjoint false) hd) hs
    (he ▸ F.core_mem_circle false l z)

/-- The dart along the slid circle of a dart of a foot. -/
def footDart (hf : site.HasFootBands F) :
    (b : Bool) → (d : H.Dart) → (F.sideOf false d).1 = site.foot b → site.slidSystem.Dart
  | true, d, hd => site.topDart hf d hd
  | false, d, _ => site.oldDart F d

theorem footDart_dartAt (hf : site.HasFootBands F) {b : Bool} {d : H.Dart}
    (hd : (F.sideOf false d).1 = site.foot b) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {σ v : Bool}
    (h : F.DartAt false (site.foot b) x σ v d) :
    (site.slidFrame F).DartAt false site.src (site.slidTime b x) (b == σ) (b == v)
      (site.footDart hf b d hd) := by
  cases b
  · simpa [footDart] using site.oldDart_dartAt_src hf hx h
  · simpa [footDart] using site.topDart_dartAt hf hd hx h

omit [T2Space S] in
theorem foot_eq_of_sideOf {b : Bool} {d : H.Dart} {i : Fin m} {x : ℝ} {σ v : Bool}
    (hd : (F.sideOf false d).1 = site.foot b) (h : F.DartAt false i x σ v d) :
    i = site.foot b := by
  rwa [h.sideOf_eq] at hd

theorem sideOf_edgeStep_foot {b : Bool} {d : H.Dart} (hd : (F.sideOf false d).1 = site.foot b) :
    (F.sideOf false (F.edgeStep false d)).1 = site.foot b := by
  rwa [CurveFrame.sideOf_edgeStep]

/-- Off the edge at the foot of the bridge the slid circle has the edges of the foot. -/
theorem edgeStep_false_footDart (hf : site.HasFootBands F) {b : Bool} {d : H.Dart}
    (hd : (F.sideOf false d).1 = site.foot b)
    (h0 : ∀ v, ¬ F.OnEdge false (site.foot b) 0 v d) :
    (site.slidFrame F).edgeStep false (site.footDart hf b d hd) =
      site.footDart hf b (F.edgeStep false d) (site.sideOf_edgeStep_foot hd) := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, h, h'⟩ := CurveFrame.joined_edgeStep (F := F) false d
  obtain rfl := site.foot_eq_of_sideOf hd h
  -- both ends within one unit interval
  have hno : ∀ n : ℤ, ¬ (0 < sgn σ * (n - t) ∧ 0 < sgn σ * (t' - n)) := fun n hn => by
    have hon : F.OnEdge false (site.foot b) n v d :=
      ⟨hfree _ hn.1 hn.2, t, σ, hn.1, fun z z1 z2 => hfree z z1 (by linarith [hn.2]), h⟩
    have := hon.add_int (-n)
    rw [Int.cast_neg, add_neg_cancel] at this
    exact h0 v this
  have ht := site.fract_mem_Ioo hf h.mem_times
  have ht' := site.fract_mem_Ioo hf h'.mem_times
  have hfl : ⌊t'⌋ = ⌊t⌋ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · refine hno ⌊t⌋ ?_
      have h1 : ((⌊t'⌋ : ℝ) + 1) ≤ ⌊t⌋ := by exact_mod_cast hlt'
      have h3 := ht.1
      have h4 := Int.lt_floor_add_one t'
      rw [Int.fract] at h3
      cases σ <;> simp at hlt ⊢ <;> constructor <;> linarith [ht.1]
    · refine hno ⌊t'⌋ ?_
      have h1 : ((⌊t⌋ : ℝ) + 1) ≤ ⌊t'⌋ := by exact_mod_cast hlt'
      have h3 := ht'.1
      have h4 := Int.lt_floor_add_one t
      rw [Int.fract] at h3
      cases σ <;> simp at hlt ⊢ <;> constructor <;> linarith [ht'.1]
  replace h := h.add_int (-⌊t⌋)
  replace h' := h'.add_int (-⌊t⌋)
  rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at h
  rw [← hfl, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at h'
  have hfree' : ∀ z, 0 < sgn σ * (z - Int.fract t) → 0 < sgn σ * (Int.fract t' - z) →
      z ∉ F.times false (site.foot b) := fun z z1 z2 hz => by
    have h2 : Int.fract t' = t' - ⌊t⌋ := by rw [← hfl, Int.self_sub_floor]
    rw [h2] at z2
    rw [← Int.self_sub_floor] at z1
    exact hfree (z + ⌊t⌋) (by linarith) (by linarith) ((F.times_add_int _).2 hz)
  have hlt' : 0 < sgn σ * (Int.fract t' - Int.fract t) := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, hfl]
    linarith
  obtain ⟨hxw, hxI⟩ := site.slidTime_mem_half hf ht h.mem_times
  obtain ⟨hxw', hxI'⟩ := site.slidTime_mem_half hf ht' h'.mem_times
  have hmono : ∀ {x y : ℝ}, (∀ n : ℤ, site.width / 2 ≤ |x - n|) → x ∈ Ioo (0 : ℝ) 1 →
      (∀ n : ℤ, site.width / 2 ≤ |y - n|) → y ∈ Ioo (0 : ℝ) 1 → 0 < sgn σ * (y - x) →
      0 < sgn (b == σ) * (site.slidTime b y - site.slidTime b x) := fun {x y} a1 a2 a3 a4 a5 => by
    cases σ <;> simp only [sgn_true, sgn_false] at a5
    · have := site.slidTime_lt (b := b) a3 a4 a1 a2 (by linarith)
      cases b <;> simp at this ⊢ <;> linarith
    · have := site.slidTime_lt (b := b) a1 a2 a3 a4 (by linarith)
      cases b <;> simp at this ⊢ <;> linarith
  refine CurveFrame.edgeStep_eq ⟨site.src, _, _, b == σ, b == v,
    hmono hxw ht hxw' ht' hlt', fun z z1 z2 hz => ?_,
    site.footDart_dartAt hf hd ht h, by
      have := site.footDart_dartAt hf (site.sideOf_edgeStep_foot hd) ht' h'
      rwa [show (!(b == σ)) = (b == !σ) by cases b <;> cases σ <;> rfl]⟩
  obtain ⟨b', y, n, hy, hyt, rfl⟩ := site.slidTime_times_cases hf hz
  obtain ⟨hyw, hyI⟩ := site.slidTime_mem_half hf hy hyt
  have hrange : site.slidTime b' y + n ∈ bif b then Ioo 0 (1 / 2 : ℝ) else Ioo (1 / 2) 1 := by
    cases b <;> cases σ <;> simp only [cond_true, cond_false, mem_Ioo] at hxI hxI' ⊢ <;>
      simp at z1 z2 <;> constructor <;> linarith [hxI.1, hxI.2, hxI'.1, hxI'.2]
  have hn : n = 0 := by
    refine int_eq_zero_of_abs_lt (abs_lt.2 ⟨?_, ?_⟩) <;>
      cases b <;> cases b' <;> simp only [cond_true, cond_false, mem_Ioo] at hrange hyI <;>
      linarith [hrange.1, hrange.2, hyI.1, hyI.2]
  subst hn
  rw [Int.cast_zero, add_zero] at hrange z1 z2
  obtain rfl : b' = b := by
    cases b <;> cases b' <;> simp only [cond_true, cond_false, mem_Ioo] at hrange hyI <;>
      first | rfl | (exfalso; linarith [hrange.1, hrange.2, hyI.1, hyI.2])
  refine hfree' y ?_ ?_ hyt
  · by_contra! hle
    rcases hle.lt_or_eq with hl | hl
    · have := hmono hyw hy hxw ht (show 0 < sgn σ * (Int.fract t - y) by linarith)
      linarith
    · rw [sub_eq_zero.1 ((mul_eq_zero.1 hl).resolve_left (by cases σ <;> simp))] at z1
      simp at z1
  · by_contra! hle
    rcases hle.lt_or_eq with hl | hl
    · have := hmono hxw' ht' hyw hy (show 0 < sgn σ * (y - Int.fract t') by linarith)
      linarith
    · rw [← sub_eq_zero.1 ((mul_eq_zero.1 hl).resolve_left (by cases σ <;> simp))] at z2
      simp at z2

omit [T2Space S] in
/-- An end of the edge at the foot of the bridge, named in the unit interval. -/
theorem exists_dartAt_of_onEdge_zero (hf : site.HasFootBands F) {b : Bool} {d : H.Dart}
    {v : Bool} (h : F.OnEdge false (site.foot b) 0 v d) :
    ∃ (x : ℝ) (σ : Bool), x ∈ Ioo (0 : ℝ) 1 ∧ F.DartAt false (site.foot b) x σ v d ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, y ∈ F.times false (site.foot b) → sgn σ * y ≤ sgn σ * x := by
  obtain ⟨-, t, σ, hlt, hfree, hd⟩ := h
  have hoff := site.width_le_of_mem_alpha ((site.mem_times_foot hf b t).1 hd.mem_times)
  have h1 : sgn σ * (0 - t) ≤ 1 := by
    by_contra! hgt
    refine hfree _ ?_ ?_ ((F.times_add_int (if σ then 1 else -1)).2 hd.mem_times) <;>
      cases σ <;> simp at hgt ⊢ <;> linarith
  have hne : ∀ n : ℤ, t ≠ n := fun n e => by
    have := hoff n
    rw [e, sub_self, abs_zero] at this
    linarith [site.width_pos]
  have hne1 := hne 1
  have hne2 := hne (-1)
  push_cast at hne1 hne2
  refine ⟨t + ((if σ then 1 else 0 : ℤ) : ℝ), σ, ?_, hd.add_int _, fun y hy hyt => ?_⟩
  · cases σ <;> simp at hlt h1 ⊢ <;> constructor <;>
      first | linarith | exact lt_of_le_of_ne (by linarith) (by first | exact hne1 |
        (intro e; exact hne2 (by linarith)))
  · by_contra! hlt'
    refine hfree (y + ((if σ then -1 else 0 : ℤ) : ℝ)) ?_ ?_ ((F.times_add_int _).2 hyt) <;>
      cases σ <;> simp at hlt' hlt ⊢ <;> linarith [hy.1, hy.2]

/-- At the bridge the slid circle goes from an end of the one edge to an end of the other. -/
theorem edgeStep_false_bridge (hf : site.HasFootBands F) {d d' : H.Dart} {v : Bool}
    (hd : F.OnEdge false site.src 0 v d) (hd' : F.OnEdge false site.over 0 (!v) d')
    (hp : d.2.val % 2 ≠ d'.2.val % 2)
    (hds' : (F.sideOf false d').1 = site.over) :
    (site.slidFrame F).edgeStep false (site.oldDart F d) = site.topDart hf d' hds' := by
  obtain ⟨x, σ, hx, h, hmax⟩ := site.exists_dartAt_of_onEdge_zero hf (b := false) hd
  obtain ⟨x', σ', hx', h', hmax'⟩ := site.exists_dartAt_of_onEdge_zero hf (b := true) hd'
  obtain rfl : σ' = σ := by
    rw [h.parity, h'.parity] at hp
    revert hp
    cases σ <;> cases σ' <;> cases v <;> simp
  have hD : (site.slidFrame F).DartAt false site.src (site.slidTime false x) (!σ') (!v)
      (site.oldDart F d) := site.oldDart_dartAt_src hf hx h
  have hD' := site.topDart_dartAt hf hds' hx' h'
  obtain ⟨hxw, hxI⟩ := site.slidTime_mem_half hf hx h.mem_times
  obtain ⟨hxw', hxI'⟩ := site.slidTime_mem_half hf hx' h'.mem_times
  simp only [cond_true, cond_false, mem_Ioo] at hxI hxI'
  have hle : ∀ (b : Bool) (x₀ : ℝ), x₀ ∈ Ioo (0 : ℝ) 1 → (∀ n : ℤ, site.width / 2 ≤ |x₀ - n|) →
      (∀ y ∈ Ioo (0 : ℝ) 1, y ∈ F.times false (site.foot b) → sgn σ' * y ≤ sgn σ' * x₀) →
      ∀ y ∈ Ioo (0 : ℝ) 1, y ∈ F.times false (site.foot b) →
        0 ≤ sgn (b == σ') * (site.slidTime b x₀ - site.slidTime b y) := by
    intro b x₀ a1 a2 a3 y hy hyt
    have hyw := (site.slidTime_mem_half hf hy hyt).1
    have hle := a3 y hy hyt
    rcases lt_trichotomy x₀ y with hl | rfl | hl
    · have := site.slidTime_lt (b := b) a2 a1 hyw hy hl
      cases σ' <;> cases b <;> simp at this hle ⊢ <;> linarith
    · simp
    · have := site.slidTime_lt (b := b) hyw hy a2 a1 hl
      cases σ' <;> cases b <;> simp at this hle ⊢ <;> linarith
  -- the time of the top end, a period later if the circle is run through its origin
  set T := site.slidTime true x' + ((if σ' then 0 else 1 : ℤ) : ℝ) with hT
  refine CurveFrame.edgeStep_eq ⟨site.src, site.slidTime false x, T, !σ', !v, ?_,
    fun z z1 z2 hz => ?_,
    hD, by rw [Bool.not_not]; exact hD'.add_int _⟩
  · cases σ' <;> simp [hT] <;> linarith
  obtain ⟨b, y, n, hy, hyt, rfl⟩ := site.slidTime_times_cases hf hz
  obtain ⟨-, hyI⟩ := site.slidTime_mem_half hf hy hyt
  have hb := hle b
  cases b <;> simp only [cond_true, cond_false, mem_Ioo] at hyI
  · have := hb x hx hxw hmax y hy hyt
    have hn : n = 0 := by
      refine int_eq_zero_of_abs_lt (abs_lt.2 ⟨?_, ?_⟩) <;>
        cases σ' <;> simp [hT] at z1 z2 <;> linarith
    subst hn
    cases σ' <;> simp [hT] at z1 z2 this <;> linarith
  · have := hb x' hx' hxw' hmax' y hy hyt
    cases σ' <;> simp [hT] at z1 z2 this
    · have hn : n = 1 := by
        have h1 : ((0 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((2 : ℤ) : ℝ) := by
          push_cast; constructor <;> linarith
        rw [Int.cast_lt, Int.cast_lt] at h1
        omega
      subst hn
      push_cast at z1 z2
      linarith
    · have hn : n = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
      subst hn
      push_cast at z1 z2
      linarith

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
