import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Model
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The two sides of the model loop

The loop and its translates cut the strip `c < y < 3` of the domain of a site into the part
outside all of them, which is connected, and the parts inside, one for each integer.

## Main definitions

* `Canon.Floer.Heegaard.Slide.closedHole`: the loops with their insides;
* `Canon.Floer.Heegaard.Slide.openHole`: the insides;
* `Canon.Floer.Heegaard.Slide.pantsInterior`: the strip outside the loops.

## Main results

* `Canon.Floer.Heegaard.Slide.continuous_loopHigh`;
* `Canon.Floer.Heegaard.Slide.isPreconnected_pantsInterior`;
* `Canon.Floer.Heegaard.Slide.isPreconnected_holeWindow`: one inside, within the domain.
-/

open Set Filter Function
open scoped Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.Slide

variable {r : ℝ}

/-- The two branches of the loop meet exactly where their sine vanishes. -/
theorem loopSine_eq_zero_iff (hr : r ≤ 1 / 8) {x : ℝ} :
    loopSine r x = 0 ↔ x ∉ Ioo (r / 4) (1 - r / 4) := by
  have ha := amplitude_pos hr
  rw [loopSine, Real.sqrt_eq_zero', sub_nonpos, one_le_sq_iff_one_le_abs, abs_div, abs_of_pos ha,
    one_le_div ha, le_abs, amplitude]
  simp only [mem_Ioo, not_and_or, not_lt]
  constructor <;> rintro (h | h) <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- The step is at least one half at nonnegative arguments. -/
theorem half_le_step {u : ℝ} (hu : 0 ≤ u) : 1 / 2 ≤ Band.step u := by
  rcases hu.eq_or_lt with rfl | hu
  exacts [step_zero.ge, (half_lt_step hu).le]

/-- The high branch of the loop stays near the upper circle. -/
theorem loopHigh_mem_Icc (hr : 0 < r) (x : ℝ) : loopHigh r x ∈ Icc (5 / 4) (5 / 2) := by
  have h1 := half_le_step (u := 2 * loopSine r (Int.fract x) / r)
    (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hr.le)
  have h2 := (step_mem_Icc (2 * loopSine r (Int.fract x) / r)).2
  constructor <;> rw [loopHigh] <;> linarith

/-- The low branch of the loop stays above the lower circle. -/
theorem loopLow_mem_Icc (hr : 0 < r) (x : ℝ) : loopLow r x ∈ Icc (0 : ℝ) (5 / 4) := by
  obtain ⟨h1, h2⟩ := loopHigh_mem_Icc hr x
  constructor <;> rw [loopLow] <;> linarith

/-- Strictly between its extreme values the two heights of the loop differ. -/
theorem loopLow_lt_loopHigh_iff (hr : 0 < r) (hr' : r ≤ 1 / 8) {x : ℝ} :
    loopLow r x < loopHigh r x ↔ Int.fract x ∈ Ioo (r / 4) (1 - r / 4) := by
  rw [loopLow, loopHigh]
  constructor
  · intro h
    by_contra hn
    rw [(loopSine_eq_zero_iff hr').2 hn, mul_zero, zero_div, step_zero] at h
    linarith
  · intro h
    have hs : 0 < loopSine r (Int.fract x) :=
      (Real.sqrt_nonneg _).lt_of_ne fun e => (loopSine_eq_zero_iff hr').1 e.symm h
    linarith [half_lt_step (u := 2 * loopSine r (Int.fract x) / r) (by positivity)]

/-- The high branch of the loop is continuous. -/
theorem continuous_loopHigh (hr' : r ≤ 1 / 8) : Continuous (loopHigh r) := by
  have h0 : ∀ x ∉ Ioo (r / 4) (1 - r / 4), loopSine r x = 0 := fun x hx =>
    (loopSine_eq_zero_iff hr').2 hx
  have hs : Continuous fun x : ℝ => loopSine r (Int.fract x) := by
    refine ContinuousOn.comp_fract'' (f := loopSine r)
      (Continuous.continuousOn (by unfold loopSine; fun_prop)) ?_
    rcases le_or_gt r 0 with hr | hr
    · simp only [loopSine]
      norm_num
      congr 1
      ring
    · rw [h0 0 fun h => by linarith [h.1], h0 1 fun h => by linarith [h.2]]
  exact continuous_const.mul
    (Band.contDiff_step.continuous.comp ((continuous_const.mul hs).div_const r))

/-- The low branch of the loop is continuous. -/
theorem continuous_loopLow (hr' : r ≤ 1 / 8) : Continuous (loopLow r) :=
  continuous_const.sub (continuous_loopHigh hr')

/-- The high branch of the loop has period one. -/
theorem loopHigh_add_int (x : ℝ) (n : ℤ) : loopHigh r (x + n) = loopHigh r x := by
  simp [loopHigh]

/-- The low branch of the loop has period one. -/
theorem loopLow_add_int (x : ℝ) (n : ℤ) : loopLow r (x + n) = loopLow r x := by
  simp [loopLow, loopHigh_add_int]

/-- The loops and their insides. -/
def closedHole (r : ℝ) : Set (ℝ × ℝ) :=
  {q | Int.fract q.1 ∈ Icc (r / 4) (1 - r / 4) ∧ loopLow r q.1 ≤ q.2 ∧ q.2 ≤ loopHigh r q.1}

/-- The insides of the loops. -/
def openHole (r : ℝ) : Set (ℝ × ℝ) := {q | loopLow r q.1 < q.2 ∧ q.2 < loopHigh r q.1}

/-- The strip `c < y < 3` outside the loops. -/
def pantsInterior (r c : ℝ) : Set (ℝ × ℝ) := {q | c < q.2 ∧ q.2 < 3} \ closedHole r

/-- The closed hole is the loops and their insides. -/
theorem mem_closedHole_iff (hr : 0 < r) (hr' : r ≤ 1 / 8) {q : ℝ × ℝ} :
    q ∈ closedHole r ↔ q ∈ openHole r ∨ ∃ (n : ℤ) (s : ℝ), loop r s = (q.1 - n, q.2) := by
  constructor
  · rintro ⟨hf, h1, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · refine Or.inr ⟨⌊q.1⌋, (exists_loop_eq_sub_int_iff hr hr' ?_).2 (Or.inl h2)⟩
        rwa [Int.self_sub_floor]
    · refine Or.inr ⟨⌊q.1⌋, (exists_loop_eq_sub_int_iff hr hr' ?_).2 (Or.inr h1.symm)⟩
      rwa [Int.self_sub_floor]
  · rintro (⟨h1, h2⟩ | ⟨n, s, hs⟩)
    · exact ⟨Ioo_subset_Icc_self ((loopLow_lt_loopHigh_iff hr hr').1 (h1.trans h2)), h1.le, h2.le⟩
    · have hm : q.1 - n ∈ Icc (r / 4) (1 - r / 4) := by
        have h := loopX_mem_Icc hr' s
        rwa [show loopX r s = q.1 - n from congrArg Prod.fst hs] at h
      have hf : Int.fract q.1 = q.1 - n :=
        Int.fract_eq_iff.2 ⟨by linarith [hm.1], by linarith [hm.2], n, by ring⟩
      have h3 := (loopHigh_mem_Icc hr q.1).1
      have h4 := (loopLow_mem_Icc hr q.1).2
      rcases (exists_loop_eq_sub_int_iff hr hr' hm).1 ⟨s, hs⟩ with h | h <;>
        exact ⟨hf.symm ▸ hm, by linarith, by linarith⟩

/-- The closed hole is closed. -/
theorem isClosed_closedHole (hr : 0 < r) (hr' : r ≤ 1 / 8) : IsClosed (closedHole r) := by
  have h : closedHole r = (⋃ n : ℤ, Prod.fst ⁻¹' Icc (n + r / 4) (n + 1 - r / 4)) ∩
      {q | loopLow r q.1 ≤ q.2 ∧ q.2 ≤ loopHigh r q.1} := by
    ext q
    simp only [closedHole, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage, mem_Icc]
    refine and_congr_left fun _ => ⟨fun h => ⟨⌊q.1⌋, ?_, ?_⟩, fun ⟨n, h1, h2⟩ => ?_⟩
    · linarith [h.1, Int.self_sub_floor q.1]
    · linarith [h.2, Int.self_sub_floor q.1]
    · rw [Int.fract_eq_iff.2 (⟨by linarith, by linarith, n, by ring⟩ :
        0 ≤ q.1 - n ∧ q.1 - n < 1 ∧ ∃ z : ℤ, q.1 - (q.1 - n) = z)]
      constructor <;> linarith
  rw [h]
  refine IsClosed.inter ?_ ?_
  · have hl : LocallyFinite fun n : ℤ => (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc ((n : ℝ) + r / 4)
        (n + 1 - r / 4) := by
      refine LocallyFinite.preimage_continuous (fun x => ⟨Ioo (x - 1) (x + 1),
        Ioo_mem_nhds (by linarith) (by linarith), (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset ?_⟩)
        continuous_fst
      rintro n ⟨y, ⟨h1, h2⟩, h3, h4⟩
      have h5 := Int.floor_le x
      have h6 := Int.lt_floor_add_one x
      constructor <;> rify <;> linarith
    exact hl.isClosed_iUnion fun n => isClosed_Icc.preimage continuous_fst
  · exact (isClosed_le ((continuous_loopLow hr').comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd ((continuous_loopHigh hr').comp continuous_fst))

/-- The interior of the pants is open. -/
theorem isOpen_pantsInterior (hr : 0 < r) (hr' : r ≤ 1 / 8) (c : ℝ) :
    IsOpen (pantsInterior r c) :=
  ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)).sdiff (isClosed_closedHole hr hr')

/-- Outside the loops the strip reaches the middle heights only on the bridges. -/
theorem pantsInterior_subset (hr : 0 < r) (hr' : r ≤ 1 / 8) (c : ℝ) :
    pantsInterior r c ⊆ bridgeDomain r := by
  rintro q ⟨-, hq⟩
  by_cases h1 : q.2 < 1
  · exact Or.inl h1
  by_cases h2 : 2 < q.2
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  by_contra hn
  simp only [not_exists, not_lt] at hn
  obtain ⟨hh, hl⟩ := loopHigh_eq_of_forall hr hr' fun n => (by linarith [hn n] : r / 2 ≤ |q.1 - n|)
  refine hq ⟨?_, by rw [hl]; linarith, by rw [hh]; linarith⟩
  have h3 := hn ⌊q.1⌋
  have h4 := hn (⌊q.1⌋ + 1)
  rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)] at h3
  push_cast at h4
  rw [← sub_sub, Int.self_sub_floor, abs_sub_comm,
    abs_of_pos (sub_pos.2 (Int.fract_lt_one _))] at h4
  constructor <;> linarith

/-- The strip outside the loops is connected. -/
theorem isPreconnected_pantsInterior (hr : 0 < r) (hr' : r ≤ 1 / 8) {c : ℝ} (hc : c < 0) :
    IsPreconnected (pantsInterior r c) := by
  set lo : Set (ℝ × ℝ) := univ ×ˢ {c / 2}
  set hi : Set (ℝ × ℝ) := univ ×ˢ {11 / 4}
  set post : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Icc (c / 2) (11 / 4)
  set spine := lo ∪ post ∪ hi with hspine
  have hzero : Int.fract (0 : ℝ) ∉ Icc (r / 4) (1 - r / 4) := by
    rw [Int.fract_zero]; exact fun h => by linarith [h.1]
  have hsp : spine ⊆ pantsInterior r c := by
    rintro ⟨x, y⟩ ((⟨-, h : y = c / 2⟩ | ⟨h : x = 0, h'⟩) | ⟨-, h : y = 11 / 4⟩)
    · exact ⟨⟨by show c < y; linarith, by show y < 3; linarith⟩,
        fun ⟨_, h1, _⟩ => by linarith [(loopLow_mem_Icc hr x).1, show loopLow r x ≤ y from h1]⟩
    · exact ⟨⟨by show c < y; linarith [h'.1], by show y < 3; linarith [h'.2]⟩,
        fun h1 => hzero (h ▸ h1.1)⟩
    · exact ⟨⟨by show c < y; linarith, by show y < 3; linarith⟩,
        fun ⟨_, _, h1⟩ => by linarith [(loopHigh_mem_Icc hr x).2, show y ≤ loopHigh r x from h1]⟩
  have hspc : IsPreconnected spine := by
    refine IsPreconnected.union (0, (11 / 4 : ℝ)) (Or.inr ⟨rfl, by constructor <;> linarith⟩)
      ⟨trivial, rfl⟩ ?_ (isPreconnected_univ.prod isPreconnected_singleton)
    exact IsPreconnected.union (0, c / 2) ⟨trivial, rfl⟩ ⟨rfl, by constructor <;> linarith⟩
      (isPreconnected_univ.prod isPreconnected_singleton)
      (isPreconnected_singleton.prod isPreconnected_Icc)
  refine isPreconnected_of_forall (0, c / 2) fun q hq => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  obtain ⟨e, he, hseg⟩ : ∃ e, (q.1, e) ∈ spine ∧
      ({q.1} : Set ℝ) ×ˢ uIcc q.2 e ⊆ pantsInterior r c := by
    by_cases hlow : q.2 < loopLow r q.1 ∨ Int.fract q.1 ∉ Icc (r / 4) (1 - r / 4)
    · refine ⟨c / 2, Or.inl (Or.inl ⟨trivial, rfl⟩), ?_⟩
      rintro ⟨x, y⟩ ⟨rfl : x = q.1, hy⟩
      obtain ⟨h4, h5⟩ := hy
      refine ⟨⟨lt_of_lt_of_le (lt_min h1 (by linarith)) h4,
        lt_of_le_of_lt h5 (max_lt h2 (by linarith))⟩, fun h6 => ?_⟩
      rcases hlow with hlow | hlow
      · exact (not_lt.2 h6.2.1) (lt_of_le_of_lt h5
          (max_lt hlow (by linarith [(loopLow_mem_Icc hr q.1).1])))
      · exact hlow h6.1
    · simp only [not_or, not_not, not_lt] at hlow
      have hh : loopHigh r q.1 < q.2 := by
        by_contra! h
        exact h3 ⟨hlow.2, hlow.1, h⟩
      refine ⟨11 / 4, Or.inr ⟨trivial, rfl⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨rfl : x = q.1, hy⟩
      obtain ⟨h4, h5⟩ := hy
      refine ⟨⟨lt_of_lt_of_le (lt_min h1 (by linarith)) h4,
        lt_of_le_of_lt h5 (max_lt h2 (by norm_num))⟩, fun h6 => ?_⟩
      exact (not_le.2 (lt_of_lt_of_le (lt_min hh
        (by linarith [(loopHigh_mem_Icc hr q.1).2])) h4)) h6.2.2
  exact ⟨{q.1} ×ˢ uIcc q.2 e ∪ spine, union_subset hseg hsp,
    Or.inr (Or.inl (Or.inl ⟨trivial, rfl⟩)), Or.inl ⟨rfl, left_mem_uIcc⟩,
    IsPreconnected.union (q.1, e) ⟨rfl, right_mem_uIcc⟩ he
      (isPreconnected_singleton.prod isPreconnected_uIcc) hspc⟩

/-- The inside of one loop, within the domain of a site. -/
def holeWindow (r : ℝ) : Set (ℝ × ℝ) :=
  openHole r ∩ bridgeDomain r ∩ {q | 0 < q.1 ∧ q.1 < 1}

/-- Each point of a hole is brought into the window by an integer. -/
theorem exists_int_sub_mem_holeWindow (hr : 0 < r) (hr' : r ≤ 1 / 8) {q : ℝ × ℝ}
    (hq : q ∈ openHole r ∩ bridgeDomain r) :
    ∃ n : ℤ, (q.1 - n, q.2) ∈ holeWindow r := by
  obtain ⟨hf1, hf2⟩ := (loopLow_lt_loopHigh_iff hr hr').1 (hq.1.1.trans hq.1.2)
  have he : q.1 = Int.fract q.1 + (⌊q.1⌋ : ℤ) := (Int.fract_add_floor q.1).symm
  refine ⟨⌊q.1⌋, ⟨?_, ?_⟩, ?_⟩
  · have h := hq.1
    simp only [openHole, mem_ofPred_eq] at h ⊢
    rwa [Int.self_sub_floor, ← loopLow_add_int _ ⌊q.1⌋, ← loopHigh_add_int _ ⌊q.1⌋, ← he]
  · rw [Int.self_sub_floor, ← add_int_mem_bridgeDomain ⌊q.1⌋, ← he]
    exact hq.2
  · simp only [mem_ofPred_eq, Int.self_sub_floor]
    constructor <;> linarith

/-- The inside of one loop within the domain is connected. -/
theorem isPreconnected_holeWindow (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    IsPreconnected (holeWindow r) := by
  have hfr : ∀ {x : ℝ}, 0 < x → x < 1 → Int.fract x = x := fun h0 h1 =>
    Int.fract_eq_self.2 ⟨h0.le, h1⟩
  have hflat : ∀ {x : ℝ}, r / 2 ≤ x → x ≤ 1 - r / 2 → loopHigh r x = 5 / 2 ∧ loopLow r x = 0 :=
    fun {x} h0 h1 => loopHigh_eq_of_forall hr hr' fun n => by
      rcases le_or_gt n 0 with hn | hn
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        rw [abs_of_nonneg] <;> linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [abs_sub_comm, abs_of_nonneg] <;> linarith
  have hmid : ∀ {x : ℝ}, r / 4 < x → x < 1 - r / 4 → ((x, 5 / 4) : ℝ × ℝ) ∈ openHole r := by
    intro x h0 h1
    have h := (loopLow_lt_loopHigh_iff hr hr' (x := x)).2
      (by rw [hfr (by linarith) (by linarith)]; exact ⟨h0, h1⟩)
    constructor <;> simp only [loopLow] at h ⊢ <;> linarith
  set a := 3 * r / 4 with ha
  set post : ℝ → Set (ℝ × ℝ) := fun x => {x} ×ˢ Icc (1 / 2) (9 / 4)
  set bottom : Set (ℝ × ℝ) := Icc (r / 2) (1 - r / 2) ×ˢ {1 / 2}
  set top : Set (ℝ × ℝ) := Icc (r / 2) (1 - r / 2) ×ˢ {9 / 4}
  set spine := post a ∪ bottom ∪ post (1 - a) ∪ top with hspine
  have hpost : ∀ x, x = a ∨ x = 1 - a → post x ⊆ holeWindow r := by
    rintro u hxa ⟨x, y⟩ ⟨rfl : x = u, hy⟩
    have h0 : r / 2 ≤ x ∧ x ≤ 1 - r / 2 := by
      rcases hxa with h | h <;> constructor <;> linarith
    obtain ⟨hh, hl⟩ := hflat h0.1 h0.2
    refine ⟨⟨⟨by rw [hl]; linarith [hy.1], by rw [hh]; linarith [hy.2]⟩, Or.inr (Or.inr ?_)⟩,
      by show 0 < x; linarith, by show x < 1; linarith⟩
    rcases hxa with rfl | rfl
    · exact ⟨0, by rw [Int.cast_zero, sub_zero, abs_lt]; constructor <;> linarith⟩
    · exact ⟨1, by rw [Int.cast_one, abs_lt]; constructor <;> linarith⟩
  have hsp : spine ⊆ holeWindow r := by
    refine union_subset (union_subset (union_subset (hpost a (Or.inl rfl)) ?_)
      (hpost (1 - a) (Or.inr rfl))) ?_ <;> rintro ⟨x, y⟩ ⟨h, rfl : y = _⟩ <;>
      obtain ⟨hh, hl⟩ := hflat h.1 h.2 <;>
      refine ⟨⟨⟨by rw [hl]; norm_num, by rw [hh]; norm_num⟩, ?_⟩,
        by show 0 < x; linarith [h.1], by show x < 1; linarith [h.2]⟩
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by norm_num))
  have hspc : IsPreconnected spine := by
    refine IsPreconnected.union (a, (9 / 4 : ℝ)) (Or.inl (Or.inl ⟨rfl, by norm_num⟩))
      ⟨⟨by linarith, by linarith⟩, rfl⟩ ?_ (isPreconnected_Icc.prod isPreconnected_singleton)
    refine IsPreconnected.union (1 - a, (1 / 2 : ℝ)) (Or.inr ⟨⟨by linarith, by linarith⟩, rfl⟩)
      ⟨rfl, by norm_num⟩ ?_ (isPreconnected_singleton.prod isPreconnected_Icc)
    exact IsPreconnected.union (a, (1 / 2 : ℝ)) ⟨rfl, by norm_num⟩ ⟨⟨by linarith, by linarith⟩, rfl⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_singleton)
  refine isPreconnected_of_forall (a, 1 / 2) fun q hq => ?_
  obtain ⟨⟨⟨h1, h2⟩, hd⟩, h3, h4⟩ := hq
  obtain ⟨hx0, hx1⟩ : r / 4 < q.1 ∧ q.1 < 1 - r / 4 := by
    simpa [hfr h3 h4] using (loopLow_lt_loopHigh_iff hr hr').1 (h1.trans h2)
  have hl0 := (loopLow_mem_Icc hr q.1).1
  have hh2 := (loopHigh_mem_Icc hr q.1).2
  -- a vertical segment from `q`, and where it is short of the spine a horizontal one
  obtain ⟨p, hp, T, hT, hpT, hqT, hTc⟩ : ∃ p ∈ spine, ∃ T, T ⊆ holeWindow r ∧ p ∈ T ∧ q ∈ T ∧
      IsPreconnected T := by
    have vseg : ∀ e, loopLow r q.1 < e → e < loopHigh r q.1 →
        (∀ y ∈ uIcc q.2 e, (q.1, y) ∈ bridgeDomain r) →
        ({q.1} : Set ℝ) ×ˢ uIcc q.2 e ⊆ holeWindow r := by
      rintro e he he' hdom ⟨x, y⟩ ⟨rfl : x = q.1, hy⟩
      exact ⟨⟨⟨lt_of_lt_of_le (lt_min h1 he) hy.1, lt_of_le_of_lt hy.2 (max_lt h2 he')⟩,
        hdom y hy⟩, h3, h4⟩
    by_cases hin : r / 2 ≤ q.1 ∧ q.1 ≤ 1 - r / 2
    · obtain ⟨hh, hl⟩ := hflat hin.1 hin.2
      by_cases hlow : q.2 ≤ 5 / 4
      · refine ⟨(q.1, 1 / 2), Or.inl (Or.inl (Or.inr ⟨hin, rfl⟩)), {q.1} ×ˢ uIcc q.2 (1 / 2),
          vseg _ (by rw [hl]; norm_num) (by rw [hh]; norm_num) fun y hy => ?_,
          ⟨rfl, right_mem_uIcc⟩, ⟨rfl, left_mem_uIcc⟩,
          isPreconnected_singleton.prod isPreconnected_uIcc⟩
        rcases hd with hd | hd | hd
        · exact Or.inl (lt_of_le_of_lt hy.2 (max_lt hd (by norm_num)))
        · linarith [show (2 : ℝ) < q.2 from hd]
        · exact Or.inr (Or.inr hd)
      · refine ⟨(q.1, 9 / 4), Or.inr ⟨hin, rfl⟩, {q.1} ×ˢ uIcc q.2 (9 / 4),
          vseg _ (by rw [hl]; norm_num) (by rw [hh]; norm_num) fun y hy => ?_,
          ⟨rfl, right_mem_uIcc⟩, ⟨rfl, left_mem_uIcc⟩,
          isPreconnected_singleton.prod isPreconnected_uIcc⟩
        rcases hd with hd | hd | hd
        · linarith [show q.2 < 1 from hd]
        · exact Or.inr (Or.inl (lt_of_lt_of_le (lt_min hd (by norm_num)) hy.1))
        · exact Or.inr (Or.inr hd)
    · obtain ⟨b, hb, hb0, hb1, n, hn⟩ : ∃ b : ℝ, (b = a ∨ b = 1 - a) ∧
          r / 4 < min q.1 b ∧ max q.1 b < 1 - r / 4 ∧ ∃ n : ℤ, ∀ x ∈ uIcc q.1 b, |x - n| < r := by
        rcases not_and_or.1 hin with h | h <;> simp only [not_le] at h
        · refine ⟨a, Or.inl rfl, lt_min hx0 (by linarith), max_lt hx1 (by linarith), 0,
            fun x hx => ?_⟩
          rw [uIcc_of_le (by linarith)] at hx
          rw [Int.cast_zero, sub_zero, abs_lt]
          constructor <;> linarith [hx.1, hx.2]
        · refine ⟨1 - a, Or.inr rfl, lt_min hx0 (by linarith), max_lt hx1 (by linarith), 1,
            fun x hx => ?_⟩
          rw [uIcc_of_ge (by linarith)] at hx
          rw [Int.cast_one, abs_lt]
          constructor <;> linarith [hx.1, hx.2]
      obtain ⟨hm1, hm2⟩ := hmid hx0 hx1
      refine ⟨(b, 5 / 4), ?_, {q.1} ×ˢ uIcc q.2 (5 / 4) ∪ uIcc q.1 b ×ˢ {5 / 4},
        union_subset (vseg _ hm1 hm2 fun y _ => Or.inr (Or.inr ⟨n, hn _ left_mem_uIcc⟩)) ?_,
        Or.inr ⟨right_mem_uIcc, rfl⟩, Or.inl ⟨rfl, left_mem_uIcc⟩,
        IsPreconnected.union (q.1, (5 / 4 : ℝ)) ⟨rfl, right_mem_uIcc⟩ ⟨left_mem_uIcc, rfl⟩
          (isPreconnected_singleton.prod isPreconnected_uIcc)
          (isPreconnected_uIcc.prod isPreconnected_singleton)⟩
      · rcases hb with rfl | rfl
        · exact Or.inl (Or.inl (Or.inl ⟨rfl, by norm_num⟩))
        · exact Or.inl (Or.inr ⟨rfl, by norm_num⟩)
      · rintro ⟨x, y⟩ ⟨hx, rfl : y = 5 / 4⟩
        have := lt_of_lt_of_le hb0 hx.1
        have := lt_of_le_of_lt hx.2 hb1
        exact ⟨⟨hmid (by assumption) (by assumption), Or.inr (Or.inr ⟨n, hn x hx⟩)⟩,
          by show 0 < x; linarith, by show x < 1; linarith⟩
  exact ⟨T ∪ spine, union_subset hT hsp, Or.inr (Or.inl (Or.inl (Or.inl ⟨rfl, by norm_num⟩))),
    Or.inl hqT, IsPreconnected.union p hpT hp hTc hspc⟩

end Canon.Floer.Heegaard.Slide

end
