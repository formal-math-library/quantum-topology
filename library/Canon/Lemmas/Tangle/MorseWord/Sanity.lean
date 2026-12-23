/-
Tests of marked points of tangles.
-/
import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.MarkSum

/-!
# Tests of `TangleB.Mark`

A mark is a component, a parameter and an integer; where it is read, it is a point of the diagram
and an integer.  It sits at the height of that point of the tangle, the multiplicities of a
component add up, and a multiplicity is read as so many positive or negative curls, each of which
leads from the word of the level back to it.  On the round circle marks are read on either side
and after any number of turns, and give every number of curls; on any diagram they give every
number of curls on every component, and only these numbers count.
-/

namespace TangleB.MorseWordSanity

open Autonomous.WordCat

/-- A tangle without components carries no mark. -/
theorem isEmpty_mark : IsEmpty (Mark 0 0) :=
  ⟨fun m => m.comp.elim (fun i => i.elim0) fun i => i.elim0⟩

/-- The mark at the parameter `0` of a round circle lies at the height of the centre, and the one
at the parameter `1/4` a radius above. -/
theorem height_on_circle (n : ℤ) :
    (Mark.height ⟨Sum.inr 0, 0, n⟩
        (roundCircle 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)) = 1) ∧
      Mark.height ⟨Sum.inr 0, 1 / 4, n⟩
        (roundCircle 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)) = 3 / 2 := by
  constructor
  · simp [Mark.height, TangleB.comp, roundCircle, Curve.circle]
  · simp [Mark.height, TangleB.comp, roundCircle, Curve.circle,
      show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring]
    norm_num

/-- On an arc a mark outside `[0, 1]` is on no level. -/
theorem not_isMarkAt_outside {a c : ℕ} (T : TangleB a c) (x₀ x₁ z : ℝ) (i : Fin a) {t : ℝ}
    (n : ℤ) (ht : t ∉ Set.Icc (0 : ℝ) 1) (ws : List (Slab RibbonCat.sig)) :
    ¬ T.IsMarkAt x₀ x₁ z ⟨Sum.inl i, t, n⟩ ws :=
  fun h => ht h.2.1

/-- A mark that is read is a point of the diagram with an integer: marks read at one point of the
plane are on one component, at one parameter of an arc, or at parameters of a closed curve that
differ by whole turns. -/
theorem comp_eq_of_isMarkAt {a c : ℕ} (T : TangleB a c) {x₀ x₁ x₀' x₁' z z' : ℝ} {m m' : Mark a c}
    {ws ws' : List (Slab RibbonCat.sig)} (h : T.IsMarkAt x₀ x₁ z m ws)
    (h' : T.IsMarkAt x₀' x₁' z' m' ws')
    (hp : proj (T.comp m'.comp m'.param) = proj (T.comp m.comp m.param)) :
    m.comp = m'.comp ∧ ∃ k : ℤ, m'.param = m.param + k ∧ (m.comp.isLeft = true → k = 0) := by
  obtain ⟨κ, t, n⟩ := m
  obtain ⟨κ', t', n'⟩ := m'
  have ht : t ∈ familyDomain (a := a) (c := c) κ := h.2.1
  have ht' : t' ∈ familyDomain (a := a) (c := c) κ' := h'.2.1
  have hj : (T.comp κ' t', deriv (T.comp κ') t') ∈ T.jets := by
    rcases κ' with i | j
    · exact Or.inl ⟨i, t', ht', rfl⟩
    · exact Or.inr ⟨j, t', rfl⟩
  have e : T.comp κ' t' = T.comp κ t := h.2.2.2.2.2.2.1 _ hj hp
  rcases κ with i | j <;> rcases κ' with i' | j'
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i' i t' ht' t ht e
    exact ⟨rfl, 0, by simp, fun _ => rfl⟩
  · exact absurd e.symm (T.arc_ne_circle i j' t ht t')
  · exact absurd e (T.arc_ne_circle i' j t' ht' t)
  · have e' : T.circle j' (Int.fract t') = T.circle j (Int.fract t) :=
      (T.circle_fract j' t').trans (e.trans (T.circle_fract j t).symm)
    obtain ⟨rfl, hf⟩ := T.circle_injective j' j _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e'
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 hf
    exact ⟨rfl, k, by simpa [sub_eq_iff_eq_add, add_comm] using hk, fun h => by simp at h⟩

/-- Two parameters that differ by the period are at the same height on a closed curve. -/
theorem height_add_one {a c : ℕ} (T : TangleB a c) (k : Fin c) (t : ℝ) (n : ℤ) :
    Mark.height ⟨Sum.inr k, t + 1, n⟩ T = Mark.height ⟨Sum.inr k, t, n⟩ T := by
  simp only [Mark.height, TangleB.comp]
  show (T.circle k (t + 1)).2.2 = (T.circle k t).2.2
  rw [T.circle_periodic k t]

/-- The round circle of radius `1/2` about the middle of a square box of side `2`. -/
noncomputable def ring : TangleB 0 1 :=
  roundCircle 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The points of the round circle with their velocities. -/
theorem ring_jets {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ ring.jets) : ∃ θ : ℝ,
    j = ((1 + 1 / 2 * Real.cos θ, 0, 1 + 1 / 2 * Real.sin θ),
      (-(Real.pi * Real.sin θ), 0, Real.pi * Real.cos θ)) := by
  rcases hj with ⟨i, -⟩ | ⟨c, t, rfl⟩
  · exact i.elim0
  · refine ⟨2 * Real.pi * t, Prod.ext rfl ?_⟩
    show deriv (Curve.circle 1 1 (1 / 2)) t = _
    rw [Curve.deriv_circle]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> · simp only; ring

/-- The mark at the parameter `0` of the round circle, on its rising side, is read at the middle
level as its curls, to the right of the descending strand. -/
theorem isMarkAt_ring (n : ℤ) :
    ring.IsMarkAt 0 2 1 ⟨Sum.inr 0, 0, n⟩ (twistSlabs n false [true] []) := by
  have hjet := @ring_jets
  have hmem : ∀ t, (ring.circle 0 t, deriv (ring.circle 0) t) ∈ ring.jets :=
    fun t => Or.inr ⟨0, t, rfl⟩
  have hval : TangleB.comp ring (Sum.inr 0) 0 = (3 / 2, 0, 1) := by
    show Curve.circle 1 1 (1 / 2) 0 = _
    norm_num [Curve.circle]
  have hder : deriv (TangleB.comp ring (Sum.inr 0)) 0 = (0, 0, Real.pi) := by
    show deriv (Curve.circle 1 1 (1 / 2)) 0 = _
    rw [Curve.deriv_circle]
    norm_num
    ring
  refine ⟨fun j hj _ => ?_, Set.mem_univ _, ?_, ?_⟩
  · obtain ⟨θ, rfl⟩ := hjet hj
    have := Real.cos_le_one θ
    have := Real.neg_one_le_cos θ
    constructor <;> simp only <;> intro h <;> linarith
  · simp only [Mark.height, hval]
  dsimp only
  rw [hval, hder]
  refine ⟨by norm_num, by norm_num, Real.pi_ne_zero, fun j hj hp => ?_,
    [true], [], ⟨[((1 / 2, 0, 1), (0, 0, -Real.pi))], fun j => ?_, by simp, by simp [Real.pi_ne_zero],
      by simp [jetSigns, Real.pi_pos]⟩, ⟨[], fun j => ?_, by simp, by simp, by simp [jetSigns]⟩,
    by rw [decide_eq_false (not_lt.2 Real.pi_pos.le)]⟩
  · obtain ⟨θ, rfl⟩ := hjet hj
    simp only [proj, Prod.mk.injEq] at hp ⊢
    exact ⟨hp.1, trivial, hp.2⟩
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨?_, rfl, by norm_num, by norm_num⟩
      convert hmem (1 / 2) using 1
      show _ = (Curve.circle 1 1 (1 / 2) (1 / 2), deriv (Curve.circle 1 1 (1 / 2)) _)
      rw [Curve.deriv_circle]
      norm_num [Curve.circle, show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]
    · rintro ⟨hj, hz, h0, h1⟩
      obtain ⟨θ, rfl⟩ := hjet hj
      simp only at hz h1
      have hs : Real.sin θ = 0 := by linarith
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h | h
      · rw [h] at h1
        norm_num at h1
      · simp [hs, h]
        norm_num
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨hj, hz, h0, h1⟩
    obtain ⟨θ, rfl⟩ := hjet hj
    simp only at h0
    linarith [Real.cos_le_one θ]

/-- The mark at the parameter `1/2` of the round circle, on its descending side, is read at the
same level as its curls, to the left of the ascending strand. -/
theorem isMarkAt_ring_left (n : ℤ) :
    ring.IsMarkAt 0 2 1 ⟨Sum.inr 0, 1 / 2, n⟩ (twistSlabs n true [] [false]) := by
  have hval : TangleB.comp ring (Sum.inr 0) (1 / 2) = (1 / 2, 0, 1) := by
    show Curve.circle 1 1 (1 / 2) (1 / 2) = _
    norm_num [Curve.circle, show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]
  have hder : deriv (TangleB.comp ring (Sum.inr 0)) (1 / 2) = (0, 0, -Real.pi) := by
    show deriv (Curve.circle 1 1 (1 / 2)) (1 / 2) = _
    rw [Curve.deriv_circle]
    norm_num [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]
  refine ⟨fun j hj _ => ?_, Set.mem_univ _, ?_, ?_⟩
  · obtain ⟨θ, rfl⟩ := ring_jets hj
    have := Real.cos_le_one θ
    have := Real.neg_one_le_cos θ
    constructor <;> simp only <;> intro h <;> linarith
  · simp only [Mark.height, hval]
  dsimp only
  rw [hval, hder]
  refine ⟨by norm_num, by norm_num, neg_ne_zero.2 Real.pi_ne_zero, fun j hj hp => ?_,
    [], [false], ⟨[], fun j => ?_, by simp, by simp, by simp [jetSigns]⟩,
    ⟨[((3 / 2, 0, 1), (0, 0, Real.pi))], fun j => ?_, by simp, by simp [Real.pi_ne_zero],
      by simp [jetSigns, Real.pi_pos.le]⟩,
    by rw [decide_eq_true (neg_neg_of_pos Real.pi_pos)]⟩
  · obtain ⟨θ, rfl⟩ := ring_jets hj
    simp only [proj, Prod.mk.injEq] at hp ⊢
    exact ⟨hp.1, trivial, hp.2⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨hj, -, -, h1⟩
    obtain ⟨θ, rfl⟩ := ring_jets hj
    simp only at h1
    linarith [Real.neg_one_le_cos θ]
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨?_, rfl, by norm_num, by norm_num⟩
      have h0 : (ring.circle 0 0, deriv (ring.circle 0) 0) ∈ ring.jets := Or.inr ⟨0, 0, rfl⟩
      convert h0 using 1
      show _ = (Curve.circle 1 1 (1 / 2) 0, deriv (Curve.circle 1 1 (1 / 2)) _)
      rw [Curve.deriv_circle]
      norm_num [Curve.circle]
      ring
    · rintro ⟨hj, hz, h0, -⟩
      obtain ⟨θ, rfl⟩ := ring_jets hj
      simp only at hz h0
      have hs : Real.sin θ = 0 := by linarith
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h | h
      · simp [hs, h]
        norm_num
      · rw [h] at h0
        norm_num at h0

/-- Every integer number of turns of the framing of the round circle, negative ones too, is given
by marks that are read on it. -/
theorem exists_marks_every_turns (n : ℤ) :
    ∃ M : List (Mark 0 1), (∀ m ∈ M, ∃ z ws, ring.IsMarkAt 0 2 z m ws) ∧
      markSum M (Sum.inr 0) = n :=
  ⟨[⟨Sum.inr 0, 1 / 2, n⟩],
    fun m hm => ⟨1, _, List.mem_singleton.1 hm ▸ isMarkAt_ring_left n⟩, by simp [markSum]⟩

/-- On a closed curve the parameter counts modulo the period: after any number of turns a mark is
read with the same curls at the same place. -/
theorem exists_isMarkAt_after_turns (k n : ℤ) :
    ∃ m : Mark 0 1, m.param = k ∧ m.mult = n ∧
      ring.IsMarkAt 0 2 1 m (twistSlabs n false [true] []) := by
  obtain ⟨e, e'⟩ := ring.comp_sub_int (Sum.inr 0) 0 (n := -k) (by simp)
  rw [zero_sub, Int.cast_neg, neg_neg] at e e'
  obtain ⟨h1, -, h3, h4, h5, h6, h7, L, R, hL, hR, hw⟩ := isMarkAt_ring n
  dsimp only [Mark.height] at h3 h4 h5 h6 h7 hL hR hw
  refine ⟨⟨Sum.inr 0, k, n⟩, rfl, rfl, h1, Set.mem_univ _, ?_, ?_⟩
  · simpa only [Mark.height, e] using h3
  · dsimp only
    rw [e, e']
    exact ⟨h4, h5, h6, h7, L, R, hL, hR, hw⟩

/-- Marks at different points of a curve cancel: two opposite ones, read on the two sides of the
circle, leave no turn. -/
theorem exists_marks_cancel (n : ℤ) :
    ∃ m m' : Mark 0 1, m.param ≠ m'.param ∧ markSum [m, m'] (Sum.inr 0) = 0 ∧
      ring.IsMarkAt 0 2 1 m (twistSlabs n false [true] []) ∧
      ring.IsMarkAt 0 2 1 m' (twistSlabs (-n) true [] [false]) :=
  ⟨_, _, by norm_num, by simp [markSum], isMarkAt_ring n, isMarkAt_ring_left (-n)⟩

/-- Every diagram with a word carries readable marks with any prescribed numbers of turns on its
arcs and closed curves. -/
theorem exists_marks_of_turns {a c : ℕ} {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) (f : Fin a ⊕ Fin c → ℤ) :
    ∃ (M : List (Mark a c)) (w' : List (Slab RibbonCat.sig)),
      (∀ κ, markSum M κ = f κ) ∧ T.IsWordIn 0 T.width 0 T.height M w' := by
  obtain ⟨M, w', -, -, hM, hw'⟩ := h.exists_marks f
  exact ⟨M, w', hM, hw'⟩

/-- Only the numbers of turns count, not the places or the number of the marks: two readable
systems with the same sums give one morphism of ribbon tangles. -/
theorem ofWord_eq_of_turns {a c : ℕ} {T : TangleB a c} {M M' : List (Mark a c)}
    {w w' : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M w)
    (h' : T.IsWordIn 0 T.width 0 T.height M' w') (hM : M.Nodup) (hM' : M'.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hd' : ∀ m ∈ M', m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hsum : ∀ κ, markSum M κ = markSum M' κ)
    (hp : IsPath T.botWord w T.topWord) (hp' : IsPath T.botWord w' T.topWord) :
    RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp' :=
  h.ofWord_eq_of_markSum_eq h' hM hM' hd hd' hsum hp hp'

/-- The tangle alone places a mark: two marks at one parameter of one component have the same
height, whatever their multiplicities. -/
theorem height_congr {a c : ℕ} (T : TangleB a c) (m m' : Mark a c) (hc : m.comp = m'.comp)
    (hp : m.param = m'.param) : m.height T = m'.height T := by
  simp only [Mark.height]
  rw [hc, hp]

/-- A point of a strand and a number of turns determine the mark and the direction in which it
is read: on the rising side of the circle there is, for every integer, exactly one mark at the
parameter `0`, and it is read to the right of the descending strand as curls on a rising one. -/
theorem existsUnique_mark_ring (n : ℤ) :
    ∃! m : Mark 0 1, m.param = 0 ∧ m.mult = n ∧
      ring.IsMarkAt 0 2 1 m (twistSlabs n false [true] []) := by
  refine ⟨⟨Sum.inr 0, 0, n⟩, ⟨rfl, rfl, isMarkAt_ring n⟩, ?_⟩
  rintro ⟨κ, t, k⟩ ⟨rfl, rfl, -⟩
  rcases κ with i | c
  · exact i.elim0
  · rw [Subsingleton.elim c 0]

/-- Only the marks of the component count, each with its sign. -/
theorem markSum_example :
    markSum [(⟨Sum.inr 0, 0, 2⟩ : Mark 0 2), ⟨Sum.inr 1, 0, 5⟩, ⟨Sum.inr 0, 1 / 2, -3⟩]
        (Sum.inr 0) = -1 := by
  simp [markSum]

/-- No curl for multiplicity zero, one negative curl for minus one, two positive curls for
two. -/
theorem twistSlabs_examples :
    twistSlabs 0 true [] [] = [] ∧
      twistSlabs (-1) true [] [] =
        [⟨[true], .cup true, []⟩, ⟨[], .box (false, true, true), [false]⟩,
          ⟨[true], .cap false, []⟩] ∧
      twistSlabs 2 true [] [] =
        [⟨[true], .cup true, []⟩, ⟨[], .box (true, true, true), [false]⟩,
          ⟨[true], .cap false, []⟩, ⟨[true], .cup true, []⟩,
          ⟨[], .box (true, true, true), [false]⟩, ⟨[true], .cap false, []⟩] :=
  ⟨rfl, rfl, rfl⟩

/-- The curls of any multiplicity are a word from the level back to it. -/
theorem twistSlabs_isPath (n : ℤ) :
    IsPath (S := RibbonCat.sig) [false, true, true] (twistSlabs n true [false] [true])
      [false, true, true] :=
  isPath_twistSlabs n true [false] [true]

/-- The sign of the crossing of a slab, and `0` for a cup or a cap. -/
def slabWrithe (w : Slab RibbonCat.sig) : ℤ :=
  match w.gen with
  | .box g => if g.1 then 1 else -1
  | _ => 0

/-- The signed number of crossings of the curls of a mark is its multiplicity, whatever the
direction of the strand and its place in the level. -/
theorem twistSlabs_writhe (n : ℤ) (s : Bool) (L R : List Bool) :
    ((twistSlabs n s L R).map slabWrithe).sum = n := by
  have key : ∀ (p : Bool) (k : ℕ),
      ((List.replicate k (curlSlabs p s L R)).flatten.map slabWrithe).sum =
        k * (if p then 1 else -1) := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]
      cases p <;> simp [curlSlabs, slabWrithe, add_comm]
  rw [twistSlabs, key]
  rcases lt_trichotomy n 0 with h | h | h <;> simp [h, not_lt.2 h.le, abs_of_neg, abs_of_pos]

/-- A mark is read only on the level of its height. -/
theorem not_isMarkAt_other_level (n : ℤ) (ws : List (Slab RibbonCat.sig)) :
    ¬ ring.IsMarkAt 0 2 (1 / 4) ⟨Sum.inr 0, 0, n⟩ ws := by
  intro h
  have h2 := h.2.2.1
  simp [Mark.height, TangleB.comp, ring, roundCircle, Curve.circle] at h2

end TangleB.MorseWordSanity
