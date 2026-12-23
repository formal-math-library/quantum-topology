/-
Braids as tangles: strands through several storeys, parametrised by the height, the tangles they
form, their products, and the isotopy between two such tangles whose strands lie in the same
layers; the braid relation between the crossings of the elementary tangles (Turaev's move `T3`
of Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.7).
-/
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.Zigzag

/-!
# The braid relation

## Main definitions

* `TangleB.Curve.stairArc a l`: the strand, parametrised by its height, that starts over `x = a`
  and moves sideways in the storeys of height `1` as listed in `l`.
* `TangleB.stairs h`: the tangle of `k` such strands through `n` storeys, for a proof `h` of
  `TangleB.IsStairs n w a l`.
* `TangleB.braidLeft pos`, `TangleB.braidRight pos`: the two sides of the braid relation.

## Main results

* `TangleB.isProduct_stairs`: strands through `n + 1` storeys are a product of the strands through
  the upper `n` storeys and of the first storey.
* `TangleB.fixedEndIsotopic_of_depths`: two tangles whose arcs are parametrised by the height,
  with the same end points, are fixed-end isotopic when their arcs can be put in the same order
  of depths.
* `TangleB.fixedEndIsotopic_of_isProduct_braid`: the braid relation
  `(X ⊗ id) · (id ⊗ X) · (X ⊗ id) = (id ⊗ X) · (X ⊗ id) · (id ⊗ X)` for both crossings.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-! ### Strands through several storeys -/

/-- The strand through several storeys of height `1` that starts at `(a, 0, 0)` and is
parametrised by its height: in the storey between the heights `k` and `k + 1` it moves sideways
by the first component `d` of the `k`-th entry of the list `l` and leaves the plane `y = 0`,
reaching `y = e / 4` in the middle of the storey, where `e` is the second component of that
entry. It consists of sideways strands put on top of each other, and is vertical above the last
storey. -/
noncomputable def stairArc (a : ℝ) : List (ℝ × ℝ) → ℝ → ℝ × ℝ × ℝ
  | [], u => (a, 0, u)
  | m :: l, u =>
    (m.1 * smoothStep u, m.2 * (smoothStep u * (1 - smoothStep u)), 1) + stairArc a l (u - 1)

/-- A strand through several storeys is smooth. -/
theorem stairArc_contDiff (a : ℝ) (l : List (ℝ × ℝ)) : ContDiff ℝ ∞ (stairArc a l) := by
  induction l with
  | nil => exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  | cons m l ih =>
    have h := smoothStep_contDiff
    exact ((contDiff_const.mul h).prodMk
      ((contDiff_const.mul (h.mul (contDiff_const.sub h))).prodMk contDiff_const)).add
        (ih.comp (contDiff_id.sub contDiff_const))

/-- The height of a point of a strand through several storeys is its parameter. -/
theorem stairArc_height (a : ℝ) (l : List (ℝ × ℝ)) (u : ℝ) : (stairArc a l u).2.2 = u := by
  induction l generalizing u with
  | nil => rfl
  | cons m l ih =>
    change 1 + (stairArc a l (u - 1)).2.2 = u
    rw [ih]
    ring

/-- Moving the foot of a strand through several storeys moves the strand. -/
theorem stairArc_add (a c : ℝ) (l : List (ℝ × ℝ)) (u : ℝ) :
    stairArc (a + c) l u = stairArc a l u + (c, 0, 0) := by
  induction l generalizing u with
  | nil => simp [stairArc]
  | cons m l ih =>
    simp only [stairArc, ih]
    abel

/-- Up to the height `1/3` a strand through several storeys is the vertical segment over its
foot. -/
theorem stairArc_of_le (a : ℝ) (l : List (ℝ × ℝ)) {u : ℝ} (h : u ≤ 1 / 3) :
    stairArc a l u = (a, 0, u) := by
  induction l generalizing u with
  | nil => rfl
  | cons m l ih =>
    simp only [stairArc, ih (show u - 1 ≤ 1 / 3 by linarith), smoothStep_of_le h]
    simp

/-- Up to the height `4/3` a strand through several storeys is the sideways strand of its first
storey. -/
theorem stairArc_cons_of_le (a : ℝ) (m : ℝ × ℝ) (l : List (ℝ × ℝ)) {u : ℝ} (h : u ≤ 4 / 3) :
    stairArc a (m :: l) u = crossArc a m.1 m.2 u := by
  simp only [stairArc, stairArc_of_le a l (show u - 1 ≤ 1 / 3 by linarith), crossArc,
    Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  refine ⟨by ring, trivial, by ring⟩

/-- From the height `2/3` on a strand through several storeys is the strand through the
remaining storeys, moved up by `1`. -/
theorem stairArc_cons_of_ge (a : ℝ) (m : ℝ × ℝ) (l : List (ℝ × ℝ)) {u : ℝ} (h : 2 / 3 ≤ u) :
    stairArc a (m :: l) u = stairArc (a + m.1) l (u - 1) + (0, 0, 1) := by
  simp only [stairArc, stairArc_add, smoothStep_of_ge h, sub_self, mul_zero, mul_one]
  rw [add_comm (stairArc a l (u - 1)), add_assoc, add_comm (stairArc a l (u - 1)), ← add_assoc]
  simp

/-- The foot of a strand through several storeys. -/
theorem stairArc_zero (a : ℝ) (l : List (ℝ × ℝ)) : stairArc a l 0 = (a, 0, 0) :=
  stairArc_of_le a l (by norm_num)

/-- From the height `1/3` below its top on, a strand through several storeys is the vertical
segment under its head, which stands over the foot moved by the sum of the sideways moves. -/
theorem stairArc_of_ge (a : ℝ) (l : List (ℝ × ℝ)) {u : ℝ} (h : (l.length : ℝ) - 1 / 3 ≤ u) :
    stairArc a l u = (a + (l.map Prod.fst).sum, 0, u) := by
  induction l generalizing a u with
  | nil => simp [stairArc]
  | cons m l ih =>
    have h' : (l.length : ℝ) - 1 / 3 ≤ u - 1 := by
      have : ((m :: l).length : ℝ) = l.length + 1 := by simp
      rw [this] at h
      linarith
    have hu : 2 / 3 ≤ u := by
      have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
      linarith
    rw [stairArc_cons_of_ge a m l hu, ih (a + m.1) h']
    simp only [List.map_cons, List.sum_cons, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
    refine ⟨by ring, trivial, by ring⟩

/-- The feet of the storeys of a strand through several storeys, and its head, stand over points
strictly between `lo` and `hi`. -/
def StairIn (lo hi a : ℝ) : List (ℝ × ℝ) → Prop
  | [] => lo < a ∧ a < hi
  | m :: l => (lo < a ∧ a < hi) ∧ StairIn lo hi (a + m.1) l

/-- The foot of a strand through several storeys whose storeys have their feet between `lo` and
`hi`. -/
theorem StairIn.foot {lo hi a : ℝ} {l : List (ℝ × ℝ)} (h : StairIn lo hi a l) :
    lo < a ∧ a < hi := by
  cases l with
  | nil => exact h
  | cons m l => exact h.1

/-- The head of a strand through several storeys whose storeys have their feet between `lo` and
`hi`. -/
theorem StairIn.head {lo hi a : ℝ} {l : List (ℝ × ℝ)} (h : StairIn lo hi a l) :
    lo < a + (l.map Prod.fst).sum ∧ a + (l.map Prod.fst).sum < hi := by
  induction l generalizing a with
  | nil =>
    have h' : lo < a ∧ a < hi := h
    simpa using h'
  | cons m l ih =>
    have := ih h.2
    simp only [List.map_cons, List.sum_cons]
    constructor <;> linarith [this.1, this.2]

/-- A strand through several storeys stays between the bounds of the feet of its storeys. -/
theorem StairIn.fst_mem {lo hi a : ℝ} {l : List (ℝ × ℝ)} (h : StairIn lo hi a l) (u : ℝ) :
    lo < (stairArc a l u).1 ∧ (stairArc a l u).1 < hi := by
  induction l generalizing a u with
  | nil => exact h
  | cons m l ih =>
    rcases le_total u 1 with hu | hu
    · rw [stairArc_cons_of_le a m l (by linarith)]
      exact add_mul_mem_Ioo h.1.1 h.1.2 h.2.foot.1 h.2.foot.2 (smoothStep_nonneg u)
        (smoothStep_le_one u)
    · rw [stairArc_cons_of_ge a m l (by linarith)]
      simpa using ih h.2 (u - 1)

/-- A strand through several storeys with `|e| ≤ 1` in every storey stays within `1/4` of the
plane `y = 0`. -/
theorem abs_stairArc_snd_le (a : ℝ) {l : List (ℝ × ℝ)} (h : ∀ m ∈ l, |m.2| ≤ 1) (u : ℝ) :
    |(stairArc a l u).2.1| ≤ 1 / 4 := by
  induction l generalizing a u with
  | nil => simp [stairArc]
  | cons m l ih =>
    rcases le_total u 1 with hu | hu
    · rw [stairArc_cons_of_le a m l (by linarith)]
      have h0 := smoothStep_mul_one_sub_nonneg u
      have h1 : smoothStep u * (1 - smoothStep u) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (smoothStep u - 1 / 2)]
      change |m.2 * (smoothStep u * (1 - smoothStep u))| ≤ 1 / 4
      rw [abs_mul, abs_of_nonneg h0]
      calc |m.2| * (smoothStep u * (1 - smoothStep u))
          ≤ 1 * (smoothStep u * (1 - smoothStep u)) :=
            mul_le_mul_of_nonneg_right (h m (by simp)) h0
        _ ≤ 1 / 4 := by linarith
    · rw [stairArc_cons_of_ge a m l (by linarith)]
      simpa using ih (a + m.1) (fun m' hm' => h m' (by simp [hm'])) (u - 1)

/-- Two strands through the same number of storeys are layered with the sign of `E`: in every
storey either one of them stays on one side of the other, or they exchange their places
symmetrically and `E` times the difference of their parameters `e` is positive; and their heads
stand over different points. -/
def StairLayered (E : ℝ) : ℝ → List (ℝ × ℝ) → ℝ → List (ℝ × ℝ) → Prop
  | a, [], a', [] => a ≠ a'
  | a, m :: l, a', m' :: l' =>
    (0 < (a - a') * (a + m.1 - (a' + m'.1)) ∨
      (a + m.1 / 2 = a' + m'.1 / 2 ∧ m.1 ≠ m'.1 ∧ 0 < E * (m.2 - m'.2))) ∧
      StairLayered E (a + m.1) l (a' + m'.1) l'
  | _, _, _, _ => False

/-- Where two layered strands through several storeys pass over the same point of the plane of
`x` and `z`, the difference of their depths has the sign of `E`. -/
theorem StairLayered.depth {E a a' : ℝ} {l l' : List (ℝ × ℝ)} (h : StairLayered E a l a' l')
    (u : ℝ) (hx : (stairArc a l u).1 = (stairArc a' l' u).1) :
    0 < E * ((stairArc a l u).2.1 - (stairArc a' l' u).2.1) := by
  induction l generalizing a a' l' u with
  | nil =>
    cases l' with
    | nil => exact absurd hx h
    | cons m' l' => exact h.elim
  | cons m l ih =>
    cases l' with
    | nil => exact h.elim
    | cons m' l' =>
      obtain ⟨h₁, h₂⟩ := h
      rcases le_total u 1 with hu | hu
      · rw [stairArc_cons_of_le a m l (by linarith),
          stairArc_cons_of_le a' m' l' (by linarith)] at hx ⊢
        have hx' : a + m.1 * smoothStep u = a' + m'.1 * smoothStep u := hx
        have s0 := smoothStep_nonneg u
        have s1 := smoothStep_le_one u
        rcases h₁ with h₁ | ⟨h₁, h₁', h₁''⟩
        · exfalso
          have hp : 0 < (a - a') * (a - a') := by
            apply mul_self_pos.2
            intro h0
            rw [h0, zero_mul] at h₁
            exact lt_irrefl _ h₁
          have key : (1 - smoothStep u) * ((a - a') * (a - a')) +
              smoothStep u * ((a - a') * (a + m.1 - (a' + m'.1))) = 0 := by
            linear_combination (a - a') * hx'
          rcases le_total (smoothStep u) (1 / 2) with hs | hs
          · nlinarith [mul_nonneg s0 h₁.le]
          · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - smoothStep u by linarith) hp.le]
        · have hs : smoothStep u = 1 / 2 := by
            have h3 : (m.1 - m'.1) * (smoothStep u - 1 / 2) = 0 := by linear_combination hx' - h₁
            rcases mul_eq_zero.1 h3 with h4 | h4
            · exact absurd (sub_eq_zero.1 h4) h₁'
            · linarith
          show 0 < E * (m.2 * (smoothStep u * (1 - smoothStep u)) -
            m'.2 * (smoothStep u * (1 - smoothStep u)))
          rw [hs]
          linarith
      · rw [stairArc_cons_of_ge a m l (by linarith),
          stairArc_cons_of_ge a' m' l' (by linarith)] at hx ⊢
        simpa using ih h₂ (u - 1) (by simpa using hx)

/-- Two layered strands through several storeys are disjoint. -/
theorem StairLayered.ne {E a a' : ℝ} {l l' : List (ℝ × ℝ)} (h : StairLayered E a l a' l')
    (u : ℝ) : stairArc a l u ≠ stairArc a' l' u := by
  intro he
  have := h.depth u (congrArg Prod.fst he)
  rw [he] at this
  simp at this

end Curve

/-! ### Tangles of strands through several storeys -/

/-- The oriented image of a strand through several storeys consists of that of the sideways
strand of its first storey and of that of the strand through the remaining storeys, moved up by
`1`. -/
theorem curveRays_stairArc_cons (a : ℝ) (m : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    curveRays (Curve.stairArc a (m :: l)) (Icc 0 ((l.length : ℝ) + 1)) =
      curveRays (Curve.crossArc a m.1 m.2) (Icc 0 1) ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
          curveRays (Curve.stairArc (a + m.1) l) (Icc 0 (l.length : ℝ)) := by
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hsplit : Icc (0 : ℝ) ((l.length : ℝ) + 1) = Icc 0 1 ∪ Icc 1 ((l.length : ℝ) + 1) :=
    (Icc_union_Icc_eq_Icc zero_le_one (by linarith)).symm
  have hlow : curveRays (Curve.stairArc a (m :: l)) (Icc 0 1) =
      curveRays (Curve.crossArc a m.1 m.2) (Icc 0 1) := by
    refine curveRays_congr (fun u hu => Curve.stairArc_cons_of_le a m l (by linarith [hu.2]))
      (fun u hu => Filter.EventuallyEq.deriv_eq ?_)
    filter_upwards [Iio_mem_nhds (show u < 4 / 3 by linarith [hu.2])] with v hv
    exact Curve.stairArc_cons_of_le a m l (le_of_lt hv)
  have hhigh : curveRays (Curve.stairArc a (m :: l)) (Icc 1 ((l.length : ℝ) + 1)) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
        curveRays (Curve.stairArc (a + m.1) l) (Icc 0 (l.length : ℝ)) := by
    have e : (fun u : ℝ => Curve.stairArc (a + m.1) l (u - 1)) =
        fun u : ℝ => Curve.stairArc (a + m.1) l (1 * u + -1) := by
      funext u
      congr 1
      ring
    have himg : (fun t : ℝ => 1 * t + -1) '' Icc 1 ((l.length : ℝ) + 1) =
        Icc 0 (l.length : ℝ) := by
      have : (fun t : ℝ => 1 * t + -1) = fun t : ℝ => t - 1 := by
        funext t
        ring
      rw [this, image_sub_const_Icc]
      norm_num
    rw [curveRays_congr (γ := fun u => Curve.stairArc (a + m.1) l (u - 1) + (0, 0, 1))
      (fun u hu => Curve.stairArc_cons_of_ge a m l (by linarith [hu.1]))
      (fun u hu => Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds (show 2 / 3 < u by linarith [hu.1])] with v hv
        exact Curve.stairArc_cons_of_ge a m l (le_of_lt hv))),
      ← image_add_curveRays, e, curveRays_comp_affine _ one_pos, himg]
  rw [hsplit, curveRays_union, hlow, hhigh]

/-- The oriented image of a strand through `n` storeys run over the times `[0, 1]` is its
oriented image between the heights `0` and `n`. -/
theorem curveRays_stairArc_comp_mul (a : ℝ) (l : List (ℝ × ℝ)) {n : ℝ} (hn : 0 < n) :
    curveRays (fun t => Curve.stairArc a l (n * t)) (Icc 0 1) =
      curveRays (Curve.stairArc a l) (Icc 0 n) := by
  have e : (fun t : ℝ => Curve.stairArc a l (n * t)) =
      fun t : ℝ => Curve.stairArc a l (n * t + 0) := by
    funext t
    rw [add_zero]
  rw [e, curveRays_comp_affine _ hn, image_affine_Icc' hn]
  norm_num

/-- The oriented image of a strand through one storey is that of its sideways strand. -/
theorem curveRays_stairArc_singleton (a : ℝ) (m : ℝ × ℝ) :
    curveRays (Curve.stairArc a [m]) (Icc 0 1) =
      curveRays (Curve.crossArc a m.1 m.2) (Icc 0 1) := by
  refine curveRays_congr (fun u hu => Curve.stairArc_cons_of_le a m [] (by linarith [hu.2]))
    (fun u hu => Filter.EventuallyEq.deriv_eq ?_)
  filter_upwards [Iio_mem_nhds (show u < 4 / 3 by linarith [hu.2])] with v hv
  exact Curve.stairArc_cons_of_le a m [] (le_of_lt hv)

/-- A strand through several storeys, run over the times `[0, 1]`, leaves its foot vertically. -/
theorem deriv_stairArc_comp_mul_zero (a : ℝ) (l : List (ℝ × ℝ)) {n : ℝ} (hn : 0 < n) :
    deriv (fun t => Curve.stairArc a l (n * t)) 0 = (0, 0, n) := by
  apply Curve.deriv_eq_of_eventually_vertical (x := a) (y := 0) (z := 0)
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / (3 * n) by positivity)] with s hs
  have h : n * s ≤ 1 / 3 := by
    have := mul_lt_mul_of_pos_left hs hn
    have e : n * (1 / (3 * n)) = 1 / 3 := by field_simp
    linarith
  rw [Curve.stairArc_of_le a l h, zero_add]

/-- A strand through `n` storeys, run over the times `[0, 1]`, arrives vertically at its head. -/
theorem deriv_stairArc_comp_mul_one (a : ℝ) (l : List (ℝ × ℝ)) {n : ℝ} (hn : 0 < n)
    (hl : (l.length : ℝ) = n) :
    deriv (fun t => Curve.stairArc a l (n * t)) 1 = (0, 0, n) := by
  apply Curve.deriv_eq_of_eventually_vertical (x := a + (l.map Prod.fst).sum) (y := 0) (z := 0)
  filter_upwards [Ioi_mem_nhds (show 1 - 1 / (3 * n) < (1 : ℝ) by
    have : (0 : ℝ) < 1 / (3 * n) := by positivity
    linarith)] with s hs
  have h : (l.length : ℝ) - 1 / 3 ≤ n * s := by
    have := mul_lt_mul_of_pos_left hs hn
    have e : n * (1 - 1 / (3 * n)) = n - 1 / 3 := by field_simp
    rw [hl]
    linarith
  rw [Curve.stairArc_of_ge a l h, zero_add]

/-- The conditions under which `k` strands through `n` storeys form a tangle in the box of width
`w` and height `n`, the `i`-th strand starting over `x = a i` with the storeys listed in `l i`:
there is at least one storey, the strands stay between the side faces of the box, have
`|e| ≤ 1` in every storey, and are pairwise disjoint. -/
structure IsStairs {k : ℕ} (n : ℕ) (w : ℝ) (a : Fin k → ℝ) (l : Fin k → List (ℝ × ℝ)) :
    Prop where
  pos : 0 < n
  width_pos : 0 < w
  length_eq : ∀ i, (l i).length = n
  stairIn : ∀ i, Curve.StairIn 0 w (a i) (l i)
  abs_le : ∀ i, ∀ m ∈ l i, |m.2| ≤ 1
  ne : ∀ i j, i ≠ j → ∀ u ∈ Icc (0 : ℝ) n,
    Curve.stairArc (a i) (l i) u ≠ Curve.stairArc (a j) (l j) u

/-- The tangle of `k` strands through `n` storeys in the box of width `w` and height `n`: the
`i`-th arc starts at the point over `x = a i` of the bottom line and is the strand through the
storeys listed in `l i`, run upwards at the speed `n`. -/
noncomputable def stairs {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l : Fin k → List (ℝ × ℝ)}
    (h : IsStairs n w a l) : TangleB k 0 :=
  ofStrands w n h.width_pos (Nat.cast_pos.2 h.pos) (fun i t => Curve.stairArc (a i) (l i) (n * t))
    (fun i => (Curve.stairArc_contDiff _ _).comp (contDiff_const.mul contDiff_id))
    (fun i t _ h0 => by
      have hd : DifferentiableAt ℝ (fun t : ℝ => Curve.stairArc (a i) (l i) (n * t)) t :=
        (((Curve.stairArc_contDiff (a i) (l i)).comp
          (contDiff_const.mul contDiff_id)).differentiable (by simp)) t
      have hz := Curve.deriv_snd_snd hd
      rw [h0] at hz
      have h2 : deriv (fun s : ℝ => (Curve.stairArc (a i) (l i) (n * s)).2.2) t = n := by
        have e : (fun s : ℝ => (Curve.stairArc (a i) (l i) (n * s)).2.2) = fun s : ℝ => n * s :=
          funext fun s => Curve.stairArc_height _ _ _
        rw [e]
        simp
      rw [h2] at hz
      exact (Nat.cast_ne_zero.2 h.pos.ne') hz.symm)
    (fun i i' t ht t' ht' h' => by
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h'
      simp only [Curve.stairArc_height] at hz
      have htt : t = t' := mul_left_cancel₀ (Nat.cast_ne_zero.2 h.pos.ne') hz
      subst htt
      refine ⟨?_, rfl⟩
      by_contra hii
      exact h.ne i i' hii (n * t)
        ⟨mul_nonneg (Nat.cast_nonneg n) ht.1, mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2⟩ h')
    (fun i t ht => by
      have hx := (h.stairIn i).fst_mem (n * t)
      have hy := abs_le.1 (Curve.abs_stairArc_snd_le (a i) (h.abs_le i) (n * t))
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 h.pos
      refine ⟨hx.1, hx.2, by linarith [hy.1], by linarith [hy.2], ?_, ?_⟩
      · rw [Curve.stairArc_height]
        exact mul_pos hn' ht.1
      · rw [Curve.stairArc_height]
        exact mul_lt_of_lt_one_right hn' ht.2)
    (fun i => by
      rw [mul_zero, Curve.stairArc_zero]
      exact ⟨(h.stairIn i).foot.1, (h.stairIn i).foot.2, rfl, Or.inl rfl⟩)
    (fun i => by
      rw [mul_one, Curve.stairArc_of_ge (a i) (l i) (by rw [h.length_eq i]; linarith)]
      exact ⟨(h.stairIn i).head.1, (h.stairIn i).head.2, rfl, Or.inr rfl⟩)

section Stairs

variable {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l : Fin k → List (ℝ × ℝ)} (h : IsStairs n w a l)

/-- The oriented image of a tangle of strands through `n` storeys is the union of the oriented
images of the strands between the heights `0` and `n`. -/
theorem orientedCarrier_stairs :
    (stairs h).orientedCarrier =
      ⋃ i, curveRays (Curve.stairArc (a i) (l i)) (Icc 0 (n : ℝ)) := by
  rw [orientedCarrier_eq_iUnion_arc]
  exact iUnion_congr fun i => curveRays_stairArc_comp_mul (a i) (l i) (Nat.cast_pos.2 h.pos)

/-- The lower end points of a tangle of strands through several storeys are the feet of the
strands, and the strands leave them upwards. -/
theorem stairs_mem_orientedCarrier_bottom (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ (stairs h).orientedCarrier ↔
      ∃ i, x = a i ∧ ∃ c : ℝ, 0 < c ∧ v = c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 h.pos
  rw [mem_orientedCarrier_face_iff _ (Or.inl rfl)]
  constructor
  · rintro ⟨i, t, rfl | rfl, hp, c, hc, rfl⟩
    · change Curve.stairArc (a i) (l i) (n * 0) = _ at hp
      rw [mul_zero, Curve.stairArc_zero] at hp
      refine ⟨i, (congrArg Prod.fst hp).symm, c * n, mul_pos hc hn', ?_⟩
      change c • deriv (fun t => Curve.stairArc (a i) (l i) (n * t)) 0 = _
      rw [deriv_stairArc_comp_mul_zero _ _ hn']
      simp
    · change Curve.stairArc (a i) (l i) (n * 1) = _ at hp
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
      simp only [Curve.stairArc_height, mul_one] at hz
      exact absurd hz hn'.ne'
  · rintro ⟨i, rfl, c, hc, rfl⟩
    refine ⟨i, 0, Or.inl rfl, ?_, c / n, div_pos hc hn', ?_⟩
    · change Curve.stairArc (a i) (l i) (n * 0) = _
      rw [mul_zero, Curve.stairArc_zero]
    · change _ = (c / n) • deriv (fun t => Curve.stairArc (a i) (l i) (n * t)) 0
      rw [deriv_stairArc_comp_mul_zero _ _ hn']
      simp [div_mul_cancel₀ c hn'.ne']

/-- The upper end points of a tangle of strands through several storeys are the heads of the
strands, and the strands arrive there upwards. -/
theorem stairs_mem_orientedCarrier_top (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, (n : ℝ)), v) ∈ (stairs h).orientedCarrier ↔
      ∃ i, x = a i + ((l i).map Prod.fst).sum ∧
        ∃ c : ℝ, 0 < c ∧ v = c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 h.pos
  have hl : ∀ i, ((l i).length : ℝ) = n := fun i => by rw [h.length_eq i]
  have h1 : ∀ i, Curve.stairArc (a i) (l i) (n * 1) =
      (a i + ((l i).map Prod.fst).sum, 0, (n : ℝ)) := fun i => by
    rw [mul_one, Curve.stairArc_of_ge (a i) (l i) (by rw [hl i]; linarith)]
  rw [mem_orientedCarrier_face_iff _ (Or.inr rfl)]
  constructor
  · rintro ⟨i, t, rfl | rfl, hp, c, hc, rfl⟩
    · change Curve.stairArc (a i) (l i) (n * 0) = _ at hp
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
      simp only [Curve.stairArc_height, mul_zero] at hz
      exact absurd hz.symm hn'.ne'
    · change Curve.stairArc (a i) (l i) (n * 1) = _ at hp
      rw [h1 i] at hp
      refine ⟨i, (congrArg Prod.fst hp).symm, c * n, mul_pos hc hn', ?_⟩
      change c • deriv (fun t => Curve.stairArc (a i) (l i) (n * t)) 1 = _
      rw [deriv_stairArc_comp_mul_one _ _ hn' (hl i)]
      simp
  · rintro ⟨i, rfl, c, hc, rfl⟩
    refine ⟨i, 1, Or.inr rfl, h1 i, c / n, div_pos hc hn', ?_⟩
    change _ = (c / n) • deriv (fun t => Curve.stairArc (a i) (l i) (n * t)) 1
    rw [deriv_stairArc_comp_mul_one _ _ hn' (hl i)]
    simp [div_mul_cancel₀ c hn'.ne']

end Stairs

/-- The first storeys of strands through several storeys form a tangle. -/
theorem IsStairs.head {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {m : Fin k → ℝ × ℝ}
    {l : Fin k → List (ℝ × ℝ)} (h : IsStairs (n + 1) w a fun i => m i :: l i) :
    IsStairs 1 w a fun i => [m i] where
  pos := one_pos
  width_pos := h.width_pos
  length_eq := fun _ => rfl
  stairIn := fun i => ⟨(h.stairIn i).1, (h.stairIn i).2.foot⟩
  abs_le := fun i m' hm' => h.abs_le i m' (by
    rw [List.mem_singleton.1 hm']
    exact List.mem_cons_self)
  ne := fun i j hij u hu => by
    have hu2 : u ≤ 1 := by
      have := hu.2
      simp only [Nat.cast_one] at this
      exact this
    have hu1 : u ≤ 4 / 3 := by linarith
    rw [Curve.stairArc_cons_of_le _ _ _ hu1, Curve.stairArc_cons_of_le _ _ _ hu1,
      ← Curve.stairArc_cons_of_le (a i) (m i) (l i) hu1,
      ← Curve.stairArc_cons_of_le (a j) (m j) (l j) hu1]
    refine h.ne i j hij u ⟨hu.1, ?_⟩
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith

/-- The storeys above the first of strands through several storeys form a tangle. -/
theorem IsStairs.tail {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {m : Fin k → ℝ × ℝ}
    {l : Fin k → List (ℝ × ℝ)} (h : IsStairs (n + 1) w a fun i => m i :: l i) (hn : 0 < n) :
    IsStairs n w (fun i => a i + (m i).1) l where
  pos := hn
  width_pos := h.width_pos
  length_eq := fun i => by simpa using h.length_eq i
  stairIn := fun i => (h.stairIn i).2
  abs_le := fun i m' hm' => h.abs_le i m' (List.mem_cons_of_mem _ hm')
  ne := fun i j hij u hu he => by
    have hu1 : (2 : ℝ) / 3 ≤ u + 1 := by linarith [hu.1]
    refine h.ne i j hij (u + 1) ⟨by linarith [hu.1], by push_cast; linarith [hu.2]⟩ ?_
    rw [Curve.stairArc_cons_of_ge _ _ _ hu1, Curve.stairArc_cons_of_ge _ _ _ hu1,
      add_sub_cancel_right, he]

/-- Strands through `n` storeys put on top of sideways strands give the strands through `n + 1`
storeys: the tangle of the strands through the storeys `m i :: l i` is a product of the tangle of
the strands through the storeys `l i`, standing on the heads of the first storeys, and of the
tangle of the first storeys. -/
theorem isProduct_stairs {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {m : Fin k → ℝ × ℝ}
    {l : Fin k → List (ℝ × ℝ)} (h : IsStairs (n + 1) w a fun i => m i :: l i) (hn : 0 < n) :
    (stairs (h.tail hn)).IsProduct (stairs h.head) (stairs h) := by
  refine ⟨rfl, rfl, ?_, fun x v => ?_, ?_⟩
  · show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + ((1 : ℕ) : ℝ)
    push_cast
    ring
  · rw [stairs_mem_orientedCarrier_bottom]
    show _ ↔ ((x, 0, ((1 : ℕ) : ℝ)), v) ∈ _
    rw [stairs_mem_orientedCarrier_top]
    simp
  · rw [orientedCarrier_stairs, orientedCarrier_stairs, orientedCarrier_stairs, image_iUnion,
      ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    have h' := curveRays_stairArc_cons (a i) (m i) (l i)
    rw [(h.tail hn).length_eq i] at h'
    show curveRays _ (Icc 0 ((n + 1 : ℕ) : ℝ)) = curveRays _ (Icc 0 ((1 : ℕ) : ℝ)) ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, ((1 : ℕ) : ℝ)), q.2)) '' _
    rw [Nat.cast_succ, Nat.cast_one, curveRays_stairArc_singleton]
    exact h'

/-! ### Strands in layers -/

/-- A differentiable function that is `u ↦ c * u` on `[0, 1]` has derivative `c` at every point
of `[0, 1]`. -/
theorem deriv_eq_of_eqOn_mul {f : ℝ → ℝ} {c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : DifferentiableAt ℝ f t) (h : ∀ u ∈ Icc (0 : ℝ) 1, f u = c * u) : deriv f t = c := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  rw [← hf.derivWithin hu, derivWithin_congr (f := fun u => c * u) h (h t ht)]
  have hc : HasDerivAt (fun u : ℝ => c * u) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact hc.hasDerivWithinAt.derivWithin hu

/-- A smooth path of systems of arcs, each of which is a tangle in the box of `T` with the end
points of `T`, that starts at the arcs of `T`, ends at a tangle that is fixed-end isotopic to
`T`. -/
theorem exists_fixedEndIsotopic_of_path {a : ℕ} {T : TangleB a 0}
    (G : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ) (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (G s i) t ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      G s i t = G s i' t' → i = i' ∧ t = t')
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, G s i t ∈ openBox T.width T.height)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 0 = T.arc i 0)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 1 = T.arc i 1)
    (hT : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G 0 i t = T.arc i t) :
    ∃ T' : TangleB a 0, T'.width = T.width ∧ T'.height = T.height ∧ (∀ i, T'.arc i = G 1 i) ∧
      T.FixedEndIsotopic T' := by
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨ofStrands T.width T.height T.width_pos T.height_pos (G 1)
    (fun i => (hG i).comp (contDiff_const.prodMk contDiff_id)) (hd 1 m1) (hinj 1 m1) (hbox 1 m1)
    (fun i => by rw [h0 1 m1]; exact T.arc_zero_mem i)
    (fun i => by rw [h1 1 m1]; exact T.arc_one_mem i), rfl, rfl, fun i => rfl, ?_⟩
  exact fixedEndIsotopic_of_path G rfl rfl hG hd hinj hbox h0 h1 hT (fun i t _ => rfl)

/-- A tangle whose arcs are parametrised by the height can be flattened into layers. Let the
arcs carry levels `e i` such that, wherever two arcs pass over the same point of the plane of
`x` and `z`, the arc with the greater level is behind. Then the tangle is fixed-end isotopic to
the tangle with the same projection whose `i`-th arc has the depth `e i * (t * (1 - t))` at the
parameter `t`. -/
theorem exists_fixedEndIsotopic_flat {k : ℕ} (T : TangleB k 0) (e : Fin k → ℝ)
    (he : ∀ i, |e i| ≤ 1) (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = T.height * t)
    (hT : ∀ i j, i ≠ j → ∀ t ∈ Ioo (0 : ℝ) 1, (T.arc i t).1 = (T.arc j t).1 →
      0 < (e i - e j) * ((T.arc i t).2.1 - (T.arc j t).2.1)) :
    ∃ F : TangleB k 0, F.width = T.width ∧ F.height = T.height ∧
      (∀ i t, F.arc i t = ((T.arc i t).1, e i * (t * (1 - t)), (T.arc i t).2.2)) ∧
      T.FixedEndIsotopic F := by
  suffices h : ∃ F : TangleB k 0, F.width = T.width ∧ F.height = T.height ∧
      (∀ i, F.arc i = fun t => ((T.arc i t).1,
        (1 - 1) * (T.arc i t).2.1 + 1 * (e i * (t * (1 - t))), (T.arc i t).2.2)) ∧
      T.FixedEndIsotopic F by
    obtain ⟨F, hw, hh, harc, hiso⟩ := h
    refine ⟨F, hw, hh, fun i t => ?_, hiso⟩
    rw [harc]
    simp
  refine exists_fixedEndIsotopic_of_path (T := T)
    (fun s i t => ((T.arc i t).1,
      (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))), (T.arc i t).2.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arc i p.2 := (T.arc_contDiff i).comp contDiff_snd
    exact hA.fst.prodMk ((((contDiff_const.sub contDiff_fst).mul hA.snd.fst).add
      (contDiff_fst.mul (contDiff_const.mul
        (contDiff_snd.mul (contDiff_const.sub contDiff_snd))))).prodMk hA.snd.snd)
  · intro s _ i t ht h0
    have hc := T.arc_contDiff i
    have hd : DifferentiableAt ℝ (fun t : ℝ => ((T.arc i t).1,
        (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))), (T.arc i t).2.2)) t := by
      have h1 : DifferentiableAt ℝ (T.arc i) t := hc.differentiable (by simp) t
      exact h1.fst.prodMk ((((differentiableAt_const _).mul h1.snd.fst).add (by fun_prop)).prodMk
        h1.snd.snd)
    have hz' := Curve.deriv_snd_snd hd
    rw [h0] at hz'
    have h2 : deriv (fun u => (T.arc i u).2.2) t = T.height :=
      deriv_eq_of_eqOn_mul ht ((hc.snd.snd.differentiable (by simp)) t) (hz i)
    exact T.height_pos.ne' (h2.symm.trans hz'.symm)
  · intro s hs i i' t ht t' ht' h
    have h3 : (T.arc i t).2.2 = (T.arc i' t').2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [hz i t ht, hz i' t' ht'] at h3
    have htt : t = t' := mul_left_cancel₀ T.height_pos.ne' h3
    subst htt
    refine ⟨?_, rfl⟩
    by_contra hii
    have hx : (T.arc i t).1 = (T.arc i' t).1 := (Prod.mk.inj h).1
    have hy : (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))) =
        (1 - s) * (T.arc i' t).2.1 + s * (e i' * (t * (1 - t))) :=
      (Prod.mk.inj (Prod.mk.inj h).2).1
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have e1 := (T.arc_zero_mem i).2.2.1
      have e2 := (T.arc_zero_mem i').2.2.1
      have h4 : (T.arc i 0).2.2 = (T.arc i' 0).2.2 := by rw [hz i 0 ht, hz i' 0 ht]
      exact hii (T.arc_injective i i' 0 ht 0 ht
        (Prod.ext hx (Prod.ext (e1.trans e2.symm) h4))).1
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      have e1 := (T.arc_one_mem i).2.2.1
      have e2 := (T.arc_one_mem i').2.2.1
      have h4 : (T.arc i 1).2.2 = (T.arc i' 1).2.2 := by rw [hz i 1 ht, hz i' 1 ht]
      exact hii (T.arc_injective i i' 1 ht 1 ht
        (Prod.ext hx (Prod.ext (e1.trans e2.symm) h4))).1
    have hAB := hT i i' hii t ⟨h0, h1⟩ hx
    have hβ : 0 < t * (1 - t) := mul_pos h0 (by linarith)
    have hA : 0 < (e i - e i') * (e i - e i') := by
      apply mul_self_pos.2
      intro hA0
      rw [hA0, zero_mul] at hAB
      exact lt_irrefl _ hAB
    have key : (1 - s) * ((e i - e i') * ((T.arc i t).2.1 - (T.arc i' t).2.1)) +
        s * ((t * (1 - t)) * ((e i - e i') * (e i - e i'))) = 0 := by
      linear_combination (e i - e i') * hy
    rcases hs.2.eq_or_lt with hs1 | hs1
    · rw [hs1] at key
      have := mul_pos hβ hA
      linarith
    · have p1 : 0 < (1 - s) * ((e i - e i') * ((T.arc i t).2.1 - (T.arc i' t).2.1)) :=
        mul_pos (by linarith) hAB
      have p2 : 0 ≤ s * ((t * (1 - t)) * ((e i - e i') * (e i - e i'))) :=
        mul_nonneg hs.1 (mul_pos hβ hA).le
      linarith
  · intro s hs i t ht
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := T.arc_mem_openBox i t ht
    have hβ0 : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
    have hβ1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hd : |e i * (t * (1 - t))| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hβ0]
      calc |e i| * (t * (1 - t)) ≤ 1 * (t * (1 - t)) := mul_le_mul_of_nonneg_right (he i) hβ0.le
        _ ≤ 1 / 4 := by linarith
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    refine ⟨b1, b2, ?_, ?_, b5, b6⟩
    · show -1 < (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t)))
      have p1 := mul_nonneg hs.1 (show (0 : ℝ) ≤ e i * (t * (1 - t)) + 1 / 4 by linarith)
      have p2 := mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith [hs.2])
        (show (0 : ℝ) ≤ (T.arc i t).2.1 + 1 by linarith)
      rcases hs.1.eq_or_lt with hs0 | hs0
      · rw [← hs0]
        linarith
      · linarith
    · show (1 - s) * (T.arc i t).2.1 + s * (e i * (t * (1 - t))) < 1
      have p1 := mul_nonneg hs.1 (show (0 : ℝ) ≤ 1 / 4 - e i * (t * (1 - t)) by linarith)
      have p2 := mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith [hs.2])
        (show (0 : ℝ) ≤ 1 - (T.arc i t).2.1 by linarith)
      rcases hs.1.eq_or_lt with hs0 | hs0
      · rw [← hs0]
        linarith
      · linarith
  · intro s _ i
    have e1 := (T.arc_zero_mem i).2.2.1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (1 - s) * (T.arc i 0).2.1 + s * (e i * (0 * (1 - 0))) = (T.arc i 0).2.1
    rw [e1]
    ring
  · intro s _ i
    have e1 := (T.arc_one_mem i).2.2.1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (1 - s) * (T.arc i 1).2.1 + s * (e i * (1 * (1 - 1))) = (T.arc i 1).2.1
    rw [e1]
    ring
  · intro i t _
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (1 - 0) * (T.arc i t).2.1 + 0 * (e i * (t * (1 - t))) = (T.arc i t).2.1
    ring

/-- Two tangles whose arcs are parametrised by the height, with the same end points, that lie in
the same layers are fixed-end isotopic: if the `i`-th arc of both has the depth
`e i * (t * (1 - t))` at the parameter `t`, for pairwise different levels `e i`, then the arcs
can be moved along straight segments inside their layers. -/
theorem fixedEndIsotopic_of_flat {k : ℕ} {F F' : TangleB k 0} (hw : F.width = F'.width)
    (hh : F.height = F'.height) (h0 : ∀ i, F.arc i 0 = F'.arc i 0)
    (h1 : ∀ i, F.arc i 1 = F'.arc i 1) (e : Fin k → ℝ) (hinj : Function.Injective e)
    (hy : ∀ i t, (F.arc i t).2.1 = e i * (t * (1 - t)))
    (hy' : ∀ i t, (F'.arc i t).2.1 = e i * (t * (1 - t)))
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F.arc i t).2.2 = F.height * t)
    (hz' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F'.arc i t).2.2 = F'.height * t) :
    F.FixedEndIsotopic F' := by
  have hzs : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 = F.height * t := by
    intro s i t ht
    rw [hz i t ht, hz' i t ht, ← hh]
    ring
  refine fixedEndIsotopic_of_path
    (fun s i t => ((1 - s) * (F.arc i t).1 + s * (F'.arc i t).1, e i * (t * (1 - t)),
      (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2)) hw hh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => F.arc i p.2 := (F.arc_contDiff i).comp contDiff_snd
    have hA' : ContDiff ℝ ∞ fun p : ℝ × ℝ => F'.arc i p.2 :=
      (F'.arc_contDiff i).comp contDiff_snd
    exact (((contDiff_const.sub contDiff_fst).mul hA.fst).add (contDiff_fst.mul hA'.fst)).prodMk
      ((contDiff_const.mul (contDiff_snd.mul (contDiff_const.sub contDiff_snd))).prodMk
        (((contDiff_const.sub contDiff_fst).mul hA.snd.snd).add (contDiff_fst.mul hA'.snd.snd)))
  · intro s _ i t ht h0'
    have h1' : DifferentiableAt ℝ (F.arc i) t := (F.arc_contDiff i).differentiable (by simp) t
    have h2' : DifferentiableAt ℝ (F'.arc i) t := (F'.arc_contDiff i).differentiable (by simp) t
    have hd : DifferentiableAt ℝ (fun t : ℝ => ((1 - s) * (F.arc i t).1 + s * (F'.arc i t).1,
        e i * (t * (1 - t)), (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2)) t :=
      (((differentiableAt_const _).mul h1'.fst).add ((differentiableAt_const _).mul h2'.fst)).prodMk
        ((by fun_prop : DifferentiableAt ℝ (fun t : ℝ => e i * (t * (1 - t))) t).prodMk
          (((differentiableAt_const _).mul h1'.snd.snd).add
            ((differentiableAt_const _).mul h2'.snd.snd)))
    have hz'' := Curve.deriv_snd_snd hd
    rw [h0'] at hz''
    have h2 : deriv (fun u => (1 - s) * (F.arc i u).2.2 + s * (F'.arc i u).2.2) t = F.height :=
      deriv_eq_of_eqOn_mul ht (((differentiableAt_const _).mul h1'.snd.snd).add
        ((differentiableAt_const _).mul h2'.snd.snd)) (hzs s i)
    exact F.height_pos.ne' (h2.symm.trans hz''.symm)
  · intro s _ i i' t ht t' ht' h
    have h3 : (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 =
        (1 - s) * (F.arc i' t').2.2 + s * (F'.arc i' t').2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [hzs s i t ht, hzs s i' t' ht'] at h3
    have htt : t = t' := mul_left_cancel₀ F.height_pos.ne' h3
    subst htt
    refine ⟨?_, rfl⟩
    have hx : (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1 =
        (1 - s) * (F.arc i' t).1 + s * (F'.arc i' t).1 := (Prod.mk.inj h).1
    have hy'' : e i * (t * (1 - t)) = e i' * (t * (1 - t)) := (Prod.mk.inj (Prod.mk.inj h).2).1
    rcases ht.1.eq_or_lt with ht0 | ht0
    · subst ht0
      rw [← h0 i, ← h0 i'] at hx
      have hx' : (F.arc i 0).1 = (F.arc i' 0).1 := by linarith
      have h4 : (F.arc i 0).2.2 = (F.arc i' 0).2.2 := by rw [hz i 0 ht, hz i' 0 ht]
      exact (F.arc_injective i i' 0 ht 0 ht (Prod.ext hx' (Prod.ext
        (by rw [hy, hy]; simp) h4))).1
    rcases ht.2.eq_or_lt with ht1 | ht1
    · subst ht1
      rw [← h1 i, ← h1 i'] at hx
      have hx' : (F.arc i 1).1 = (F.arc i' 1).1 := by linarith
      have h4 : (F.arc i 1).2.2 = (F.arc i' 1).2.2 := by rw [hz i 1 ht, hz i' 1 ht]
      exact (F.arc_injective i i' 1 ht 1 ht (Prod.ext hx' (Prod.ext
        (by rw [hy, hy]; simp) h4))).1
    · exact hinj (mul_right_cancel₀ (mul_pos ht0 (by linarith)).ne' hy'')
  · intro s hs i t ht
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := F.arc_mem_openBox i t ht
    obtain ⟨c1, c2, -, -, c5, c6⟩ := F'.arc_mem_openBox i t ht
    rw [← hw] at c2
    rw [← hh] at c6
    have ex : (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1 =
        (F.arc i t).1 + ((F'.arc i t).1 - (F.arc i t).1) * s := by ring
    have ez : (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 =
        (F.arc i t).2.2 + ((F'.arc i t).2.2 - (F.arc i t).2.2) * s := by ring
    have hx := Curve.add_mul_mem_Ioo (d := (F'.arc i t).1 - (F.arc i t).1) b1 b2 (by linarith)
      (by linarith) hs.1 hs.2
    have hz3 := Curve.add_mul_mem_Ioo (d := (F'.arc i t).2.2 - (F.arc i t).2.2) b5 b6
      (by linarith) (by linarith) hs.1 hs.2
    rw [hy] at b3 b4
    refine ⟨?_, ?_, b3, b4, ?_, ?_⟩
    · show 0 < (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1
      rw [ex]
      exact hx.1
    · show (1 - s) * (F.arc i t).1 + s * (F'.arc i t).1 < F.width
      rw [ex]
      exact hx.2
    · show 0 < (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2
      rw [ez]
      exact hz3.1
    · show (1 - s) * (F.arc i t).2.2 + s * (F'.arc i t).2.2 < F.height
      rw [ez]
      exact hz3.2
  · intro s _ i
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - s) * (F.arc i 0).1 + s * (F'.arc i 0).1 = (F.arc i 0).1
      rw [← h0 i]
      ring
    · show e i * (0 * (1 - 0)) = (F.arc i 0).2.1
      rw [hy]
    · show (1 - s) * (F.arc i 0).2.2 + s * (F'.arc i 0).2.2 = (F.arc i 0).2.2
      rw [← h0 i]
      ring
  · intro s _ i
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - s) * (F.arc i 1).1 + s * (F'.arc i 1).1 = (F.arc i 1).1
      rw [← h1 i]
      ring
    · show e i * (1 * (1 - 1)) = (F.arc i 1).2.1
      rw [hy]
    · show (1 - s) * (F.arc i 1).2.2 + s * (F'.arc i 1).2.2 = (F.arc i 1).2.2
      rw [← h1 i]
      ring
  · intro i t _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - 0) * (F.arc i t).1 + 0 * (F'.arc i t).1 = (F.arc i t).1
      ring
    · show e i * (t * (1 - t)) = (F.arc i t).2.1
      rw [hy]
    · show (1 - 0) * (F.arc i t).2.2 + 0 * (F'.arc i t).2.2 = (F.arc i t).2.2
      ring
  · intro i t _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - 1) * (F.arc i t).1 + 1 * (F'.arc i t).1 = (F'.arc i t).1
      ring
    · show e i * (t * (1 - t)) = (F'.arc i t).2.1
      rw [hy']
    · show (1 - 1) * (F.arc i t).2.2 + 1 * (F'.arc i t).2.2 = (F'.arc i t).2.2
      ring

/-- **Braids with the same layers are isotopic.** Two tangles whose arcs are parametrised by the
height and have the same end points are fixed-end isotopic, when their arcs can be put in the
same order of depths: the arcs carry pairwise different levels `e i`, and wherever two arcs of
one of the tangles pass over the same point of the plane of `x` and `z`, the arc with the
greater level is behind. -/
theorem fixedEndIsotopic_of_depths {k : ℕ} {T T' : TangleB k 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (h0 : ∀ i, T.arc i 0 = T'.arc i 0)
    (h1 : ∀ i, T.arc i 1 = T'.arc i 1) (e : Fin k → ℝ) (he : ∀ i, |e i| ≤ 1)
    (hinj : Function.Injective e)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = T.height * t)
    (hz' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T'.arc i t).2.2 = T'.height * t)
    (hT : ∀ i j, i ≠ j → ∀ t ∈ Ioo (0 : ℝ) 1, (T.arc i t).1 = (T.arc j t).1 →
      0 < (e i - e j) * ((T.arc i t).2.1 - (T.arc j t).2.1))
    (hT' : ∀ i j, i ≠ j → ∀ t ∈ Ioo (0 : ℝ) 1, (T'.arc i t).1 = (T'.arc j t).1 →
      0 < (e i - e j) * ((T'.arc i t).2.1 - (T'.arc j t).2.1)) :
    T.FixedEndIsotopic T' := by
  obtain ⟨F, hFw, hFh, hF, hTF⟩ := exists_fixedEndIsotopic_flat T e he hz hT
  obtain ⟨F', hFw', hFh', hF', hTF'⟩ := exists_fixedEndIsotopic_flat T' e he hz' hT'
  refine hTF.trans (FixedEndIsotopic.trans ?_ hTF'.symm)
  refine fixedEndIsotopic_of_flat (by rw [hFw, hFw', hw]) (by rw [hFh, hFh', hh]) (fun i => ?_)
    (fun i => ?_) e hinj (fun i t => by rw [hF]) (fun i t => by rw [hF'])
    (fun i t ht => by rw [hF, hFh]; exact hz i t ht)
    (fun i t ht => by rw [hF', hFh']; exact hz' i t ht)
  · rw [hF, hF', h0 i]
  · rw [hF, hF', h1 i]

/-- Layered strands that stay between the side faces of the box form a tangle. -/
theorem isStairs_of_layered {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l : Fin k → List (ℝ × ℝ)}
    (hn : 0 < n) (hw : 0 < w) (hlen : ∀ i, (l i).length = n)
    (hin : ∀ i, Curve.StairIn 0 w (a i) (l i)) (he : ∀ i, ∀ m ∈ l i, |m.2| ≤ 1) (e : Fin k → ℝ)
    (hlay : ∀ i j, i ≠ j → Curve.StairLayered (e i - e j) (a i) (l i) (a j) (l j)) :
    IsStairs n w a l :=
  ⟨hn, hw, hlen, hin, he, fun i j hij u _ => (hlay i j hij).ne u⟩

/-- The arcs of a tangle of strands through `n` storeys. -/
theorem stairs_arc {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l : Fin k → List (ℝ × ℝ)}
    (h : IsStairs n w a l) (i : Fin k) (t : ℝ) :
    (stairs h).arc i t = Curve.stairArc (a i) (l i) (n * t) :=
  rfl

/-- Two tangles of layered strands through `n` storeys, with the same feet, the same heads and
the same levels, are fixed-end isotopic. -/
theorem fixedEndIsotopic_stairs {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l l' : Fin k → List (ℝ × ℝ)}
    (h : IsStairs n w a l) (h' : IsStairs n w a l')
    (hsum : ∀ i, ((l i).map Prod.fst).sum = ((l' i).map Prod.fst).sum) (e : Fin k → ℝ)
    (he : ∀ i, |e i| ≤ 1) (hinj : Function.Injective e)
    (hlay : ∀ i j, i ≠ j → Curve.StairLayered (e i - e j) (a i) (l i) (a j) (l j))
    (hlay' : ∀ i j, i ≠ j → Curve.StairLayered (e i - e j) (a i) (l' i) (a j) (l' j)) :
    (stairs h).FixedEndIsotopic (stairs h') := by
  refine fixedEndIsotopic_of_depths rfl rfl (fun i => ?_) (fun i => ?_) e he hinj
    (fun i t _ => Curve.stairArc_height _ _ _) (fun i t _ => Curve.stairArc_height _ _ _)
    (fun i j hij t _ hx => (hlay i j hij).depth _ hx)
    (fun i j hij t _ hx => (hlay' i j hij).depth _ hx)
  · rw [stairs_arc, stairs_arc, mul_zero, Curve.stairArc_zero, Curve.stairArc_zero]
  · rw [stairs_arc, stairs_arc, mul_one,
      Curve.stairArc_of_ge (a i) (l i) (by rw [h.length_eq i]; linarith),
      Curve.stairArc_of_ge (a i) (l' i) (by rw [h'.length_eq i]; linarith), hsum i]

/-! ### The braid relation -/

/-- The sideways moves of three strands in a storey in which the strand `i` moves one place to
the right with the parameter `c`, the strand `j` one place to the left with the parameter `-c`,
and the third strand stays in its place. -/
def braidMoves (c : ℝ) (i j : Fin 3) (k : Fin 3) : ℝ × ℝ :=
  if k = i then (1, c) else if k = j then (-1, -c) else (0, 0)

/-- The levels of the three strands of the braid relation. -/
def braidLevel (c : ℝ) : Fin 3 → ℝ :=
  ![c, 0, -c]

/-- The three strands in whose storeys, from the bottom to the top, the strands `0` and `1`,
then `0` and `2`, then `1` and `2` cross, are layered. -/
theorem stairLayered_braidLeft (pos : Bool) (i j : Fin 3) (hij : i ≠ j) :
    Curve.StairLayered (braidLevel (crossSign pos) i - braidLevel (crossSign pos) j)
      ((![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) i)
      [braidMoves (crossSign pos) 0 1 i, braidMoves (crossSign pos) 0 2 i,
        braidMoves (crossSign pos) 1 2 i]
      ((![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) j)
      [braidMoves (crossSign pos) 0 1 j, braidMoves (crossSign pos) 0 2 j,
        braidMoves (crossSign pos) 1 2 j] := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (cases pos <;> norm_num (config := { decide := true })
        [Curve.StairLayered, braidMoves, braidLevel, crossSign])

/-- The three strands in whose storeys, from the bottom to the top, the strands `1` and `2`,
then `0` and `2`, then `0` and `1` cross, are layered. -/
theorem stairLayered_braidRight (pos : Bool) (i j : Fin 3) (hij : i ≠ j) :
    Curve.StairLayered (braidLevel (crossSign pos) i - braidLevel (crossSign pos) j)
      ((![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) i)
      [braidMoves (crossSign pos) 1 2 i, braidMoves (crossSign pos) 0 2 i,
        braidMoves (crossSign pos) 0 1 i]
      ((![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) j)
      [braidMoves (crossSign pos) 1 2 j, braidMoves (crossSign pos) 0 2 j,
        braidMoves (crossSign pos) 0 1 j] := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (cases pos <;> norm_num (config := { decide := true })
        [Curve.StairLayered, braidMoves, braidLevel, crossSign])

/-- The three strands of the left side of the braid relation form a tangle. -/
theorem isStairs_braidLeft (pos : Bool) :
    IsStairs 3 3 (![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) fun i =>
      braidMoves (crossSign pos) 0 1 i ::
        (fun i => [braidMoves (crossSign pos) 0 2 i, braidMoves (crossSign pos) 1 2 i]) i := by
  refine isStairs_of_layered (by norm_num) (by norm_num) (fun _ => rfl) (fun i => ?_)
    (fun i m hm => ?_) (braidLevel (crossSign pos)) (stairLayered_braidLeft pos)
  · fin_cases i <;> norm_num (config := { decide := true }) [Curve.StairIn, braidMoves]
  · fin_cases i <;> cases pos <;>
      simp (config := { decide := true }) [braidMoves, crossSign] at hm <;>
      rcases hm with rfl | rfl | rfl <;> norm_num

/-- The three strands of the right side of the braid relation form a tangle. -/
theorem isStairs_braidRight (pos : Bool) :
    IsStairs 3 3 (![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) fun i =>
      braidMoves (crossSign pos) 1 2 i ::
        (fun i => [braidMoves (crossSign pos) 0 2 i, braidMoves (crossSign pos) 0 1 i]) i := by
  refine isStairs_of_layered (by norm_num) (by norm_num) (fun _ => rfl) (fun i => ?_)
    (fun i m hm => ?_) (braidLevel (crossSign pos)) (stairLayered_braidRight pos)
  · fin_cases i <;> norm_num (config := { decide := true }) [Curve.StairIn, braidMoves]
  · fin_cases i <;> cases pos <;>
      simp (config := { decide := true }) [braidMoves, crossSign] at hm <;>
      rcases hm with rfl | rfl | rfl <;> norm_num

/-- The left side of the braid relation: the tangle of three strands, in the box of width and
height `3`, in whose storeys, from the bottom to the top, the first two, the last two and again
the first two strands cross, the strand that moves to the right passing on the side of
`crossSign pos`. -/
noncomputable def braidLeft (pos : Bool) : TangleB 3 0 :=
  stairs (isStairs_braidLeft pos)

/-- The right side of the braid relation: the tangle of three strands, in the box of width and
height `3`, in whose storeys, from the bottom to the top, the last two, the first two and again
the last two strands cross, the strand that moves to the right passing on the side of
`crossSign pos`. -/
noncomputable def braidRight (pos : Bool) : TangleB 3 0 :=
  stairs (isStairs_braidRight pos)

/-- The two sides of the braid relation are fixed-end isotopic: the strand that always moves to
the right, the strand that moves to the left and then to the right or the other way round, and
the strand that always moves to the left lie in three layers. -/
theorem braidLeft_fixedEndIsotopic_braidRight (pos : Bool) :
    (braidLeft pos).FixedEndIsotopic (braidRight pos) := by
  refine fixedEndIsotopic_stairs _ _ (fun i => ?_) (braidLevel (crossSign pos)) (fun i => ?_)
    (fun i j hij => ?_) (stairLayered_braidLeft pos) (stairLayered_braidRight pos)
  · fin_cases i <;> norm_num (config := { decide := true }) [braidMoves]
  · fin_cases i <;> cases pos <;> norm_num [braidLevel, crossSign]
  · fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; cases pos <;> norm_num [braidLevel, crossSign] at hij)

/-- The oriented image of a tangle of three sideways strands. -/
theorem orientedCarrier_stairs_three {w : ℝ} {a : Fin 3 → ℝ} {m : Fin 3 → ℝ × ℝ}
    (h : IsStairs 1 w a fun i => [m i]) :
    (stairs h).orientedCarrier =
      curveRays (Curve.crossArc (a 0) (m 0).1 (m 0).2) (Icc 0 1) ∪
        curveRays (Curve.crossArc (a 1) (m 1).1 (m 1).2) (Icc 0 1) ∪
        curveRays (Curve.crossArc (a 2) (m 2).1 (m 2).2) (Icc 0 1) := by
  have e : ∀ i, curveRays (Curve.stairArc (a i) [m i]) (Icc 0 ((1 : ℕ) : ℝ)) =
      curveRays (Curve.crossArc (a i) (m i).1 (m i).2) (Icc 0 1) := fun i => by
    rw [Nat.cast_one, curveRays_stairArc_singleton]
  rw [orientedCarrier_stairs, iUnion_congr e]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, or_assoc]

/-- Moving a sideways strand sideways. -/
theorem Curve.crossArc_add (a d e c : ℝ) :
    (fun t => Curve.crossArc a d e t + (c, 0, 0)) = Curve.crossArc (a + c) d e := by
  funext t
  simp only [Curve.crossArc, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
  ring

/-- A vertical strand run upwards through a box of height `1` is a sideways strand that does
not move. -/
theorem Curve.strand_eq_crossArc (x : ℝ) : Curve.strand x 1 false = Curve.crossArc x 0 0 := by
  funext t
  simp [Curve.strand, Curve.crossArc]

/-- The oriented image of a crossing with a vertical strand to its right, all strands directed
upwards. -/
theorem orientedCarrier_crossing_tensor_strand (pos : Bool) {a c : ℕ} {A : TangleB a c}
    (hA : (crossing pos true true).IsTensor (strands [false]) A) :
    A.orientedCarrier =
      curveRays (Curve.crossArc (1 / 2) 1 (crossSign pos)) (Icc 0 1) ∪
        curveRays (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) (Icc 0 1) ∪
        curveRays (Curve.crossArc (5 / 2) 0 0) (Icc 0 1) := by
  have e0 : (crossing pos true true).arc 0 = Curve.crossArc (1 / 2) 1 (crossSign pos) := rfl
  have e1 : (crossing pos true true).arc 1 = Curve.crossArc (3 / 2) (-1) (-crossSign pos) := rfl
  have hw : (crossing pos true true).width = 2 := rfl
  have h5 : (1 / 2 : ℝ) + 2 = 5 / 2 := by norm_num
  have hf : ∀ S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), flipRays (!false) S = S := fun _ => rfl
  rw [hA.orientedCarrier_eq_union, orientedCarrier_of_two_arcs, e0, e1, hw,
    orientedCarrier_strands_singleton, hf, image_add_curveRays, Curve.strand_add,
    Curve.strand_eq_crossArc, h5]

/-- The oriented image of a vertical strand with a crossing to its right, all strands directed
upwards. -/
theorem orientedCarrier_strand_tensor_crossing (pos : Bool) {a c : ℕ} {B : TangleB a c}
    (hB : (strands [false]).IsTensor (crossing pos true true) B) :
    B.orientedCarrier =
      curveRays (Curve.crossArc (1 / 2) 0 0) (Icc 0 1) ∪
        curveRays (Curve.crossArc (3 / 2) 1 (crossSign pos)) (Icc 0 1) ∪
        curveRays (Curve.crossArc (5 / 2) (-1) (-crossSign pos)) (Icc 0 1) := by
  have e0 : (crossing pos true true).arc 0 = Curve.crossArc (1 / 2) 1 (crossSign pos) := rfl
  have e1 : (crossing pos true true).arc 1 = Curve.crossArc (3 / 2) (-1) (-crossSign pos) := rfl
  have h3 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  have h5 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
  have hf : ∀ S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), flipRays (!false) S = S := fun _ => rfl
  rw [hB.orientedCarrier_eq_union, orientedCarrier_of_two_arcs, e0, e1, strands_singleton_width,
    orientedCarrier_strands_singleton, hf, image_union, image_add_curveRays, image_add_curveRays,
    Curve.crossArc_add, Curve.crossArc_add, Curve.strand_eq_crossArc, h3, h5, union_assoc]

/-- The left side of the braid relation is a triple product: for a crossing with a vertical
strand to its right, `A`, and a vertical strand with a crossing to its right, `B`, it is a
product of some product of `A` and `B` with `A`. -/
theorem exists_isProduct_braidLeft (pos : Bool) {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} (hA : (crossing pos true true).IsTensor (strands [false]) A)
    (hB : (strands [false]).IsTensor (crossing pos true true) B) :
    ∃ P : TangleB 3 0, A.IsProduct B P ∧ P.IsProduct A (braidLeft pos) := by
  have hL := isStairs_braidLeft pos
  have hT : IsStairs (1 + 1) 3
      (fun i => (![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) i + (braidMoves (crossSign pos) 0 1 i).1)
      (fun i => braidMoves (crossSign pos) 0 2 i ::
        (fun i => [braidMoves (crossSign pos) 1 2 i]) i) := hL.tail two_pos
  have h1 := isProduct_stairs hL two_pos
  have h2 := isProduct_stairs hT one_pos
  have hAw : A.width = 3 := by
    rw [hA.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  have hBw : B.width = 3 := by
    rw [hB.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hAh : A.height = ((1 : ℕ) : ℝ) := hA.height_left.trans Nat.cast_one.symm
  have hBh : B.height = ((1 : ℕ) : ℝ) := hB.height_left.trans Nat.cast_one.symm
  refine ⟨stairs hT, ?_, ?_⟩
  · refine (isProduct_iff_of_eq hAw hAh ?_ hBw hBh ?_ rfl rfl rfl).2 h2
    · rw [orientedCarrier_crossing_tensor_strand pos hA, orientedCarrier_stairs_three]
      simp (config := { decide := true }) [braidMoves]
      norm_num
      ac_rfl
    · rw [orientedCarrier_strand_tensor_crossing pos hB, orientedCarrier_stairs_three]
      simp (config := { decide := true }) [braidMoves]
      norm_num
      ac_rfl
  · refine (isProduct_iff_of_eq rfl rfl rfl hAw hAh ?_ rfl rfl rfl).2 h1
    rw [orientedCarrier_crossing_tensor_strand pos hA, orientedCarrier_stairs_three]
    simp (config := { decide := true }) [braidMoves]

/-- The right side of the braid relation is a triple product: for a crossing with a vertical
strand to its right, `A`, and a vertical strand with a crossing to its right, `B`, it is a
product of some product of `B` and `A` with `B`. -/
theorem exists_isProduct_braidRight (pos : Bool) {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} (hA : (crossing pos true true).IsTensor (strands [false]) A)
    (hB : (strands [false]).IsTensor (crossing pos true true) B) :
    ∃ P : TangleB 3 0, B.IsProduct A P ∧ P.IsProduct B (braidRight pos) := by
  have hR := isStairs_braidRight pos
  have hT : IsStairs (1 + 1) 3
      (fun i => (![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) i + (braidMoves (crossSign pos) 1 2 i).1)
      (fun i => braidMoves (crossSign pos) 0 2 i ::
        (fun i => [braidMoves (crossSign pos) 0 1 i]) i) := hR.tail two_pos
  have h1 := isProduct_stairs hR two_pos
  have h2 := isProduct_stairs hT one_pos
  have hAw : A.width = 3 := by
    rw [hA.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  have hBw : B.width = 3 := by
    rw [hB.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hAh : A.height = ((1 : ℕ) : ℝ) := hA.height_left.trans Nat.cast_one.symm
  have hBh : B.height = ((1 : ℕ) : ℝ) := hB.height_left.trans Nat.cast_one.symm
  refine ⟨stairs hT, ?_, ?_⟩
  · refine (isProduct_iff_of_eq hBw hBh ?_ hAw hAh ?_ rfl rfl rfl).2 h2
    · rw [orientedCarrier_strand_tensor_crossing pos hB, orientedCarrier_stairs_three]
      simp (config := { decide := true }) [braidMoves]
      norm_num
      ac_rfl
    · rw [orientedCarrier_crossing_tensor_strand pos hA, orientedCarrier_stairs_three]
      simp (config := { decide := true }) [braidMoves]
      norm_num
      ac_rfl
  · refine (isProduct_iff_of_eq rfl rfl rfl hBw hBh ?_ rfl rfl rfl).2 h1
    rw [orientedCarrier_strand_tensor_crossing pos hB, orientedCarrier_stairs_three]
    simp (config := { decide := true }) [braidMoves]

/-- **The braid relation** `(X ⊗ id) · (id ⊗ X) · (X ⊗ id) = (id ⊗ X) · (X ⊗ id) · (id ⊗ X)`, the
third Reidemeister move, for `X = X₊` and for `X = X₋` with all strands directed upwards: for a
crossing with a vertical strand to its right, `A`, and a vertical strand with a crossing to its
right, `B`, every product of a product of `A` and `B` with `A` is fixed-end isotopic to every
product of a product of `B` and `A` with `B`. -/
theorem fixedEndIsotopic_of_isProduct_braid (pos : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {P : TangleB a₃ c₃} {P' : TangleB a₄ c₄}
    {Q Q' : TangleB 3 0} (hA : (crossing pos true true).IsTensor (strands [false]) A)
    (hB : (strands [false]).IsTensor (crossing pos true true) B) (hP : A.IsProduct B P)
    (hQ : P.IsProduct A Q) (hP' : B.IsProduct A P') (hQ' : P'.IsProduct B Q') :
    Q.FixedEndIsotopic Q' := by
  obtain ⟨P₀, hP₀, hQ₀⟩ := exists_isProduct_braidLeft pos hA hB
  obtain ⟨P₁, hP₁, hQ₁⟩ := exists_isProduct_braidRight pos hA hB
  have e := hP.unique hP₀
  have e' := hP'.unique hP₁
  have r : Q.IsReparam (braidLeft pos) := isReparam_iff_orientedCarrier_eq.2
    (((isProduct_iff_of_eq e.1 e.2.1 e.2.2 rfl rfl rfl rfl rfl rfl).1 hQ).unique hQ₀)
  have r' : Q'.IsReparam (braidRight pos) := isReparam_iff_orientedCarrier_eq.2
    (((isProduct_iff_of_eq e'.1 e'.2.1 e'.2.2 rfl rfl rfl rfl rfl rfl).1 hQ').unique hQ₁)
  exact r.fixedEndIsotopic.trans
    ((braidLeft_fixedEndIsotopic_braidRight pos).trans r'.fixedEndIsotopic.symm)

end TangleB
