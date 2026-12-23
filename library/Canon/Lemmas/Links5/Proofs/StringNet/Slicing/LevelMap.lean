/-
Maps of the square that keep the height and carry given strands to others.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.KnotMap

/-!
# Moves of horizontal lines that carry strands to strands

Points on finitely many levels are joined by strands, which may meet at the levels. Two such systems
with the same combinatorics are carried to one another by a map that keeps the height, strictly
increasing on each level and affine between neighbouring strands.

## Main results

* `Links5.StringNet.exists_levelMap`: the map for finitely many levels.
* `Links5.StringNet.exists_slabMap`: the map for a slab with one event.
-/

open Set

namespace Links5.StringNet

open Canon (knotShift nodeInterp segmentFraction IsKnotPair)

/-- A change of variable with repeated knots is the interpolation through the distinct ones. -/
theorem knotShift_eq_nodeInterp {α : Type*} {N : ℕ} {s t : ℕ → α → ℝ} {y : α} {a : ℕ → ℕ}
    {c d : ℕ → ℝ} (h0 : a 0 = 0) (ha : ∀ j < N, a (j + 1) = a j ∨ a (j + 1) = a j + 1)
    (hs : ∀ j ≤ N, s j y = c (a j)) (ht : ∀ j ≤ N, t j y = d (a j)) (hd : d 0 = 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : knotShift N s t y x = nodeInterp c (a N) d x := by
  have key : ∀ k ≤ N, ∑ j ∈ Finset.range k,
      (t (j + 1) y - t j y) * segmentFraction (s j y) (s (j + 1) y) x =
        ∑ j ∈ Finset.range (a k), (d (j + 1) - d j) * segmentFraction (c j) (c (j + 1)) x := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), hs k (by omega), hs (k + 1) hk, ht k (by omega),
        ht (k + 1) hk]
      rcases ha k hk with e | e
      · simp [e]
      · rw [e, Finset.sum_range_succ]
  rw [knotShift, nodeInterp, key N le_rfl, hd, min_eq_right hx.1, max_eq_right (by linarith [hx.2])]
  ring

/-- The numbers `u 0 = 0 < u 1 < ⋯ < u (n + 1) = 1`: the ends of the interval and `n` points
inside. -/
structure IsLine (n : ℕ) (u : ℕ → ℝ) : Prop where
  /-- The first number is `0`. -/
  first : u 0 = 0
  /-- The last number is `1`. -/
  last : u (n + 1) = 1
  /-- The numbers increase. -/
  step : ∀ j ≤ n, u j < u (j + 1)

/-- **Moves of horizontal lines**: the strand number `j` of a system passes the level `L i` in the
point number `a i j` there. A map that keeps the height carries the points and strands of one
system to those of another. -/
theorem exists_levelMap {m N : ℕ} {L : ℕ → ℝ} (hm : 0 < m) (hL : ∀ i < m, L i < L (i + 1))
    {n : ℕ → ℕ} {a : ℕ → ℕ → ℕ} {c d : ℕ → ℕ → ℝ}
    (ha : ∀ i ≤ m, a i 0 = 0 ∧ a i N = n i + 1 ∧
      ∀ j < N, a i j ≤ n i ∧ (a i (j + 1) = a i j ∨ a i (j + 1) = a i j + 1))
    (hc : ∀ i ≤ m, IsLine (n i) (c i)) (hd : ∀ i ≤ m, IsLine (n i) (d i)) :
    ∃ κ : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => κ z.1 z.2) ∧
      (∀ y, StrictMono (κ y) ∧ κ y 0 = 0 ∧ κ y 1 = 1) ∧
      (∀ i ≤ m, EqOn (κ (L i)) (nodeInterp (c i) (n i + 1) (d i)) (Icc 0 1)) ∧
      ∀ i < m, ∀ j ≤ N, ∀ t ∈ Icc (0 : ℝ) 1, κ ((1 - t) * L (i + 1) + t * L i)
        ((1 - t) * c (i + 1) (a (i + 1) j) + t * c i (a i j)) =
          (1 - t) * d (i + 1) (a (i + 1) j) + t * d i (a i j) := by
  have h : IsKnotPair N (fun j => nodeInterp L m fun i => c i (a i j))
      fun j => nodeInterp L m fun i => d i (a i j) := by
    refine Canon.isKnotPair_nodeInterp (v := fun j i => c i (a i j)) (w := fun j i => d i (a i j))
      hm hL (fun i hi => ?_) (fun i hi => ?_) fun j hj i hi => ?_
    · simp only [(ha i hi).1, (hc i hi).first, (hd i hi).first, and_self]
    · simp only [(ha i hi).2.1, (hc i hi).last, (hd i hi).last, and_self]
    · obtain ⟨h1, e | e⟩ := (ha i hi).2.2 j hj
      · exact .inr ⟨by rw [e], by rw [e]⟩
      · exact .inl ⟨by rw [e]; exact (hc i hi).step _ h1, by rw [e]; exact (hd i hi).step _ h1⟩
  refine ⟨knotShift N (fun j => nodeInterp L m fun i => c i (a i j))
    fun j => nodeInterp L m fun i => d i (a i j), h.continuous_knotShift, fun y =>
    ⟨h.knotShift_strictMono y, ?_, ?_⟩, fun i hi x hx => ?_, fun i hi j hj t ht => ?_⟩
  · have := h.knotShift_knot y (Nat.zero_le N)
    rwa [(h.first y).1, (h.first y).2] at this
  · have := h.knotShift_knot y le_rfl
    rwa [(h.last y).1, (h.last y).2] at this
  · rw [← (ha i hi).2.1]
    exact knotShift_eq_nodeInterp (ha i hi).1 (fun j hj => ((ha i hi).2.2 j hj).2)
      (fun j _ => Canon.nodeInterp_node hm hL _ hi) (fun j _ => Canon.nodeInterp_node hm hL _ hi)
      (hd i hi).first hx
  · have h1 := sub_pos.2 (hL i hi)
    have h2 : (1 - t) * L (i + 1) + t * L i ∈ Icc (L i) (L (i + 1)) :=
      ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    have h3 : ((1 - t) * L (i + 1) + t * L i - L i) / (L (i + 1) - L i) = 1 - t := by
      field_simp
      ring
    have h4 : ∀ p q : ℝ, q + (p - q) * (1 - t) = (1 - t) * p + t * q := fun p q => by ring
    have h5 := h.knotShift_knot ((1 - t) * L (i + 1) + t * L i) hj
    rwa [Canon.nodeInterp_of_mem hL _ hi h2, Canon.nodeInterp_of_mem hL _ hi h2, h3, h4, h4] at h5

/-- The points `u` of the upper line and `v` of the lower line of a slab, with `l` strands on the
left and `r` strands on the right of an event at `x`, which `p` strands enter from above and `q`
strands leave. -/
structure IsEvent (l r p q : ℕ) (u v : ℕ → ℝ) (x : ℝ) : Prop where
  /-- The upper line. -/
  upper : IsLine (l + p + r) u
  /-- The lower line. -/
  lower : IsLine (l + q + r) v
  /-- The event is on the right of the strands on the left. -/
  left : (u l + v l) / 2 < x
  /-- The event is on the left of the strands on the right. -/
  right : x < (u (l + p + 1) + v (l + q + 1)) / 2

/-- The points of the line through the event of a slab. -/
theorem IsEvent.isLine {l r p q : ℕ} {u v : ℕ → ℝ} {x : ℝ} (h : IsEvent l r p q u v x) :
    IsLine (l + 1 + r) fun k => if k ≤ l then (u k + v k) / 2 else if k = l + 1 then x else
      (u (k - 1 + p) + v (k - 1 + q)) / 2 := by
  refine ⟨by simp [h.upper.first, h.lower.first], ?_, fun k hk => ?_⟩
  · have e1 : l + 1 + r + 1 - 1 + p = l + p + r + 1 := by omega
    have e2 : l + 1 + r + 1 - 1 + q = l + q + r + 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), e1, e2, h.upper.last, h.lower.last]
    norm_num
  · rcases lt_trichotomy k l with h1 | rfl | h1
    · rw [if_pos h1.le, if_pos (Nat.succ_le_of_lt h1)]
      linarith [h.upper.step k (by omega), h.lower.step k (by omega)]
    · rw [if_pos le_rfl, if_neg (by omega), if_pos rfl]
      exact h.left
    · rw [if_neg h1.not_ge, if_neg (by omega : ¬k + 1 ≤ l), if_neg (by omega : ¬k + 1 = l + 1)]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h1
      rw [show l + k + 1 + 1 - 1 + p = l + k + p + 1 by omega,
        show l + k + 1 + 1 - 1 + q = l + k + q + 1 by omega]
      rcases k with _ | k
      · rw [if_pos rfl]
        exact h.right
      · rw [if_neg (by omega), show l + (k + 1) + 1 - 1 + p = l + (k + 1) + p by omega,
          show l + (k + 1) + 1 - 1 + q = l + (k + 1) + q by omega]
        linarith [h.upper.step (l + (k + 1) + p) (by omega),
          h.lower.step (l + (k + 1) + q) (by omega)]

/-- **Moves of a slab**: a map that keeps the height carries one slab to another with as many
strands. It is the interpolation on the upper and on the lower line and affine along the strands
beside the event, those that leave it and those that enter it. -/
theorem exists_slabMap {l r p q : ℕ} {u v u' v' : ℕ → ℝ} {x x' : ℝ} (h : IsEvent l r p q u v x)
    (h' : IsEvent l r p q u' v' x') : ∃ κ : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => κ z.1 z.2) ∧
      (∀ y, StrictMono (κ y) ∧ κ y 0 = 0 ∧ κ y 1 = 1) ∧
      EqOn (κ 0) (nodeInterp v (l + q + r + 1) v') (Icc 0 1) ∧
      EqOn (κ (1 / 2)) (nodeInterp u (l + p + r + 1) u') (Icc 0 1) ∧ κ (1 / 4) x = x' ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i ≤ l, κ ((1 - t) / 2) ((1 - t) * u i + t * v i) = (1 - t) * u' i + t * v' i) ∧
        (∀ i ≤ r, κ ((1 - t) / 2) ((1 - t) * u (l + p + i + 1) + t * v (l + q + i + 1)) =
          (1 - t) * u' (l + p + i + 1) + t * v' (l + q + i + 1)) ∧
        (∀ i < q, κ ((1 - t) / 4) ((1 - t) * x + t * v (l + i + 1)) =
          (1 - t) * x' + t * v' (l + i + 1)) ∧
        ∀ i < p, κ ((2 - t) / 4) ((1 - t) * u (l + i + 1) + t * x) =
          (1 - t) * u' (l + i + 1) + t * x' := by
  -- the strands are numbered from left to right: those on the left, the event, those that enter it,
  -- those that leave it, those on the right; these are their numbers on the three lines
  let lo : ℕ → ℕ := fun j => if j ≤ l then j else max l (j - (p + 1))
  let mid : ℕ → ℕ := fun j => if j ≤ l then j else max (l + 1) (j - (p + q))
  let up : ℕ → ℕ := fun j => if j ≤ l then j else max (min (j - 1) (l + p)) (j - (q + 1))
  let line : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℕ → ℝ := fun u v x k => if k ≤ l then (u k + v k) / 2 else
    if k = l + 1 then x else (u (k - 1 + p) + v (k - 1 + q)) / 2
  obtain ⟨κ, h1, h2, h3, h4⟩ := exists_levelMap (m := 2) (N := l + p + q + r + 2)
    (L := fun k => (k : ℝ) / 4) two_pos (fun i _ => by push_cast; linarith)
    (n := fun k => if k = 0 then l + q + r else if k = 1 then l + 1 + r else l + p + r)
    (a := fun k => if k = 0 then lo else if k = 1 then mid else up)
    (c := fun k => if k = 0 then v else if k = 1 then line u v x else u)
    (d := fun k => if k = 0 then v' else if k = 1 then line u' v' x' else u') (fun k hk => by
      refine ⟨?_, ?_, fun j hj => ?_⟩
      all_goals
        interval_cases k
        all_goals
          simp only [lo, mid, up, if_true, if_false, one_ne_zero, two_ne_zero, OfNat.ofNat_ne_one]
          split_ifs <;> omega)
    (fun k hk => by interval_cases k; exacts [h.lower, h.isLine, h.upper])
    (fun k hk => by interval_cases k; exacts [h'.lower, h'.isLine, h'.upper])
  have hlow : ∀ j ≤ l + p + q + r + 2, ∀ t ∈ Icc (0 : ℝ) 1,
      κ ((1 - t) / 4) ((1 - t) * line u v x (mid j) + t * v (lo j)) =
        (1 - t) * line u' v' x' (mid j) + t * v' (lo j) := fun j hj t ht => by
    have := h4 0 two_pos j hj t ht
    rw [show (1 - t) * (((0 + 1 : ℕ) : ℝ) / 4) + t * (((0 : ℕ) : ℝ) / 4) = (1 - t) / 4 by
      push_cast; ring] at this
    exact this
  have hup : ∀ j ≤ l + p + q + r + 2, ∀ t ∈ Icc (0 : ℝ) 1,
      κ ((2 - t) / 4) ((1 - t) * u (up j) + t * line u v x (mid j)) =
        (1 - t) * u' (up j) + t * line u' v' x' (mid j) := fun j hj t ht => by
    have := h4 1 one_lt_two j hj t ht
    rw [show (1 - t) * (((1 + 1 : ℕ) : ℝ) / 4) + t * (((1 : ℕ) : ℝ) / 4) = (2 - t) / 4 by
      push_cast; ring] at this
    exact this
  -- a strand beside the event is straight
  have hmid : ∀ j ≤ l + p + q + r + 2,
      (∀ u v x, line u v x (mid j) = (u (up j) + v (lo j)) / 2) → ∀ t ∈ Icc (0 : ℝ) 1,
        κ ((1 - t) / 2) ((1 - t) * u (up j) + t * v (lo j)) =
          (1 - t) * u' (up j) + t * v' (lo j) := by
    intro j hj hc t ht
    have e : ∀ a b : ℝ, (1 - 2 * t) * a + 2 * t * ((a + b) / 2) = (1 - t) * a + t * b ∧
        (1 - (2 * t - 1)) * ((a + b) / 2) + (2 * t - 1) * b = (1 - t) * a + t * b := fun a b =>
      ⟨by ring, by ring⟩
    rcases le_total t (1 / 2) with h6 | h6
    · have := hup j hj (2 * t) ⟨by linarith [ht.1], by linarith⟩
      rw [hc, hc, (e _ _).1, (e _ _).1] at this
      rw [← this]
      ring_nf
    · have := hlow j hj (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      rw [hc, hc, (e _ _).2, (e _ _).2] at this
      rw [← this]
      ring_nf
  have hx : ∀ u v x, line u v x (l + 1) = x := by simp [line]
  have hr : ∀ i, lo (l + p + q + i + 2) = l + q + i + 1 ∧ mid (l + p + q + i + 2) = l + i + 2 ∧
      up (l + p + q + i + 2) = l + p + i + 1 := fun i => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [lo, mid, up] <;> split_ifs <;> omega
  have hq : ∀ i < q, lo (l + p + i + 2) = l + i + 1 ∧ mid (l + p + i + 2) = l + 1 := fun i hi => by
    refine ⟨?_, ?_⟩ <;> simp only [lo, mid] <;> split_ifs <;> omega
  have hp : ∀ i < p, up (l + i + 2) = l + i + 1 ∧ mid (l + i + 2) = l + 1 := fun i hi => by
    refine ⟨?_, ?_⟩ <;> simp only [up, mid] <;> split_ifs <;> omega
  refine ⟨κ, h1, h2, by simpa using h3 0 zero_le_two, ?_, ?_, fun t ht =>
    ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · have := h3 2 le_rfl
    rwa [show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num] at this
  · have := hlow (l + 1) (by omega) 0 (by simp)
    rw [show mid (l + 1) = l + 1 by simp [mid], hx, hx] at this
    simpa using this
  · have := hmid i (by omega) (fun u v x => by simp [lo, mid, up, line, hi]) t ht
    simpa [lo, up, hi] using this
  · have := hmid (l + p + q + i + 2) (by omega) (fun u v x => by
      simp only [(hr i).1, (hr i).2.1, (hr i).2.2, line]
      rw [if_neg (by omega), if_neg (by omega), show l + i + 2 - 1 + p = l + p + i + 1 by omega,
        show l + i + 2 - 1 + q = l + q + i + 1 by omega]) t ht
    rwa [(hr i).1, (hr i).2.2] at this
  · have := hlow (l + p + i + 2) (by omega) t ht
    rwa [(hq i hi).1, (hq i hi).2, hx, hx] at this
  · have := hup (l + i + 2) (by omega) t ht
    rwa [(hp i hi).1, (hp i hi).2, hx, hx] at this

end Links5.StringNet
