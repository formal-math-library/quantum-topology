/-
Piecewise linear functions on the sides of the polygon that read the crossings of the glued side
pairs, and the identity between cyclic order and the symplectic form.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Tents on the sides of the polygon of a closed surface

The boundary of the `4 g`-gon is read by a parameter in `[0, 4 g)`.  The side pairs are
`k, k + 2` for `k ≡ 0, 1` modulo `4`.  The tent of such a `k` rises along the side `k`, is `1` on
the side `k + 1` and falls along the side `k + 2`; at glued parameters it changes by a whole
number.  The main identity `order_eq_neg_symplectic` says that the cyclic order of two glued pairs
of parameters is the symplectic product of the jumps of the tents at them.
-/

namespace Surface.PolygonIntersection

open Finset

/-- The symplectic form in the coordinates indexed by the side pairs `4 j`, `4 j + 1`. -/
def symplectic {R : Type*} [CommRing R] (g : ℕ) (a b : ℕ → R) : R :=
  ∑ j ∈ range g, (a (4 * j) * b (4 * j + 1) - a (4 * j + 1) * b (4 * j))

theorem symplectic_swap {R : Type*} [CommRing R] (g : ℕ) (a b : ℕ → R) :
    symplectic g b a = -symplectic g a b := by
  rw [symplectic, symplectic, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem symplectic_add_left {R : Type*} [CommRing R] (g : ℕ) (a a' b : ℕ → R) :
    symplectic g (a + a') b = symplectic g a b + symplectic g a' b := by
  rw [symplectic, symplectic, symplectic, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring

theorem symplectic_sub_left {R : Type*} [CommRing R] (g : ℕ) (a a' b : ℕ → R) :
    symplectic g (a - a') b = symplectic g a b - symplectic g a' b := by
  rw [symplectic, symplectic, symplectic, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

theorem symplectic_intCast {R : Type*} [CommRing R] (g : ℕ) (a b : ℕ → ℤ) :
    symplectic g (fun k => (a k : R)) (fun k => (b k : R)) = ((symplectic g a b : ℤ) : R) := by
  simp only [symplectic, Int.cast_sum, Int.cast_sub, Int.cast_mul]

/-- The tent of the side pair of `k`. -/
noncomputable def tent (k : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (min (x - k) (k + 3 - x)))

theorem continuous_tent (k : ℕ) : Continuous (tent k) :=
  continuous_const.max (continuous_const.min
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)))

theorem tent_eq_zero_of_le {k : ℕ} {x : ℝ} (h : x ≤ k) : tent k x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (sub_nonpos.2 h)))

theorem tent_eq_zero_of_ge {k : ℕ} {x : ℝ} (h : (k : ℝ) + 3 ≤ x) : tent k x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (sub_nonpos.2 h)))

theorem tent_eq_one {k : ℕ} {x : ℝ} (h : (k : ℝ) + 1 ≤ x) (h' : x ≤ k + 2) : tent k x = 1 := by
  rw [tent, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

/-- Two parameters are glued on the boundary of the polygon. -/
def Glued (g : ℕ) (u u' : ℝ) : Prop :=
  u = u' ∨ (∃ n n' : ℕ, u = n ∧ u' = n') ∨ ∃ k : ℕ, k < 4 * g ∧ k % 4 < 2 ∧ ∃ s : ℝ, 0 < s ∧
    s < 1 ∧ ((u = k + s ∧ u' = k + 3 - s) ∨ (u' = k + s ∧ u = k + 3 - s))

theorem Glued.symm {g : ℕ} {u u' : ℝ} (h : Glued g u u') : Glued g u' u := by
  obtain h | ⟨n, n', h, h'⟩ | ⟨k, hk, hk2, s, hs, hs', h⟩ := h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨n', n, h', h⟩)
  · exact Or.inr (Or.inr ⟨k, hk, hk2, s, hs, hs', h.symm⟩)

/-- The tent of `l` at a point of the side `k` minus that at the point glued to it
(`tent_sub_tent`). -/
def sideJump (k l : ℕ) : ℤ :=
  if l = k + 1 ∧ k % 4 = 0 then -1 else if k = l + 1 ∧ l % 4 = 0 then 1 else 0

theorem tent_sub_tent {k l : ℕ} (hk : k % 4 < 2) (hl : l % 4 < 2) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) : tent l (k + s) - tent l (k + 3 - s) = (sideJump k l : ℝ) := by
  unfold sideJump
  rcases lt_trichotomy l k with h | rfl | h
  · by_cases hl1 : k = l + 1
    · rw [if_neg (by omega), if_pos ⟨hl1, by omega⟩]
      have hkl : (k : ℝ) = l + 1 := by exact_mod_cast hl1
      rw [tent_eq_one (by linarith) (by linarith), tent_eq_zero_of_ge (by linarith)]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega)]
      have hkl : (l : ℝ) + 3 ≤ k := by exact_mod_cast (by omega : l + 3 ≤ k)
      rw [tent_eq_zero_of_ge (by linarith), tent_eq_zero_of_ge (by linarith)]
      norm_num
  · rw [if_neg (by omega), if_neg (by omega), Int.cast_zero, sub_eq_zero, tent, tent]
    rw [show min ((l : ℝ) + s - l) (l + 3 - (l + s)) = s by rw [min_eq_left] <;> linarith,
      show min ((l : ℝ) + 3 - s - l) (l + 3 - (l + 3 - s)) = s by rw [min_eq_right] <;> linarith]
  · by_cases hl1 : l = k + 1
    · rw [if_pos ⟨hl1, by omega⟩]
      have hkl : (l : ℝ) = k + 1 := by exact_mod_cast hl1
      rw [tent_eq_zero_of_le (by linarith), tent_eq_one (by linarith) (by linarith)]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega)]
      have hkl : (k : ℝ) + 3 ≤ l := by exact_mod_cast (by omega : k + 3 ≤ l)
      rw [tent_eq_zero_of_le (by linarith), tent_eq_zero_of_le (by linarith)]
      norm_num

/-- The tent at a corner is `0` or `1`. -/
theorem tent_natCast (k n : ℕ) :
    tent k n = ((if k + 1 ≤ n ∧ n ≤ k + 2 then 1 else 0 : ℤ) : ℝ) := by
  split_ifs with h
  · rw [Int.cast_one]
    exact tent_eq_one (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  · rw [Int.cast_zero]
    rcases not_and_or.1 h with h | h
    · exact tent_eq_zero_of_le (by exact_mod_cast (by omega : n ≤ k))
    · exact tent_eq_zero_of_ge (by exact_mod_cast (by omega : k + 3 ≤ n))

/-- At glued parameters each tent changes by a whole number. -/
theorem Glued.exists_int_tent_sub {g l : ℕ} (hl : l % 4 < 2) {u u' : ℝ} (h : Glued g u u') :
    ∃ d : ℤ, tent l u - tent l u' = d := by
  obtain rfl | ⟨n, n', rfl, rfl⟩ | ⟨k, hk, hk2, s, hs, hs', h⟩ := h
  · exact ⟨0, by simp⟩
  · exact ⟨_ - _, by rw [tent_natCast, tent_natCast, ← Int.cast_sub]⟩
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · exact ⟨_, tent_sub_tent hk2 hl hs hs'⟩
    · exact ⟨-sideJump k l, by
        rw [Int.cast_neg, ← tent_sub_tent hk2 hl hs hs']; ring⟩

/-- The symplectic product with the jumps at the pair of the side `k` reads the coordinate `k`. -/
theorem symplectic_sideJump {g k : ℕ} (hk : k < 4 * g) (hk2 : k % 4 < 2) (b : ℕ → ℝ) :
    symplectic g (fun l => (sideJump k l : ℝ)) b = b k := by
  unfold symplectic
  rw [sum_eq_single (k / 4)]
  · rcases (by omega : k % 4 = 0 ∨ k % 4 = 1) with h | h
    · have h4 : 4 * (k / 4) = k := by omega
      simp only [sideJump, h4]
      simp [h]
    · have h4 : 4 * (k / 4) + 1 = k := by omega
      simp [sideJump, h4]
      omega
  · intro j _ hj
    simp only [sideJump]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- `1` if `x < p`, else `0`. -/
noncomputable def step (x p : ℝ) : ℝ := if x < p then 1 else 0

theorem step_add_step {x p : ℝ} (h : x ≠ p) : step x p + step p x = 1 := by
  unfold step
  rcases h.lt_or_gt with h | h
  · rw [if_pos h, if_neg h.not_gt, add_zero]
  · rw [if_neg h.not_gt, if_pos h, zero_add]

/-- Between the two parameters of the pair of the side `k`, corrected by the tent of `k`, nothing
changes at other glued parameters. -/
theorem step_sub_tent_eq {g k : ℕ} (hk2 : k % 4 < 2) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u u' : ℝ} (h : Glued g u u') (hu : u ≠ k + s) (hu' : u ≠ k + 3 - s) :
    step (k + s) u - step (k + 3 - s) u - tent k u =
      step (k + s) u' - step (k + 3 - s) u' - tent k u' := by
  have hn : ∀ n : ℕ, step (k + s) n - step (k + 3 - s) n - tent k n = 0 := fun n => by
    rw [tent_natCast]
    unfold step
    have e1 : ((k : ℝ) + s < n) ↔ k + 1 ≤ n := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : (k : ℝ) < n := by linarith
        exact_mod_cast this
      · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
        linarith
    have e2 : ((k : ℝ) + 3 - s < n) ↔ k + 3 ≤ n := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : (k : ℝ) + 2 < n := by linarith
        have : k + 2 < n := by exact_mod_cast this
        omega
      · have : (k : ℝ) + 3 ≤ n := by exact_mod_cast h
        linarith
    simp only [e1, e2]
    split_ifs <;> first | omega | norm_num
  obtain rfl | ⟨n, n', rfl, rfl⟩ | ⟨l, hl, hl2, r, hr, hr', h⟩ := h
  · rfl
  · rw [hn, hn]
  · suffices key : l = k → r ≠ s →
        step (k + s) (l + r) - step (k + 3 - s) (l + r) - tent k (l + r) =
          step (k + s) (l + 3 - r) - step (k + 3 - s) (l + 3 - r) - tent k (l + 3 - r) by
      by_cases hlk : l = k
      · subst hlk
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
        · exact key rfl fun e => hu (by rw [e])
        · exact (key rfl fun e => hu' (by rw [e])).symm
      · have e := tent_sub_tent hl2 hk2 hr hr'
        unfold sideJump at e
        suffices step (k + s) (l + r) - step (k + 3 - s) (l + r) - tent k (l + r) =
            step (k + s) (l + 3 - r) - step (k + 3 - s) (l + 3 - r) - tent k (l + 3 - r) by
          obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
          · exact this
          · exact this.symm
        unfold step
        rcases lt_or_gt_of_ne hlk with hl' | hl'
        · by_cases hl1 : k = l + 1
          · rw [if_pos ⟨hl1, by omega⟩] at e
            have hkl : (k : ℝ) = l + 1 := by exact_mod_cast hl1
            rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith),
              if_neg (by linarith)]
            push_cast at e
            linarith
          · rw [if_neg (by omega), if_neg (by omega)] at e
            have hkl : (l : ℝ) + 3 ≤ k := by exact_mod_cast (by omega : l + 3 ≤ k)
            rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
              if_neg (by linarith)]
            push_cast at e
            linarith
        · by_cases hl1 : l = k + 1
          · rw [if_neg (by omega), if_pos ⟨hl1, by omega⟩] at e
            have hkl : (l : ℝ) = k + 1 := by exact_mod_cast hl1
            rw [if_pos (by linarith), if_neg (by linarith), if_pos (by linarith),
              if_pos (by linarith)]
            push_cast at e
            linarith
          · rw [if_neg (by omega), if_neg (by omega)] at e
            have hkl : (k : ℝ) + 3 ≤ l := by exact_mod_cast (by omega : k + 3 ≤ l)
            rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
              if_pos (by linarith)]
            push_cast at e
            linarith
    rintro rfl hrs
    have e := tent_sub_tent hl2 hl2 hr hr'
    rw [sideJump, if_neg (by omega), if_neg (by omega), Int.cast_zero] at e
    unfold step
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), if_pos (by linarith)]
      linarith
    · rw [if_pos (by linarith), if_neg (by linarith), if_pos (by linarith), if_neg (by linarith)]
      linarith

/-- The identity for one pair of a side. -/
private theorem order_eq_neg_symplectic_aux {g k : ℕ} (hk : k < 4 * g) (hk2 : k % 4 < 2)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {x x' p p' : ℝ}
    (hx : (x = k + s ∧ x' = k + 3 - s) ∨ (x' = k + s ∧ x = k + 3 - s)) (hp : Glued g p p')
    (h1 : p ≠ x) (h2 : p ≠ x') :
    step x' p - step x' p' - (step x p - step x p') =
      -symplectic g (fun l => tent l x - tent l x') (fun l => tent l p - tent l p') := by
  have hS : symplectic g (fun l => tent l (k + s) - tent l (k + 3 - s))
      (fun l => tent l p - tent l p') = tent k p - tent k p' := by
    rw [← symplectic_sideJump hk hk2 (fun l => tent l p - tent l p')]
    refine sum_congr rfl fun j _ => ?_
    simp only [tent_sub_tent hk2 (by omega : 4 * j % 4 < 2) hs hs',
      tent_sub_tent hk2 (by omega : (4 * j + 1) % 4 < 2) hs hs']
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hx
  · rw [hS]
    linarith [step_sub_tent_eq (g := g) hk2 hs hs' hp h1 h2]
  · have e : symplectic g (fun l => tent l (k + 3 - s) - tent l (k + s))
        (fun l => tent l p - tent l p') = -(tent k p - tent k p') := by
      rw [← hS, symplectic, symplectic, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    linarith [step_sub_tent_eq (g := g) hk2 hs hs' hp h2 h1]

/-- **Cyclic order and symplectic form.**  For two pairs of glued parameters in different
classes, the signed change of the order with `x'` and `x` from `p` to `p'` is minus the symplectic
product of the changes of the tents. -/
theorem order_eq_neg_symplectic {g : ℕ} {x x' p p' : ℝ} (hx : Glued g x x') (hp : Glued g p p')
    (h1 : p ≠ x) (h2 : p ≠ x') (h3 : p' ≠ x) (h4 : p' ≠ x')
    (hc : (∃ n : ℕ, x = n) → ¬∃ n : ℕ, p = n) :
    step x' p - step x' p' - (step x p - step x p') =
      -symplectic g (fun l => tent l x - tent l x') (fun l => tent l p - tent l p') := by
  obtain rfl | ⟨n, n', rfl, rfl⟩ | ⟨k, hk, hk2, s, hs, hs', hx'⟩ := hx
  · simp [symplectic]
  · obtain rfl | ⟨m, m', rfl, rfl⟩ | ⟨k, hk, hk2, s, hs, hs', hp'⟩ := hp
    · simp [symplectic]
    · exact absurd ⟨m, rfl⟩ (hc ⟨n, rfl⟩)
    · have key := order_eq_neg_symplectic_aux hk hk2 hs hs' hp'
        (Or.inr (Or.inl ⟨n, n', rfl, rfl⟩) : Glued g (n : ℝ) n') (Ne.symm h1) (Ne.symm h3)
      rw [symplectic_swap, neg_neg] at key
      linarith [step_add_step h1, step_add_step h2, step_add_step h3, step_add_step h4]
  · exact order_eq_neg_symplectic_aux hk hk2 hs hs' hx' hp h1 h2

end Surface.PolygonIntersection
