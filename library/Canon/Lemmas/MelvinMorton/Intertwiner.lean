/-
The raising operator of quantum sl(2) commutes with the Verma-type state sum of a braid word.

Lemma-level file: no notion of the library is defined here.  For a word of crossings at
adjacent positions the amplitudes commute with the raising operator of the tensor product
(`raiseSum_amp`); taking the partial trace over all positions but the first shows that the
partial traces at the labels `a` and `a + 1` of the first position agree up to boundary terms
of the box (`traceAt_succ_sub`), which are small for a word whose permutation is a single
cycle (`traceAt_succ_sub_mem`).
-/
import Canon.Lemmas.MelvinMorton.Filtration
import Canon.Lemmas.MelvinMorton.WeightIdentities

namespace MelvinMorton

open Finset

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The labelling `s` with the label at position `i` raised by one. -/
def raise (s : Fin m → ℕ) (i : Fin m) : Fin m → ℕ := Function.update s i (s i + 1)

/-- The sum of the labels at the positions to the right of `i`. -/
def sumAbove (s : Fin m → ℕ) (i : Fin m) : ℕ := ∑ j, if i < j then s j else 0

/-- The coefficient with which the raising operator of quantum `sl(2)` on a tensor product
raises the label at position `i`: `(Q ^ (s i + 1) - 1) * Q ^ (∑ j > i, s j)`. -/
def raiseCoeff (Q : R) (s : Fin m → ℕ) (i : Fin m) : R :=
  (Q ^ (s i + 1) - 1) * Q ^ sumAbove s i

/-- The raising operator applied before a function `g` of the labelling. -/
def raiseSum (Q : R) (g : (Fin m → ℕ) → R) (s : Fin m → ℕ) : R :=
  ∑ i, raiseCoeff Q s i * g (raise s i)

/-- A labelling with new labels `a`, `b` at two positions `p`, `q`. -/
def set2 (s : Fin m → ℕ) (p q : Fin m) (a b : ℕ) : Fin m → ℕ :=
  Function.update (Function.update s p a) q b

/-- The label at the first changed position. -/
theorem set2_left {p q : Fin m} (hpq : p ≠ q) (s : Fin m → ℕ) (a b : ℕ) :
    set2 s p q a b p = a := by
  simp [set2, Function.update_of_ne hpq]

/-- The label at the second changed position. -/
theorem set2_right (p q : Fin m) (s : Fin m → ℕ) (a b : ℕ) : set2 s p q a b q = b := by
  simp [set2]

/-- The labels at the other positions are not changed. -/
theorem set2_of_ne {p q i : Fin m} (hp : i ≠ p) (hq : i ≠ q) (s : Fin m → ℕ) (a b : ℕ) :
    set2 s p q a b i = s i := by
  simp [set2, Function.update_of_ne hp, Function.update_of_ne hq]

/-- Changing the labels at the same two positions twice keeps the last change. -/
theorem set2_set2 {p q : Fin m} (hpq : p ≠ q) (s : Fin m → ℕ) (a b a' b' : ℕ) :
    set2 (set2 s p q a b) p q a' b' = set2 s p q a' b' := by
  funext i
  by_cases hq : i = q
  · subst hq; simp [set2]
  · by_cases hp : i = p
    · subst hp; simp [set2, Function.update_of_ne hq]
    · simp [set2, Function.update_of_ne hq, Function.update_of_ne hp]

/-- Putting the old labels at two positions does not change the labelling. -/
theorem set2_self {p q : Fin m} (hpq : p ≠ q) (s : Fin m → ℕ) : set2 s p q (s p) (s q) = s := by
  funext i
  by_cases hq : i = q
  · subst hq; simp [set2]
  · by_cases hp : i = p
    · subst hp; simp [set2, Function.update_of_ne hq]
    · simp [set2, Function.update_of_ne hq]

/-- Raising the label at the first changed position. -/
theorem raise_set2_left {p q : Fin m} (hpq : p ≠ q) (s : Fin m → ℕ) (a b : ℕ) :
    raise (set2 s p q a b) p = set2 s p q (a + 1) b := by
  funext i
  by_cases hq : i = q
  · subst hq; simp [raise, set2, Function.update_of_ne (Ne.symm hpq)]
  · by_cases hp : i = p
    · subst hp; simp [raise, set2, Function.update_of_ne hq]
    · simp [raise, set2, Function.update_of_ne hq, Function.update_of_ne hp]

/-- Raising the label at the second changed position. -/
theorem raise_set2_right {p q : Fin m} (hpq : p ≠ q) (s : Fin m → ℕ) (a b : ℕ) :
    raise (set2 s p q a b) q = set2 s p q a (b + 1) := by
  funext i
  by_cases hq : i = q
  · subst hq; simp [raise, set2]
  · by_cases hp : i = p
    · subst hp; simp [raise, set2, Function.update_of_ne hq]
    · simp [raise, set2, Function.update_of_ne hq, Function.update_of_ne hp]

/-- Raising the label at another position commutes with the change at two positions. -/
theorem raise_set2_of_ne {p q i : Fin m} (hp : i ≠ p) (hq : i ≠ q) (s : Fin m → ℕ) (a b : ℕ) :
    raise (set2 s p q a b) i = set2 (raise s i) p q a b := by
  funext j
  by_cases hjq : j = q
  · subst hjq; simp [raise, set2, Function.update_of_ne (Ne.symm hq)]
  · by_cases hjp : j = p
    · subst hjp; simp [raise, set2, Function.update_of_ne hjq, Function.update_of_ne (Ne.symm hp)]
    · by_cases hji : j = i
      · subst hji; simp [raise, set2, Function.update_of_ne hjq, Function.update_of_ne hjp]
      · simp [raise, set2, Function.update_of_ne hjq, Function.update_of_ne hjp,
          Function.update_of_ne hji]

/-- The sum of the labels to the right of a position does not see an exchange of units between
two positions that lie on the same side of it. -/
theorem sumAbove_set2_of_ne {p q i : Fin m} (hpq : p ≠ q) (h : i < p ↔ i < q)
    (s : Fin m → ℕ) (a b : ℕ) (hab : a + b = s p + s q) :
    sumAbove (set2 s p q a b) i = sumAbove s i := by
  unfold sumAbove
  have hsub : ({p, q} : Finset (Fin m)) ⊆ univ := subset_univ _
  rw [← sum_sdiff hsub, ← sum_sdiff (s₁ := ({p, q} : Finset (Fin m))) hsub, sum_pair hpq,
    sum_pair hpq, set2_left hpq, set2_right]
  have hrest : ∀ j ∈ univ \ ({p, q} : Finset (Fin m)),
      (if i < j then set2 s p q a b j else 0) = if i < j then s j else 0 := by
    intro j hj
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hj
    rw [set2_of_ne hj.1 hj.2]
  rw [sum_congr rfl hrest]
  congr 1
  by_cases hip : i < p
  · rw [if_pos hip, if_pos (h.mp hip), if_pos hip, if_pos (h.mp hip)]
    exact hab
  · rw [if_neg hip, if_neg (fun hq => hip (h.mpr hq)), if_neg hip,
      if_neg (fun hq => hip (h.mpr hq))]

/-- The two-strand form of the commutation of a positive crossing with the raising operator:
`G j` stands for a function of the labelling with labels `l + j`, `k + 1 - j` at the two
positions, `ρ` for the sum of the labels to the right. -/
theorem sum_wpos_intertwine (t Q : Rˣ) (k l ρ : ℕ) (G : ℕ → R) :
    (((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ)) *
          ∑ n ∈ range (k + 1 + 1), wpos t Q (k + 1) l n * G n +
        (((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ) *
          ∑ n ∈ range (k + 1), wpos t Q k (l + 1) n * G (n + 1) =
      ∑ n ∈ range (k + 1), wpos t Q k l n *
        ((((Q : R) ^ (l + n + 1) - 1) * (Q : R) ^ (k - n + ρ)) * G (n + 1) +
          (((Q : R) ^ (k - n + 1) - 1) * (Q : R) ^ ρ) * G n) := by
  have hR : ∑ n ∈ range (k + 1), wpos t Q k l n * ((((Q : R) ^ (k - n + 1) - 1) * (Q : R) ^ ρ) * G n)
      = wpos t Q k l 0 * ((((Q : R) ^ (k + 1) - 1) * (Q : R) ^ ρ) * G 0) +
        ∑ n ∈ range (k + 1), wpos t Q k l (n + 1) * ((((Q : R) ^ (k - n) - 1) * (Q : R) ^ ρ) *
          G (n + 1)) := by
    rw [sum_range_succ' _ k, sum_range_succ _ k]
    have hz : wpos t Q k l (k + 1) * ((((Q : R) ^ (k - k) - 1) * (Q : R) ^ ρ) * G (k + 1)) = 0 := by
      rw [Nat.sub_self, pow_zero, sub_self, zero_mul, zero_mul, mul_zero]
    rw [hz, add_zero, add_comm]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hn' : n + 1 ≤ k := by have := mem_range.mp hn; omega
    have h1 : k - (n + 1) + 1 = k - n := by omega
    rw [h1]
  simp only [mul_add, sum_add_distrib]
  rw [hR, sum_range_succ' _ (k + 1), mul_add, mul_sum, mul_sum]
  have h0 := wpos_intertwine_zero t Q k l
  have hterm : ∀ n ∈ range (k + 1),
      ((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ) * (wpos t Q (k + 1) l (n + 1) * G (n + 1)) +
        ((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ * (wpos t Q k (l + 1) n * G (n + 1)) =
      wpos t Q k l n * (((Q : R) ^ (l + n + 1) - 1) * (Q : R) ^ (k - n + ρ) * G (n + 1)) +
        wpos t Q k l (n + 1) * (((Q : R) ^ (k - n) - 1) * (Q : R) ^ ρ * G (n + 1)) := by
    intro n hn
    have hn' : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have h := wpos_intertwine_succ t Q k l n hn'
    rw [pow_add (Q : R) l ρ, pow_add (Q : R) (k - n) ρ]
    linear_combination ((Q : R) ^ ρ * G (n + 1)) * h
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib, sum_add_distrib] at hsum
  rw [pow_add (Q : R) l ρ] at hsum ⊢
  linear_combination hsum + ((Q : R) ^ ρ * G 0) * h0

/-- The two-strand form of the commutation of a negative crossing with the raising operator:
`G j` stands for a function of the labelling with labels `l + 1 - j`, `k + j` at the two
positions, `ρ` for the sum of the labels to the right. -/
theorem sum_wneg_intertwine (t Q : Rˣ) (k l ρ : ℕ) (G : ℕ → R) :
    (((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ)) *
          ∑ n ∈ range (l + 1), wneg t Q (k + 1) l n * G (n + 1) +
        (((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ) *
          ∑ n ∈ range (l + 1 + 1), wneg t Q k (l + 1) n * G n =
      ∑ n ∈ range (l + 1), wneg t Q k l n *
        ((((Q : R) ^ (l - n + 1) - 1) * (Q : R) ^ (k + n + ρ)) * G n +
          (((Q : R) ^ (k + n + 1) - 1) * (Q : R) ^ ρ) * G (n + 1)) := by
  have hR : ∑ n ∈ range (l + 1), wneg t Q k l n *
        ((((Q : R) ^ (l - n + 1) - 1) * (Q : R) ^ (k + n + ρ)) * G n)
      = wneg t Q k l 0 * ((((Q : R) ^ (l + 1) - 1) * (Q : R) ^ (k + ρ)) * G 0) +
        ∑ n ∈ range (l + 1), wneg t Q k l (n + 1) *
          ((((Q : R) ^ (l - n) - 1) * (Q : R) ^ (k + n + 1 + ρ)) * G (n + 1)) := by
    rw [sum_range_succ' _ l, sum_range_succ _ l]
    have hz : wneg t Q k l (l + 1) *
        ((((Q : R) ^ (l - l) - 1) * (Q : R) ^ (k + l + 1 + ρ)) * G (l + 1)) = 0 := by
      rw [Nat.sub_self, pow_zero, sub_self, zero_mul, zero_mul, mul_zero]
    rw [hz]
    simp only [add_zero, Nat.sub_zero]
    rw [add_comm]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun n hn => ?_)
    have hn' : n + 1 ≤ l := by have := mem_range.mp hn; omega
    have h1 : l - (n + 1) + 1 = l - n := by omega
    rw [h1]
    rfl
  simp only [mul_add, sum_add_distrib]
  rw [hR, sum_range_succ' _ (l + 1), mul_add, mul_sum, mul_sum]
  have h0 := wneg_intertwine_zero t Q k l
  have hterm : ∀ n ∈ range (l + 1),
      ((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ) * (wneg t Q (k + 1) l n * G (n + 1)) +
        ((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ * (wneg t Q k (l + 1) (n + 1) * G (n + 1)) =
      wneg t Q k l (n + 1) * (((Q : R) ^ (l - n) - 1) * (Q : R) ^ (k + n + 1 + ρ) * G (n + 1)) +
        wneg t Q k l n * (((Q : R) ^ (k + n + 1) - 1) * (Q : R) ^ ρ * G (n + 1)) := by
    intro n hn
    have hn' : n ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have h := wneg_intertwine_succ t Q k l n hn'
    rw [pow_add (Q : R) l ρ, pow_add (Q : R) (k + n + 1) ρ]
    linear_combination ((Q : R) ^ ρ * G (n + 1)) * h
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib, sum_add_distrib] at hsum
  rw [pow_add (Q : R) l ρ] at hsum ⊢
  rw [pow_add (Q : R) k ρ]
  linear_combination hsum + ((Q : R) ^ ρ * G 0) * h0


/-- For adjacent positions `p`, `q = p + 1`: the sum of the labels to the right of `q` does not
see the labels at `p` and `q`. -/
theorem sumAbove_set2_right {p q : Fin m} (hq : q.val = p.val + 1) (s : Fin m → ℕ) (a b : ℕ) :
    sumAbove (set2 s p q a b) q = sumAbove s q := by
  unfold sumAbove
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : q < j
  · have h1 : j ≠ q := ne_of_gt hj
    have h2 : j ≠ p := by
      intro h
      rw [h, Fin.lt_def] at hj
      omega
    rw [if_pos hj, if_pos hj, set2_of_ne h2 h1]
  · rw [if_neg hj, if_neg hj]

/-- For adjacent positions `p`, `q = p + 1`: the sum of the labels to the right of `p` is the
label at `q` plus the sum of the labels to the right of `q`. -/
theorem sumAbove_set2_left {p q : Fin m} (hq : q.val = p.val + 1) (s : Fin m → ℕ) (a b : ℕ) :
    sumAbove (set2 s p q a b) p = b + sumAbove s q := by
  unfold sumAbove
  rw [← add_sum_erase univ _ (mem_univ q), ← add_sum_erase univ (fun j => if q < j then s j else 0)
    (mem_univ q)]
  have hpq : p < q := by rw [Fin.lt_def]; omega
  rw [if_pos hpq, set2_right, if_neg (lt_irrefl q), zero_add]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h1 : j ≠ q := (mem_erase.mp hj).1
  by_cases hj' : q < j
  · have h2 : j ≠ p := by
      intro h
      rw [h, Fin.lt_def] at hj'
      omega
    rw [if_pos hj', if_pos (lt_trans hpq hj'), set2_of_ne h2 h1]
  · have h3 : ¬ p < j := by
      intro h
      apply hj'
      rw [Fin.lt_def] at h ⊢
      have : j.val ≠ q.val := fun h' => h1 (Fin.ext h')
      omega
    rw [if_neg hj', if_neg h3]

/-- The coefficient of the raising operator at the left one of two adjacent positions. -/
theorem raiseCoeff_set2_left {p q : Fin m} (hq : q.val = p.val + 1) (Q : R) (s : Fin m → ℕ)
    (a b : ℕ) :
    raiseCoeff Q (set2 s p q a b) p = (Q ^ (a + 1) - 1) * Q ^ (b + sumAbove s q) := by
  have hpq : p ≠ q := fun h => by rw [h] at hq; omega
  rw [raiseCoeff, set2_left hpq, sumAbove_set2_left hq]

/-- The coefficient of the raising operator at the right one of two adjacent positions. -/
theorem raiseCoeff_set2_right {p q : Fin m} (hq : q.val = p.val + 1) (Q : R) (s : Fin m → ℕ)
    (a b : ℕ) :
    raiseCoeff Q (set2 s p q a b) q = (Q ^ (b + 1) - 1) * Q ^ sumAbove s q := by
  rw [raiseCoeff, set2_right, sumAbove_set2_right hq]

/-- The coefficient of the raising operator at a position other than the adjacent positions
`p`, `q` does not change when units are exchanged between `p` and `q`. -/
theorem raiseCoeff_set2_of_ne {p q i : Fin m} (hq : q.val = p.val + 1) (hip : i ≠ p)
    (hiq : i ≠ q) (Q : R) (s : Fin m → ℕ) (a b : ℕ) (hab : a + b = s p + s q) :
    raiseCoeff Q (set2 s p q a b) i = raiseCoeff Q s i := by
  have hpq : p ≠ q := fun h => by rw [h] at hq; omega
  have h : i < p ↔ i < q := by
    have h1 : i.val ≠ p.val := fun h' => hip (Fin.ext h')
    have h2 : i.val ≠ q.val := fun h' => hiq (Fin.ext h')
    rw [Fin.lt_def, Fin.lt_def]
    omega
  rw [raiseCoeff, raiseCoeff, set2_of_ne hip hiq, sumAbove_set2_of_ne hpq h s a b hab]

/-- A sum over all positions, split at two positions. -/
theorem sum_eq_add_add_sum_sdiff {p q : Fin m} (hpq : p ≠ q) (f : Fin m → R) :
    ∑ i, f i = f p + f q + ∑ i ∈ univ \ ({p, q} : Finset (Fin m)), f i := by
  rw [← sum_sdiff (subset_univ ({p, q} : Finset (Fin m))), sum_pair hpq, add_comm]

/-- The operator of a positive crossing at adjacent positions commutes with the raising
operator. -/
theorem raiseSum_crossing_pos (t Q : Rˣ) (c : Crossing (Fin m))
    (hc : c.right.val = c.left.val + 1) (hpos : c.pos = true) (g : (Fin m → ℕ) → R)
    (s : Fin m → ℕ) :
    raiseSum (Q : R)
        (fun s₁ => ∑ n ∈ range (c.bound s₁ + 1), c.weight t Q s₁ n * g (c.move s₁ n)) s =
      ∑ n ∈ range (c.bound s + 1), c.weight t Q s n * raiseSum (Q : R) g (c.move s n) := by
  have hpq : c.left ≠ c.right := c.ne
  have hbound : ∀ s₁ : Fin m → ℕ, c.bound s₁ = s₁ c.left := fun s₁ => by
    rw [Crossing.bound, if_pos hpos]
  have hweight : ∀ (s₁ : Fin m → ℕ) (n : ℕ),
      c.weight t Q s₁ n = wpos t Q (s₁ c.left) (s₁ c.right) n := fun s₁ n => by
    rw [Crossing.weight_eq, if_pos hpos]
  have hmove : ∀ (s₁ : Fin m → ℕ) (n : ℕ),
      c.move s₁ n = set2 s₁ c.left c.right (s₁ c.right + n) (s₁ c.left - n) := fun s₁ n => by
    rw [Crossing.move, if_pos hpos, set2]
  set p := c.left with hp
  set q := c.right with hq
  set k := s p with hk
  set l := s q with hl
  set ρ := sumAbove s q with hρ
  set G : ℕ → R := fun j => g (set2 s p q (l + j) (k + 1 - j)) with hG
  have hraise_p : raise s p = set2 s p q (k + 1) l := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raise_set2_left hpq]
  have hraise_q : raise s q = set2 s p q k (l + 1) := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raise_set2_right hpq]
  have hrc_p : raiseCoeff (Q : R) s p = ((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ) := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raiseCoeff_set2_left hc]
  have hrc_q : raiseCoeff (Q : R) s q = ((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raiseCoeff_set2_right hc]
  unfold raiseSum
  rw [sum_eq_add_add_sum_sdiff hpq]
  simp only [hbound, hweight, hmove]
  -- the two positions of the crossing
  have h1 : raiseCoeff (Q : R) s p * ∑ n ∈ range (raise s p p + 1),
        wpos t Q (raise s p p) (raise s p q) n *
          g (set2 (raise s p) p q (raise s p q + n) (raise s p p - n)) =
      (((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ)) *
        ∑ n ∈ range (k + 1 + 1), wpos t Q (k + 1) l n * G n := by
    rw [hrc_p, hraise_p, set2_left hpq, set2_right]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [set2_set2 hpq]
  have h2 : raiseCoeff (Q : R) s q * ∑ n ∈ range (raise s q p + 1),
        wpos t Q (raise s q p) (raise s q q) n *
          g (set2 (raise s q) p q (raise s q q + n) (raise s q p - n)) =
      (((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ) *
        ∑ n ∈ range (k + 1), wpos t Q k (l + 1) n * G (n + 1) := by
    rw [hrc_q, hraise_q, set2_left hpq, set2_right]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [set2_set2 hpq, hG]
    have e1 : l + 1 + n = l + (n + 1) := by omega
    have e2 : k - n = k + 1 - (n + 1) := by omega
    rw [e1, e2]
  -- the other positions
  have h3 : ∀ i ∈ univ \ ({p, q} : Finset (Fin m)),
      raiseCoeff (Q : R) s i * ∑ n ∈ range (raise s i p + 1),
        wpos t Q (raise s i p) (raise s i q) n *
          g (set2 (raise s i) p q (raise s i q + n) (raise s i p - n)) =
      ∑ n ∈ range (k + 1), wpos t Q k l n *
        (raiseCoeff (Q : R) (set2 s p q (l + n) (k - n)) i *
          g (raise (set2 s p q (l + n) (k - n)) i)) := by
    intro i hi
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hi
    have e1 : raise s i p = k := by
      rw [raise, Function.update_of_ne (Ne.symm hi.1)]
    have e2 : raise s i q = l := by
      rw [raise, Function.update_of_ne (Ne.symm hi.2)]
    rw [e1, e2, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
    rw [raiseCoeff_set2_of_ne hc hi.1 hi.2 (Q : R) s _ _ (by omega), raise_set2_of_ne hi.1 hi.2]
    ring
  rw [h1, h2, sum_congr rfl h3, sum_comm, sum_wpos_intertwine t Q k l ρ G, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have hGn : G n = g (set2 s p q (l + n) (k - n + 1)) := by
    have e : k + 1 - n = k - n + 1 := by omega
    simp only [hG, e]
  have hGn1 : G (n + 1) = g (set2 s p q (l + n + 1) (k - n)) := by
    have e1 : l + (n + 1) = l + n + 1 := by omega
    have e2 : k + 1 - (n + 1) = k - n := by omega
    simp only [hG, e1, e2]
  rw [sum_eq_add_add_sum_sdiff hpq (fun i => raiseCoeff (Q : R) (set2 s p q (l + n) (k - n)) i *
    g (raise (set2 s p q (l + n) (k - n)) i)), raiseCoeff_set2_left hc, raiseCoeff_set2_right hc,
    raise_set2_left hpq, raise_set2_right hpq, hGn, hGn1, ← mul_sum]
  ring

/-- The operator of a negative crossing at adjacent positions commutes with the raising
operator. -/
theorem raiseSum_crossing_neg (t Q : Rˣ) (c : Crossing (Fin m))
    (hc : c.right.val = c.left.val + 1) (hpos : c.pos = false) (g : (Fin m → ℕ) → R)
    (s : Fin m → ℕ) :
    raiseSum (Q : R)
        (fun s₁ => ∑ n ∈ range (c.bound s₁ + 1), c.weight t Q s₁ n * g (c.move s₁ n)) s =
      ∑ n ∈ range (c.bound s + 1), c.weight t Q s n * raiseSum (Q : R) g (c.move s n) := by
  have hpq : c.left ≠ c.right := c.ne
  have hbound : ∀ s₁ : Fin m → ℕ, c.bound s₁ = s₁ c.right := fun s₁ => by
    rw [Crossing.bound, if_neg (by simp [hpos])]
  have hweight : ∀ (s₁ : Fin m → ℕ) (n : ℕ),
      c.weight t Q s₁ n = wneg t Q (s₁ c.left) (s₁ c.right) n := fun s₁ n => by
    rw [Crossing.weight_eq, if_neg (by simp [hpos])]
  have hmove : ∀ (s₁ : Fin m → ℕ) (n : ℕ),
      c.move s₁ n = set2 s₁ c.left c.right (s₁ c.right - n) (s₁ c.left + n) := fun s₁ n => by
    rw [Crossing.move, if_neg (by simp [hpos]), set2]
  set p := c.left with hp
  set q := c.right with hq
  set k := s p with hk
  set l := s q with hl
  set ρ := sumAbove s q with hρ
  set G : ℕ → R := fun j => g (set2 s p q (l + 1 - j) (k + j)) with hG
  have hraise_p : raise s p = set2 s p q (k + 1) l := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raise_set2_left hpq]
  have hraise_q : raise s q = set2 s p q k (l + 1) := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raise_set2_right hpq]
  have hrc_p : raiseCoeff (Q : R) s p = ((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ) := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raiseCoeff_set2_left hc]
  have hrc_q : raiseCoeff (Q : R) s q = ((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ := by
    conv_lhs => rw [← set2_self hpq s]
    rw [raiseCoeff_set2_right hc]
  unfold raiseSum
  rw [sum_eq_add_add_sum_sdiff hpq]
  simp only [hbound, hweight, hmove]
  -- the two positions of the crossing
  have h1 : raiseCoeff (Q : R) s p * ∑ n ∈ range (raise s p q + 1),
        wneg t Q (raise s p p) (raise s p q) n *
          g (set2 (raise s p) p q (raise s p q - n) (raise s p p + n)) =
      (((Q : R) ^ (k + 1) - 1) * (Q : R) ^ (l + ρ)) *
        ∑ n ∈ range (l + 1), wneg t Q (k + 1) l n * G (n + 1) := by
    rw [hrc_p, hraise_p, set2_left hpq, set2_right]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [set2_set2 hpq, hG]
    have e1 : l - n = l + 1 - (n + 1) := by omega
    have e2 : k + 1 + n = k + (n + 1) := by omega
    rw [e1, e2]
  have h2 : raiseCoeff (Q : R) s q * ∑ n ∈ range (raise s q q + 1),
        wneg t Q (raise s q p) (raise s q q) n *
          g (set2 (raise s q) p q (raise s q q - n) (raise s q p + n)) =
      (((Q : R) ^ (l + 1) - 1) * (Q : R) ^ ρ) *
        ∑ n ∈ range (l + 1 + 1), wneg t Q k (l + 1) n * G n := by
    rw [hrc_q, hraise_q, set2_left hpq, set2_right]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [set2_set2 hpq]
  -- the other positions
  have h3 : ∀ i ∈ univ \ ({p, q} : Finset (Fin m)),
      raiseCoeff (Q : R) s i * ∑ n ∈ range (raise s i q + 1),
        wneg t Q (raise s i p) (raise s i q) n *
          g (set2 (raise s i) p q (raise s i q - n) (raise s i p + n)) =
      ∑ n ∈ range (l + 1), wneg t Q k l n *
        (raiseCoeff (Q : R) (set2 s p q (l - n) (k + n)) i *
          g (raise (set2 s p q (l - n) (k + n)) i)) := by
    intro i hi
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hi
    have e1 : raise s i p = k := by
      rw [raise, Function.update_of_ne (Ne.symm hi.1)]
    have e2 : raise s i q = l := by
      rw [raise, Function.update_of_ne (Ne.symm hi.2)]
    rw [e1, e2, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hn)
    rw [raiseCoeff_set2_of_ne hc hi.1 hi.2 (Q : R) s _ _ (by omega), raise_set2_of_ne hi.1 hi.2]
    ring
  rw [h1, h2, sum_congr rfl h3, sum_comm, sum_wneg_intertwine t Q k l ρ G, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have hGn : G n = g (set2 s p q (l - n + 1) (k + n)) := by
    have e : l + 1 - n = l - n + 1 := by omega
    simp only [hG, e]
  have hGn1 : G (n + 1) = g (set2 s p q (l - n) (k + n + 1)) := by
    have e1 : l + 1 - (n + 1) = l - n := by omega
    have e2 : k + (n + 1) = k + n + 1 := by omega
    simp only [hG, e1, e2]
  rw [sum_eq_add_add_sum_sdiff hpq (fun i => raiseCoeff (Q : R) (set2 s p q (l - n) (k + n)) i *
    g (raise (set2 s p q (l - n) (k + n)) i)), raiseCoeff_set2_left hc, raiseCoeff_set2_right hc,
    raise_set2_left hpq, raise_set2_right hpq, hGn, hGn1, ← mul_sum]
  ring

/-- The operator of a crossing at adjacent positions commutes with the raising operator. -/
theorem raiseSum_crossing (t Q : Rˣ) (c : Crossing (Fin m))
    (hc : c.right.val = c.left.val + 1) (g : (Fin m → ℕ) → R) (s : Fin m → ℕ) :
    raiseSum (Q : R)
        (fun s₁ => ∑ n ∈ range (c.bound s₁ + 1), c.weight t Q s₁ n * g (c.move s₁ n)) s =
      ∑ n ∈ range (c.bound s + 1), c.weight t Q s n * raiseSum (Q : R) g (c.move s n) := by
  cases hpos : c.pos
  · exact raiseSum_crossing_neg t Q c hc hpos g s
  · exact raiseSum_crossing_pos t Q c hc hpos g s

/-- The labelling `s` with the label at position `i` lowered by one. -/
def lower (s : Fin m → ℕ) (i : Fin m) : Fin m → ℕ := Function.update s i (s i - 1)

/-- Raising the label at `i` gives `s'` exactly when the label of `s'` at `i` is positive and
lowering it gives back `s`. -/
theorem raise_eq_iff (s s' : Fin m → ℕ) (i : Fin m) :
    raise s i = s' ↔ 0 < s' i ∧ s = lower s' i := by
  constructor
  · rintro rfl
    refine ⟨by simp [raise], ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [raise, lower]
    · simp [raise, lower, Function.update_of_ne hj]
  · rintro ⟨h1, rfl⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [raise, lower, Function.update_self]
      omega
    · simp [raise, lower, Function.update_of_ne hj]

/-- The amplitudes of a word of crossings at adjacent positions commute with the raising
operator: raising a label below and then following the word is the same as following the
word and then raising a label above. -/
theorem raiseSum_amp (t Q : Rˣ) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1) (s s' : Fin m → ℕ) :
    raiseSum (Q : R) (fun s₁ => amp t Q w s₁ s') s =
      ∑ i, if 0 < s' i then amp t Q w s (lower s' i) * raiseCoeff (Q : R) (lower s' i) i
        else 0 := by
  induction w generalizing s with
  | nil =>
    unfold raiseSum
    refine sum_congr rfl fun i _ => ?_
    simp only [amp_nil]
    by_cases h : raise s i = s'
    · obtain ⟨h1, h2⟩ := (raise_eq_iff s s' i).mp h
      rw [if_pos h, if_pos h1, if_pos h2, ← h2, mul_one, one_mul]
    · rw [if_neg h, mul_zero]
      by_cases h1 : 0 < s' i
      · rw [if_pos h1, if_neg (fun h2 => h ((raise_eq_iff s s' i).mpr ⟨h1, h2⟩)), zero_mul]
      · rw [if_neg h1]
  | cons c w ih =>
    have hc : c.right.val = c.left.val + 1 := hw c (List.mem_cons_self)
    have hw' : ∀ c' ∈ w, c'.right.val = c'.left.val + 1 := fun c' hc' =>
      hw c' (List.mem_cons_of_mem _ hc')
    have h1 : (fun s₁ => amp t Q (c :: w) s₁ s') = fun s₁ =>
        ∑ n ∈ range (c.bound s₁ + 1), c.weight t Q s₁ n * (fun s₂ => amp t Q w s₂ s') (c.move s₁ n) := by
      funext s₁
      rw [amp_cons]
    rw [h1, raiseSum_crossing t Q c hc (fun s₂ => amp t Q w s₂ s') s]
    simp only [ih hw', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases h0 : 0 < s' i
    · simp only [if_pos h0]
      rw [amp_cons, sum_mul]
      refine sum_congr rfl fun n _ => ?_
      ring
    · simp only [if_neg h0, mul_zero, sum_const_zero]

/-- The partial trace at the label `a` of the base position: the sum over the labellings `s` in
`box o M` of `Q ^ (∑ i, s i)` times the diagonal amplitude of `s` with the label `a` put at the
base position `o`. -/
def traceAt (t Q : Rˣ) (w : List (Crossing (Fin m))) (o : Fin m) (a M : ℕ) : R :=
  ∑ s ∈ box o M, (Q : R) ^ (∑ i, s i) *
    amp t Q w (Function.update s o a) (Function.update s o a)

/-- The partial trace at the label `0` is the partial state sum. -/
theorem traceAt_zero (t Q : Rˣ) (w : List (Crossing (Fin m))) (o : Fin m) (M : ℕ) :
    traceAt t Q w o 0 M = stateSum t Q w o M := by
  unfold traceAt stateSum
  refine sum_congr rfl fun s hs => ?_
  have hso : s o = 0 := (mem_filter.mp hs).2
  rw [← hso, Function.update_eq_self]

/-- Raising the label at a position commutes with putting a label at another position. -/
theorem raise_update_of_ne {o i : Fin m} (hio : i ≠ o) (s : Fin m → ℕ) (a : ℕ) :
    raise (Function.update s o a) i = Function.update (raise s i) o a := by
  unfold raise
  rw [Function.update_of_ne hio, Function.update_comm hio]

/-- Lowering the label at a position commutes with putting a label at another position. -/
theorem lower_update_of_ne {o i : Fin m} (hio : i ≠ o) (s : Fin m → ℕ) (a : ℕ) :
    lower (Function.update s o a) i = Function.update (lower s i) o a := by
  unfold lower
  rw [Function.update_of_ne hio, Function.update_comm hio]

/-- Raising a positive label after lowering it gives back the labelling. -/
theorem raise_lower {s : Fin m → ℕ} {i : Fin m} (h : 0 < s i) : raise (lower s i) i = s :=
  (raise_eq_iff _ _ _).mpr ⟨h, rfl⟩

/-- Lowering a label after raising it gives back the labelling. -/
theorem lower_raise (s : Fin m → ℕ) (i : Fin m) : lower (raise s i) i = s :=
  ((raise_eq_iff s _ i).mp rfl).2.symm

/-- The sum of the labels to the right of the first position is the sum of the other labels. -/
theorem sumAbove_update_base {o : Fin m} (ho : ∀ j, j ≠ o → o < j) (s : Fin m → ℕ) (a : ℕ)
    (hso : s o = 0) : sumAbove (Function.update s o a) o = ∑ i, s i := by
  unfold sumAbove
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = o
  · subst hj
    rw [if_neg (lt_irrefl _), hso]
  · rw [if_pos (ho j hj), Function.update_of_ne hj]

/-- The coefficient of the raising operator at a position other than the first one does not
depend on the label at the first position. -/
theorem raiseCoeff_update_base {o i : Fin m} (hoi : o < i) (Q : R) (s : Fin m → ℕ) (a b : ℕ) :
    raiseCoeff Q (Function.update s o a) i = raiseCoeff Q (Function.update s o b) i := by
  have hio : i ≠ o := ne_of_gt hoi
  unfold raiseCoeff sumAbove
  rw [Function.update_of_ne hio, Function.update_of_ne hio]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : i < j
  · have hjo : j ≠ o := ne_of_gt (lt_trans hoi hj)
    rw [if_pos hj, if_pos hj, Function.update_of_ne hjo, Function.update_of_ne hjo]
  · rw [if_neg hj, if_neg hj]

/-- The boundary term of the partial trace at the position `i`: the labellings of the box with
the largest label at `i`. -/
def boundaryTerm (t Q : Rˣ) (w : List (Crossing (Fin m))) (o : Fin m) (a M : ℕ) (i : Fin m) : R :=
  ∑ s ∈ (box o M).filter (fun s => s i = M),
    raiseCoeff (Q : R) (Function.update s o a) i *
      amp t Q w (raise (Function.update s o a) i) (Function.update s o (a + 1))

/-- Centrality up to boundary terms: for a word of crossings at adjacent positions the partial
traces at the labels `a` and `a + 1` of the first position differ, after multiplication by
`Q ^ (a + 1) - 1`, by the boundary terms of the box. -/
theorem traceAt_succ_sub (t Q : Rˣ) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1) {o : Fin m} (ho : ∀ j, j ≠ o → o < j)
    (a M : ℕ) :
    ((Q : R) ^ (a + 1) - 1) * (traceAt t Q w o (a + 1) M - traceAt t Q w o a M) =
      -∑ i ∈ univ.erase o, boundaryTerm t Q w o a M i := by
  -- the interior terms
  set A : Fin m → (Fin m → ℕ) → R := fun i s =>
    raiseCoeff (Q : R) (Function.update s o a) i *
      amp t Q w (raise (Function.update s o a) i) (Function.update s o (a + 1)) with hA
  -- the commutation relation at one labelling of the box
  have hpt : ∀ s ∈ box o M,
      ((Q : R) ^ (a + 1) - 1) * ((Q : R) ^ (∑ i, s i) *
          amp t Q w (Function.update s o (a + 1)) (Function.update s o (a + 1)) -
        (Q : R) ^ (∑ i, s i) * amp t Q w (Function.update s o a) (Function.update s o a)) =
      ∑ i ∈ univ.erase o, ((if 0 < s i then A i (lower s i) else 0) - A i s) := by
    intro s hs
    have hso : s o = 0 := (mem_filter.mp hs).2
    have h := raiseSum_amp t Q w hw (Function.update s o a) (Function.update s o (a + 1))
    unfold raiseSum at h
    rw [← add_sum_erase univ _ (mem_univ o), ← add_sum_erase univ _ (mem_univ o)] at h
    have e1 : raise (Function.update s o a) o = Function.update s o (a + 1) := by
      unfold raise
      rw [Function.update_self, Function.update_idem]
    have e2 : lower (Function.update s o (a + 1)) o = Function.update s o a := by
      unfold lower
      rw [Function.update_self, Function.update_idem, Nat.add_sub_cancel]
    have e3 : raiseCoeff (Q : R) (Function.update s o a) o =
        ((Q : R) ^ (a + 1) - 1) * (Q : R) ^ (∑ i, s i) := by
      rw [raiseCoeff, Function.update_self, sumAbove_update_base ho s a hso]
    have e4 : (0 : ℕ) < Function.update s o (a + 1) o := by
      rw [Function.update_self]; omega
    rw [e1, if_pos e4, e2, e3] at h
    have h5 : ∀ i ∈ univ.erase o,
        (if 0 < Function.update s o (a + 1) i then
          amp t Q w (Function.update s o a) (lower (Function.update s o (a + 1)) i) *
            raiseCoeff (Q : R) (lower (Function.update s o (a + 1)) i) i else 0) =
        if 0 < s i then A i (lower s i) else 0 := by
      intro i hi
      have hio : i ≠ o := (mem_erase.mp hi).1
      rw [Function.update_of_ne hio]
      by_cases h0 : 0 < s i
      · rw [if_pos h0, if_pos h0, hA]
        simp only
        rw [lower_update_of_ne hio, raise_update_of_ne hio, raise_lower h0,
          raiseCoeff_update_base (ho i hio) (Q : R) (lower s i) a (a + 1), mul_comm]
      · rw [if_neg h0, if_neg h0]
    rw [sum_congr rfl h5] at h
    rw [sum_sub_distrib]
    linear_combination h
  unfold traceAt
  rw [← sum_sub_distrib, mul_sum, sum_congr rfl hpt, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hio : i ≠ o := (mem_erase.mp hi).1
  rw [sum_sub_distrib, boundaryTerm]
  -- re-index the first sum by lowering the label at `i`
  have h1 : ∑ s ∈ box o M, (if 0 < s i then A i (lower s i) else 0) =
      ∑ s ∈ (box o M).filter (fun s => s i < M), A i s := by
    rw [← sum_filter]
    refine sum_nbij' (fun s => lower s i) (fun s => raise s i) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hs ⊢
      refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
      · by_cases hj : j = i
        · subst hj
          have := hs.1.1 j
          simp only [lower, Function.update_self]
          omega
        · simp only [lower, Function.update_of_ne hj]
          exact hs.1.1 j
      · simp only [lower, Function.update_of_ne (Ne.symm hio)]
        exact hs.1.2
      · have := hs.1.1 i
        simp only [lower, Function.update_self]
        omega
    · intro s hs
      simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hs ⊢
      refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp only [raise, Function.update_self]
          omega
        · simp only [raise, Function.update_of_ne hj]
          exact hs.1.1 j
      · simp only [raise, Function.update_of_ne (Ne.symm hio)]
        exact hs.1.2
      · simp [raise]
    · intro s hs
      exact raise_lower (mem_filter.mp hs).2
    · intro s _
      exact lower_raise s i
    · intro s _
      rfl
  have h2 : ∑ s ∈ box o M, A i s =
      ∑ s ∈ (box o M).filter (fun s => s i < M), A i s +
        ∑ s ∈ (box o M).filter (fun s => s i = M), A i s := by
    rw [← sum_filter_add_sum_filter_not (box o M) (fun s => s i < M)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range, not_lt]
    constructor
    · rintro ⟨h, h'⟩
      have := h.1 i
      exact ⟨h, by omega⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by omega⟩
  rw [h1, h2]
  ring

/-- The boundary terms are small: for a word whose permutation is a single cycle through all
positions, the amplitude from a labelling with a large label at `i` raised by one to the same
labelling with the label at the base position raised by one lies in a high power of
`(t - 1, Q - 1)`. -/
theorem amp_raise_update_mem_pow (t Q : Rˣ) (w : List (Crossing (Fin m)))
    (hcyc : (wordPerm w).IsCycleOn (Set.univ : Set (Fin m))) {o i : Fin m} (hio : i ≠ o)
    (s : Fin m → ℕ) (a D : ℕ) (hM : a + 1 + D * m < s i) :
    amp t Q w (raise (Function.update s o a) i) (Function.update s o (a + 1)) ∈
      augIdeal t Q ^ D := by
  set s1 := raise (Function.update s o a) i with hs1
  set s2 := Function.update s o (a + 1) with hs2
  by_cases hex : ∃ y, s1 y + D ≤ s2 (wordPerm w y)
  · obtain ⟨y, hy⟩ := hex
    exact amp_mem_pow t Q w s1 s2 D y hy
  · exfalso
    simp only [not_exists, not_le] at hex
    have h12 : ∀ x, s1 x ≤ s2 x + 1 := by
      intro x
      by_cases hxi : x = i
      · subst hxi
        simp [hs1, hs2, raise, Function.update_of_ne hio]
      · by_cases hxo : x = o
        · subst hxo
          simp only [hs1, hs2, raise, Function.update_of_ne hxi, Function.update_self]
          omega
        · simp [hs1, hs2, raise, Function.update_of_ne hxi, Function.update_of_ne hxo]
    have key : ∀ k : ℕ, s2 ((wordPerm w ^ k) o) ≤ a + 1 + k * D := by
      intro k
      induction k with
      | zero => simp [hs2]
      | succ k ih =>
        have h1 := hex ((wordPerm w ^ k) o)
        have h2 := h12 ((wordPerm w ^ k) o)
        rw [pow_succ', Equiv.Perm.mul_apply]
        have h3 : (k + 1) * D = k * D + D := by ring
        omega
    have hw' : (wordPerm w).IsCycleOn ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
      simpa using hcyc
    obtain ⟨k, hk, hkx⟩ := hw'.exists_pow_eq (Finset.mem_univ o) (Finset.mem_univ i)
    have h1 := key k
    rw [hkx] at h1
    rw [Finset.card_univ, Fintype.card_fin] at hk
    have h2 : k * D ≤ m * D := Nat.mul_le_mul_right _ hk.le
    have h3 : s2 i = s i := by simp [hs2, Function.update_of_ne hio]
    have h4 : m * D = D * m := Nat.mul_comm _ _
    omega

/-- Centrality modulo a power of `(t - 1, Q - 1)`: for a word of crossings at adjacent
positions whose permutation is a single cycle, the partial traces at the labels `a` and `a + 1`
of the first position differ, after multiplication by `Q ^ (a + 1) - 1`, by an element of
`(t - 1, Q - 1) ^ D`, as soon as the box is large enough. -/
theorem traceAt_succ_sub_mem (t Q : Rˣ) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1)
    (hcyc : (wordPerm w).IsCycleOn (Set.univ : Set (Fin m))) {o : Fin m}
    (ho : ∀ j, j ≠ o → o < j) (a D M : ℕ) (hM : a + 1 + D * m < M) :
    ((Q : R) ^ (a + 1) - 1) * (traceAt t Q w o (a + 1) M - traceAt t Q w o a M) ∈
      augIdeal t Q ^ D := by
  rw [traceAt_succ_sub t Q w hw ho]
  refine neg_mem (sum_mem fun i hi => ?_)
  have hio : i ≠ o := (mem_erase.mp hi).1
  unfold boundaryTerm
  refine sum_mem fun s hs => ?_
  have hsi : s i = M := (mem_filter.mp hs).2
  exact Ideal.mul_mem_left _ _ (amp_raise_update_mem_pow t Q w hcyc hio s a D (by omega))

end MelvinMorton
