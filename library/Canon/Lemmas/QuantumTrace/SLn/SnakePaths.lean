/-
Products of snake matrices as sums over paths.
-/
import Canon.QuantumTrace.SLn.Monodromy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Products of snake matrices as sums over paths

The product of the left snake matrices of a triangle is a product of strips, one for each
`i < n - 1`.  A strip is upper triangular, and its entry depends only on the column.  So an entry
of the whole product is a sum over weakly increasing chains of states, and such a chain is the
same as a threshold `θ j`, for each `j` between the row and the column, from which on the chain
is below `j`.  The right snake matrices are the left ones at the inverse roots, with the states
numbered backwards.

## Main results

* `Skein.SnakePaths.turn_apply`: the entries of the product of the strips.
* `Skein.SnakePaths.corner_apply`: the same with an edge matrix on either side.
* `Skein.SnakePaths.monodromy_turns`: the monodromy of a route of left and right turns.
* `Skein.SnakePaths.rightCorner_eq`: the right corner is a left corner with states reversed.
-/

open Finset Surface.IdealTriangulation

noncomputable section

namespace Skein.SnakePaths

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The monodromy of an itinerary of left and right turns without kinks is the product of its
crossing and turn matrices. -/
theorem monodromy_turns {S : Type*} [TopologicalSpace S] {F E : Type*}
    {lam : Surface.IdealTriangulation S F E} (x : lam.smallVertices n → Aˣ)
    (l : List (F × Fin 3 × Bool)) :
    lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) =
      (l.map fun s => lam.crossingMatrix x s.1 s.2.1 * lam.turnMatrix x s.1 s.2.1 s.2.2).prod := by
  simp only [monodromy, passageMatrix, List.map_map, Function.comp_def, mul_zero, zpow_zero,
    Units.val_one, one_smul, Option.elim_some]

/-- The factor `z ^ (n [P] - j)` of a path at the small vertex with root `z`. -/
def pathFactor (n : ℕ) (z : Aˣ) (j : ℕ) (P : Prop) [Decidable P] : Aˣ :=
  z ^ ((if P then (n : ℤ) else 0) - j)

/-- The factor of a path depends on the condition only up to equivalence. -/
theorem pathFactor_congr (z : Aˣ) (j : ℕ) {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    pathFactor n z j P = pathFactor n z j Q := by
  simp only [pathFactor, h]

/-- The entries of a left snake matrix: path factors on the diagonal and one entry above it. -/
theorem leftSnake_apply (j : ℕ) (z : Aˣ) (r c : Fin n) :
    leftSnake j z r c = if r = c then (pathFactor n z j ((c : ℕ) < j) : A)
      else if (r : ℕ) = j ∧ (c : ℕ) = j + 1 then ((z⁻¹ ^ j : Aˣ) : A) else 0 := by
  rw [leftSnake, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rcases eq_or_ne r c with rfl | h
  · rw [if_pos rfl, if_pos rfl, pathFactor]
    split_ifs with h'
    · rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Units.val_mul, inv_pow]
    · rw [zero_sub, zpow_neg, zpow_natCast, mul_one, inv_pow]
  · rw [if_neg h, if_neg h]
    split_ifs <;> simp

/-- The product of the first `m` left snake matrices of a strip. -/
def strip (z : ℕ → Aˣ) (m : ℕ) : Matrix (Fin n) (Fin n) A :=
  ((List.range m).map fun j => leftSnake j (z j)).prod

/-- The weight of the strip of length `m` in the column `c`. -/
def stripWeight (z : ℕ → Aˣ) (m : ℕ) (c : Fin n) : Aˣ :=
  ∏ j : Fin n, if (j : ℕ) < m then pathFactor n (z j) j ((c : ℕ) < j) else 1

/-- A longer strip multiplies its weight by one path factor. -/
theorem stripWeight_succ (z : ℕ → Aˣ) (m : ℕ) (hm : m < n) (c : Fin n) :
    stripWeight z (m + 1) c = stripWeight z m c * pathFactor n (z m) m ((c : ℕ) < m) := by
  have h : pathFactor n (z m) m ((c : ℕ) < m) =
      ∏ j : Fin n, if j = (⟨m, hm⟩ : Fin n) then pathFactor n (z j) j ((c : ℕ) < j) else 1 := by
    rw [Finset.prod_ite_eq' univ (⟨m, hm⟩ : Fin n)]
    simp
  rw [stripWeight, stripWeight, h, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy (j : ℕ) m with h1 | h1 | h1
  · rw [if_pos (by omega), if_pos h1, if_neg (fun e => by simp [e] at h1), mul_one]
  · rw [if_pos (by omega), if_neg (by omega), if_pos (Fin.ext h1), one_mul]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (fun e => by simp [e] at h1), mul_one]

/-- **The entries of a strip**: upper triangular, moving at most to the column `m`. -/
theorem strip_apply (z : ℕ → Aˣ) : ∀ (m : ℕ), m < n → ∀ r c : Fin n,
    strip z m r c = if r ≤ c ∧ ((c : ℕ) ≤ m ∨ r = c) then (stripWeight z m c : A) else 0
  | 0, _, r, c => by
    rw [strip, List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply]
    have hc : (r ≤ c ∧ ((c : ℕ) ≤ 0 ∨ r = c)) ↔ r = c :=
      ⟨fun h => h.2.elim (fun h0 => Fin.ext (by have := Fin.le_def.1 h.1; omega)) id,
        fun h => ⟨h.le, Or.inr h⟩⟩
    simp only [hc]
    simp [stripWeight]
  | m + 1, hm, r, c => by
    have ih := strip_apply z m (by omega)
    rw [strip, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← strip, Matrix.mul_apply]
    simp only [ih, leftSnake_apply]
    rcases eq_or_ne (c : ℕ) (m + 1) with hc | hc
    · have hm' : m < n := by omega
      have hne : (⟨m, hm'⟩ : Fin n) ≠ c := fun e => by rw [← e] at hc; simp at hc
      rw [Finset.sum_eq_add c (⟨m, hm'⟩ : Fin n) hne.symm
        (fun k _ hk => by
          rw [if_neg hk.1, if_neg (fun e : (k : ℕ) = m ∧ (c : ℕ) = m + 1 =>
              hk.2 (Fin.ext e.1)), mul_zero])
        (by simp) (by simp)]
      simp only [if_neg hne, hc, le_refl, true_or, and_true, and_self,
        if_pos, Fin.le_def]
      have hw : (stripWeight z m c : Aˣ) * pathFactor n (z m) m ((c : ℕ) < m) =
          stripWeight z (m + 1) c := (stripWeight_succ z m hm' c).symm
      have hwm : stripWeight z m (⟨m, hm'⟩ : Fin n) * (z m)⁻¹ ^ m =
          stripWeight z (m + 1) c := by
        rw [← hw]
        congr 1
        · refine prod_congr rfl fun j _ => ?_
          split_ifs with hj
          · exact pathFactor_congr _ _ (by simp only [hc]; omega)
          · rfl
        · rw [pathFactor, if_neg (by omega), zero_sub, zpow_neg, zpow_natCast, inv_pow]
      by_cases hrc : r = c
      · subst hrc
        rw [if_pos ⟨hc.le, Or.inr rfl⟩, if_neg (by omega), zero_mul, add_zero,
          if_pos hc.le, ← hw, Units.val_mul]
        simp [hc]
      · rw [if_neg (fun h => h.2.elim (by omega) hrc),
          zero_mul, zero_add]
        have hrc' : (r : ℕ) ≠ m + 1 := fun e => hrc (Fin.ext (by omega))
        by_cases hle : (r : ℕ) ≤ m
        · rw [if_pos hle, if_pos (by omega), ← Units.val_mul, hwm]
        · rw [if_neg hle, if_neg (by omega), zero_mul]
    · rw [Finset.sum_eq_single c
        (fun k _ hk => by
          rw [if_neg hk, if_neg (fun e : (k : ℕ) = m ∧ (c : ℕ) = m + 1 => hc e.2), mul_zero])
        (by simp),
        if_pos rfl]
      by_cases h : r ≤ c ∧ ((c : ℕ) ≤ m ∨ r = c)
      · rw [if_pos h, if_pos ⟨h.1, h.2.imp_left (by omega)⟩, ← Units.val_mul,
          stripWeight_succ z m (by omega) c]
      · rw [if_neg h, zero_mul, if_neg]
        exact fun h' => h ⟨h'.1, h'.2.imp_left (by omega)⟩

/-- A product of diagonal edge matrices, one for each `1 ≤ j ≤ m`. -/
theorem edgeProd_eq (z : ℕ → Aˣ) : ∀ m : ℕ, m < n →
    ((List.range m).map fun j => (edgeSnake (j + 1) (z (j + 1)) : Matrix (Fin n) (Fin n) A)).prod =
      Matrix.diagonal fun r : Fin n => (stripWeight z (m + 1) r : A)
  | 0, hm => by
    rw [List.range_zero, List.map_nil, List.prod_nil, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun r => ?_)
    rw [stripWeight_succ z 0 hm r, stripWeight]
    simp [pathFactor]
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.prod_append, edgeProd_eq z m (by omega),
      List.map_singleton, List.prod_singleton, edgeSnake, Matrix.mul_smul,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    refine congrArg _ (funext fun r => ?_)
    rw [stripWeight_succ z (m + 1) hm r, Units.val_mul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm]
    congr 1
    rw [pathFactor]
    split_ifs
    · rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Units.val_mul, inv_pow]
    · rw [zero_sub, zpow_neg, zpow_natCast, mul_one, inv_pow]

/-- The edge matrix of the roots `z j`, `1 ≤ j < n`, is diagonal. -/
theorem crossing_eq (z : ℕ → Aˣ) :
    ((List.range (n - 1)).map fun j =>
        (edgeSnake (j + 1) (z (j + 1)) : Matrix (Fin n) (Fin n) A)).prod =
      Matrix.diagonal fun r : Fin n => (stripWeight z n r : A) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Matrix.ext fun r => r.elim0
  · rw [edgeProd_eq z (n - 1) (by omega), show n - 1 + 1 = n by omega]

/-- The product of the strips `i < m`, the highest first. -/
def turn (z : ℕ → ℕ → Aˣ) (m : ℕ) : Matrix (Fin n) (Fin n) A :=
  ((List.range m).reverse.map fun i => strip (z i) (i + 1)).prod

/-- The product of one more strip puts the new strip on the left. -/
theorem turn_succ (z : ℕ → ℕ → Aˣ) (m : ℕ) :
    (turn z (m + 1) : Matrix (Fin n) (Fin n) A) = strip (z m) (m + 1) * turn z m := by
  rw [turn, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons, turn]

/-- The thresholds of the chains from the row `r` to the column `c` through the strips below
`m`: on `r < j ≤ c` weakly decreasing with `j ≤ θ j ≤ m`, and `0` elsewhere. -/
def thresholds (m : ℕ) (r c : Fin n) : Finset (Fin n → Fin n) :=
  univ.filter fun θ => ∀ j : Fin n,
    if r < j ∧ j ≤ c then (j : ℕ) ≤ θ j ∧ (θ j : ℕ) ≤ m ∧ ∀ j', j < j' → j' ≤ c → θ j' ≤ θ j
    else (θ j : ℕ) = 0

/-- The thresholds are weakly decreasing on `r < j ≤ c` between `j` and `m`, and `0` elsewhere. -/
theorem mem_thresholds {m : ℕ} {r c : Fin n} {θ : Fin n → Fin n} :
    θ ∈ thresholds m r c ↔ ∀ j : Fin n,
      if r < j ∧ j ≤ c then (j : ℕ) ≤ θ j ∧ (θ j : ℕ) ≤ m ∧ ∀ j', j < j' → j' ≤ c → θ j' ≤ θ j
      else (θ j : ℕ) = 0 := by
  simp [thresholds]

/-- A threshold is at most `m`. -/
theorem le_of_mem_thresholds {m : ℕ} {r c : Fin n} {θ : Fin n → Fin n}
    (h : θ ∈ thresholds m r c) (j : Fin n) : (θ j : ℕ) ≤ m := by
  have := mem_thresholds.1 h j
  split_ifs at this
  · exact this.2.1
  · omega

/-- The weight of the thresholds on the strips below `m`. -/
def turnWeight (z : ℕ → ℕ → Aˣ) (m : ℕ) (r : Fin n) (θ : Fin n → Fin n) : Aˣ :=
  ∏ i ∈ range m, ∏ j : Fin n,
    if (j : ℕ) ≤ i then pathFactor n (z i j) j (r < j ∧ (θ j : ℕ) ≤ i) else 1

/-- Thresholds with the value `a` put on `r < j ≤ k`. -/
def putTop (a r k : Fin n) (θ : Fin n → Fin n) (j : Fin n) : Fin n :=
  if r < j ∧ j ≤ k then a else θ j

/-- Putting the new top on `r < j ≤ k` gives thresholds for one more strip. -/
theorem putTop_mem {m : ℕ} (hm : m + 1 < n) {r k c : Fin n} {θ : Fin n → Fin n} (hrk : r ≤ k)
    (hkc : k ≤ c) (hk : (k : ℕ) ≤ m + 1 ∨ r = k) (h : θ ∈ thresholds m k c) :
    putTop ⟨m + 1, hm⟩ r k θ ∈ thresholds (m + 1) r c := by
  have h' := mem_thresholds.1 h
  refine mem_thresholds.2 fun j => ?_
  by_cases hj : r < j ∧ j ≤ k
  · rw [if_pos ⟨hj.1, hj.2.trans hkc⟩]
    refine ⟨?_, le_of_eq (by simp [putTop, hj]), fun j' hjj' _ => ?_⟩
    · have h1 := Fin.le_def.1 hj.2
      rcases hk with hk | hk
      · simp only [putTop, hj, if_true, and_self]
        omega
      · exact absurd (hk ▸ hj.1) (not_lt.2 hj.2)
    · simp only [putTop, hj, if_true, and_self]
      split_ifs
      · exact le_refl _
      · exact Fin.le_def.2 (Nat.le_succ_of_le (le_of_mem_thresholds h j'))
  · have hj' := h' j
    simp only [putTop, if_neg hj]
    by_cases hjc : r < j ∧ j ≤ c
    · have hkj : k < j := not_le.1 fun e => hj ⟨hjc.1, e⟩
      rw [if_pos ⟨hkj, hjc.2⟩] at hj'
      rw [if_pos hjc]
      refine ⟨hj'.1, Nat.le_succ_of_le hj'.2.1, fun j' hjj' hj'c => ?_⟩
      rw [if_neg fun e => not_lt.2 e.2 (hkj.trans hjj')]
      exact hj'.2.2 j' hjj' hj'c
    · rw [if_neg (fun e => hjc ⟨hrk.trans_lt e.1, e.2⟩)] at hj'
      rw [if_neg hjc]
      exact hj'

/-- The weight with the new top is the weight of the new strip times the old weight. -/
theorem turnWeight_putTop (z : ℕ → ℕ → Aˣ) {m : ℕ} (hm : m + 1 < n) {r k c : Fin n}
    {θ : Fin n → Fin n} (hrk : r ≤ k) (h : θ ∈ thresholds m k c) :
    turnWeight z (m + 1) r (putTop ⟨m + 1, hm⟩ r k θ) =
      stripWeight (z m) (m + 1) k * turnWeight z m k θ := by
  have hkey : ∀ i ≤ m, ∀ j : Fin n,
      (r < j ∧ (putTop ⟨m + 1, hm⟩ r k θ j : ℕ) ≤ i) ↔ (k < j ∧ (θ j : ℕ) ≤ i) := by
    intro i hi j
    rw [putTop]
    split_ifs with hj
    · refine ⟨fun e => ?_, fun e => absurd hj.2 (not_le.2 e.1)⟩
      exact absurd e.2 (by simp only; omega)
    · exact ⟨fun e => ⟨not_le.1 fun e' => hj ⟨e.1, e'⟩, e.2⟩,
        fun e => ⟨hrk.trans_lt e.1, e.2⟩⟩
  rw [turnWeight, prod_range_succ, mul_comm]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) ≤ m
    · rw [if_pos hj, if_pos (by omega)]
      refine pathFactor_congr _ _ ((hkey m le_rfl j).trans ?_)
      exact ⟨fun e => e.1, fun e => ⟨e, le_of_mem_thresholds h j⟩⟩
    · rw [if_neg hj, if_neg (by omega)]
  · refine prod_congr rfl fun i hi => prod_congr rfl fun j _ => ?_
    split_ifs
    · exact pathFactor_congr _ _ (hkey i (mem_range.1 hi).le j)
    · rfl

/-- **The entries of the product of the strips**: the sum over the thresholds. -/
theorem turn_apply (z : ℕ → ℕ → Aˣ) : ∀ m : ℕ, m < n → ∀ r c : Fin n,
    turn z m r c = if r ≤ c then ∑ θ ∈ thresholds m r c, (turnWeight z m r θ : A) else 0
  | 0, hn, r, c => by
    rw [turn, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil, Matrix.one_apply]
    rcases eq_or_ne r c with rfl | hne
    · have : thresholds 0 r r = {fun _ => (⟨0, hn⟩ : Fin n)} := by
        ext θ
        rw [mem_thresholds, mem_singleton]
        constructor
        · refine fun h => funext fun j => Fin.ext ?_
          have := h j
          rw [if_neg fun e => not_lt.2 e.2 e.1] at this
          exact this
        · rintro rfl j
          rw [if_neg fun e => not_lt.2 e.2 e.1]
      rw [if_pos rfl, if_pos (le_refl r), this, sum_singleton]
      simp [turnWeight]
    · rw [if_neg hne]
      split_ifs with hle
      · rw [eq_comm]
        refine sum_eq_zero fun θ h => ?_
        exfalso
        have := mem_thresholds.1 h c
        have hlt := lt_of_le_of_ne hle hne
        rw [if_pos ⟨hlt, le_refl c⟩] at this
        have := Fin.lt_def.1 hlt
        omega
      · rfl
  | m + 1, hm, r, c => by
    classical
    have ih := turn_apply z m (by omega)
    rw [turn_succ, Matrix.mul_apply]
    simp only [strip_apply _ (m + 1) hm, ih]
    set S := univ.filter fun k : Fin n => (r ≤ k ∧ ((k : ℕ) ≤ m + 1 ∨ r = k)) ∧ k ≤ c with hS
    have hsum : ∀ k : Fin n,
        (if r ≤ k ∧ ((k : ℕ) ≤ m + 1 ∨ r = k) then (stripWeight (z m) (m + 1) k : A) else 0) *
          (if k ≤ c then ∑ θ ∈ thresholds m k c, (turnWeight z m k θ : A) else 0) =
        if k ∈ S then ∑ θ ∈ thresholds m k c,
          ((stripWeight (z m) (m + 1) k * turnWeight z m k θ : Aˣ) : A) else 0 := fun k => by
      simp only [hS, mem_filter, mem_univ, true_and]
      by_cases h1 : r ≤ k ∧ ((k : ℕ) ≤ m + 1 ∨ r = k)
      · by_cases h2 : k ≤ c
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_sum]
          simp
        · rw [if_neg h2, mul_zero, if_neg fun e => h2 e.2]
      · rw [if_neg h1, zero_mul, if_neg fun e => h1 e.1]
    rw [sum_congr rfl fun k _ => hsum k, sum_ite_mem, univ_inter, sum_sigma']
    split_ifs with hrc
    · refine Finset.sum_bij (fun p _ => putTop ⟨m + 1, hm⟩ r p.1 p.2) ?_ ?_ ?_ ?_
      · rintro ⟨k, θ⟩ hp
        simp only [mem_sigma, hS, mem_filter, mem_univ, true_and] at hp
        exact putTop_mem hm hp.1.1.1 hp.1.2 hp.1.1.2 hp.2
      · rintro ⟨k, θ⟩ hp ⟨k', θ'⟩ hp' e
        simp only [mem_sigma, hS, mem_filter, mem_univ, true_and] at hp hp'
        have key : ∀ {a b : Fin n} {η η' : Fin n → Fin n}, r ≤ a → η ∈ thresholds m a c →
            putTop ⟨m + 1, hm⟩ r a η = putTop ⟨m + 1, hm⟩ r b η' → b ≤ a := by
          intro a b η η' hra hη e
          refine not_lt.1 fun hlt => ?_
          have he := congrArg Fin.val (congrFun e b)
          rw [putTop, if_neg fun e' => not_lt.2 e'.2 hlt, putTop,
            if_pos ⟨hra.trans_lt hlt, le_refl b⟩] at he
          have := le_of_mem_thresholds hη b
          simp only at he
          omega
        obtain rfl : k = k' :=
          le_antisymm (key hp'.1.1.1 hp'.2 e.symm) (key hp.1.1.1 hp.2 e)
        obtain rfl : θ = θ' := funext fun j => by
          by_cases hj : r < j ∧ j ≤ k
          · have h1 := mem_thresholds.1 hp.2 j
            have h2 := mem_thresholds.1 hp'.2 j
            rw [if_neg fun e' => not_lt.2 hj.2 e'.1] at h1 h2
            exact Fin.ext (h1.trans h2.symm)
          · simpa [putTop, hj] using congrFun e j
        rfl
      · intro θ hθ
        have hθ' := mem_thresholds.1 hθ
        set K := insert r (univ.filter fun j : Fin n =>
          (r < j ∧ j ≤ c) ∧ (θ j : ℕ) = m + 1) with hK
        have hKne : K.Nonempty := ⟨r, mem_insert_self _ _⟩
        set k := K.max' hKne
        have hmax : ∀ j ∈ K, j ≤ k := fun j hj => K.le_max' j hj
        have hk0 : k = r ∨ (r < k ∧ k ≤ c) ∧ (θ k : ℕ) = m + 1 :=
          (mem_insert.1 (K.max'_mem hKne)).imp_right fun h =>
            ((mem_filter (p := fun j : Fin n => (r < j ∧ j ≤ c) ∧ (θ j : ℕ) = m + 1)).1 h).2
        have hrk : r ≤ k := hmax r (mem_insert_self _ _)
        have hkc : k ≤ c := by
          rcases hk0 with e | e
          · exact e ▸ hrc
          · exact e.1.2
        have hkm : (k : ℕ) ≤ m + 1 ∨ r = k := by
          rcases hk0 with e | e
          · exact Or.inr e.symm
          · have := hθ' k
            rw [if_pos e.1] at this
            omega
        have htop : ∀ j, r < j → j ≤ k → (θ j : ℕ) = m + 1 := by
          intro j hj hjk
          rcases hk0 with e | e
          · exact absurd (e ▸ hjk) (not_le.2 hj)
          · rcases eq_or_lt_of_le hjk with rfl | hlt
            · exact e.2
            · have := hθ' j
              rw [if_pos ⟨hj, hjk.trans hkc⟩] at this
              have h2 := Fin.le_def.1 (this.2.2 k hlt hkc)
              omega
        refine ⟨⟨k, fun j => if j ≤ k then ⟨0, by omega⟩ else θ j⟩, ?_, ?_⟩
        · simp only [mem_sigma, hS, mem_filter, mem_univ, true_and]
          refine ⟨⟨⟨hrk, hkm⟩, hkc⟩, mem_thresholds.2 fun j => ?_⟩
          by_cases hjk : j ≤ k
          · rw [if_neg fun e => not_lt.2 hjk e.1, if_pos hjk]
          · have hkj := not_le.1 hjk
            have := hθ' j
            by_cases hjc : j ≤ c
            · rw [if_pos ⟨hrk.trans_lt hkj, hjc⟩] at this
              rw [if_pos ⟨hkj, hjc⟩]
              simp only [if_neg hjk]
              have hne : (θ j : ℕ) ≠ m + 1 := fun e => hjk (hmax j (by
                simp [hK, hrk.trans_lt hkj, hjc, e]))
              refine ⟨this.1, by omega, fun j' hjj' hj'c => ?_⟩
              rw [if_neg (not_le.2 (hkj.trans hjj'))]
              exact this.2.2 j' hjj' hj'c
            · rw [if_neg fun e => hjc e.2] at this
              rw [if_neg fun e => hjc e.2, if_neg hjk]
              exact this
        · funext j
          rw [putTop]
          by_cases h1 : r < j ∧ j ≤ k
          · rw [if_pos h1]
            exact Fin.ext (htop j h1.1 h1.2).symm
          · rw [if_neg h1]
            dsimp only
            by_cases h2 : j ≤ k
            · rw [if_pos h2]
              have := hθ' j
              rw [if_neg fun e => h1 ⟨e.1, h2⟩] at this
              exact Fin.ext this.symm
            · rw [if_neg h2]
      · rintro ⟨k, θ⟩ hp
        simp only [mem_sigma, hS, mem_filter, mem_univ, true_and] at hp
        rw [turnWeight_putTop z hm hp.1.1.1 hp.2]
    · refine sum_eq_zero fun p hp => ?_
      simp only [mem_sigma, hS, mem_filter, mem_univ, true_and] at hp
      exact absurd (hp.1.1.1.trans hp.1.2) hrc

/-- The weight of a path through the whole corner, with the two sides of the corner. -/
def cornerWeight (z : ℕ → ℕ → Aˣ) (r : Fin n) (θ : Fin n → Fin n) : Aˣ :=
  ∏ i ∈ range n, ∏ j : Fin n,
    if (j : ℕ) ≤ i + 1 then pathFactor n (z i j) j (r < j ∧ (θ j : ℕ) ≤ i) else 1

/-- The corner matrix: the edge matrix of the entering side, the strips and that of the leaving
side. -/
def corner (z : ℕ → ℕ → Aˣ) : Matrix (Fin n) (Fin n) A :=
  Matrix.diagonal (fun r : Fin n => (stripWeight (z (n - 1)) n r : A)) * turn z (n - 1) *
    Matrix.diagonal fun c : Fin n => (stripWeight (fun j => z (j - 1) j) n c : A)

/-- **The entries of a corner matrix.** -/
theorem corner_apply (z : ℕ → ℕ → Aˣ) (r c : Fin n) :
    corner z r c =
      if r ≤ c then ∑ θ ∈ thresholds (n - 1) r c, (cornerWeight z r θ : A) else 0 := by
  have hn : 0 < n := r.pos
  rw [corner, Matrix.mul_diagonal, Matrix.diagonal_mul, turn_apply z (n - 1) (by omega)]
  split_ifs with hrc
  · rw [mul_sum, sum_mul]
    refine sum_congr rfl fun θ hθ => ?_
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    have hθ' := mem_thresholds.1 hθ
    set g : ℕ → Fin n → Aˣ := fun i j => pathFactor n (z i j) j (r < j ∧ (θ j : ℕ) ≤ i) with hg
    have hsplit : cornerWeight z r θ = (∏ i ∈ range n, ∏ j : Fin n,
          if (j : ℕ) ≤ i then g i j else 1) *
        ∏ i ∈ range n, ∏ j : Fin n, if (j : ℕ) = i + 1 then g i j else 1 := by
      rw [cornerWeight, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rcases lt_trichotomy (j : ℕ) (i + 1) with h | h | h
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), mul_one]
      · rw [if_pos (by omega), if_neg (by omega), if_pos h, one_mul]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), one_mul]
    rw [hsplit]
    congr 1
    · rw [mul_comm]
      have hsucc : range n = range (n - 1 + 1) := congrArg range (by omega)
      conv_rhs => rw [hsucc, prod_range_succ]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [if_pos j.isLt, if_pos (by omega), hg]
      refine pathFactor_congr _ _ ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      have := (θ j).isLt
      omega
    · rw [prod_comm]
      refine prod_congr rfl fun j _ => ?_
      rw [if_pos j.isLt]
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · rw [prod_eq_one fun i _ => if_neg (by omega)]
        simp [pathFactor, h0]
      · rw [prod_eq_single ((j : ℕ) - 1) (fun i _ hi => if_neg (by omega))
          (fun h => absurd (mem_range.2 (by omega)) h), if_pos (by omega), hg]
        refine pathFactor_congr _ _ ?_
        have hj := hθ' j
        by_cases hjc : j ≤ c
        · have h1 := Fin.le_def.1 hjc
          refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
          rw [if_pos ⟨h.1, hjc⟩] at hj
          omega
        · rw [if_neg fun e => hjc e.2] at hj
          have h1 := not_le.1 hjc
          exact ⟨fun _ => ⟨hrc.trans_lt h1, by omega⟩, fun _ => h1⟩
  · rw [mul_zero, zero_mul]

/-! ### The right snake matrices -/

/-- A right snake matrix is a left one at the inverse root with the states reversed. -/
theorem rightSnake_eq (j : ℕ) (z : Aˣ) :
    (rightSnake j z : Matrix (Fin n) (Fin n) A) =
      (leftSnake j z⁻¹).submatrix Fin.rev Fin.rev := by
  ext r c
  rw [Matrix.submatrix_apply, rightSnake, leftSnake, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.of_apply, inv_inv, inv_pow]
  have hr := r.isLt
  have hc := c.isLt
  congr 1
  rcases eq_or_ne r c with rfl | h
  · rw [if_pos rfl, if_pos rfl]
    simp only [Fin.val_rev]
    by_cases h1 : n ≤ (r : ℕ) + j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  · rw [if_neg h, if_neg (fun e => h (Fin.rev_injective e))]
    simp only [Fin.val_rev]
    by_cases h1 : (r : ℕ) + j + 1 = n ∧ (c : ℕ) + j + 2 = n
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

/-- Reversing the states commutes with products of matrices. -/
theorem submatrix_rev_prod (l : List (Matrix (Fin n) (Fin n) A)) :
    l.prod.submatrix Fin.rev Fin.rev = (l.map fun M => M.submatrix Fin.rev Fin.rev).prod := by
  induction l with
  | nil => exact Matrix.submatrix_one _ Fin.rev_injective
  | cons M l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih,
      ← Matrix.submatrix_mul _ _ Fin.rev Fin.rev Fin.rev Fin.rev_bijective]

/-- The strips of right snake matrices are those of the left ones at the inverse roots. -/
theorem rightTurn_eq (z : ℕ → ℕ → Aˣ) (m : ℕ) :
    ((List.range m).reverse.map fun i => ((List.range (i + 1)).map fun j =>
        (rightSnake j (z i j) : Matrix (Fin n) (Fin n) A)).prod).prod =
      (turn (fun i j => (z i j)⁻¹) m).submatrix Fin.rev Fin.rev := by
  rw [turn, submatrix_rev_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, strip, submatrix_rev_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun j _ => rightSnake_eq j (z i j))

/-- The weight of a strip at inverted roots in reverse order is the weight at the reversed column.
-/
theorem stripWeight_rev (w z : ℕ → Aˣ) (hw : ∀ j, 1 ≤ j → j < n → w j = (z (n - j))⁻¹)
    (r : Fin n) : stripWeight w n r = stripWeight z n r.rev := by
  have : NeZero n := ⟨r.pos.ne'⟩
  rw [stripWeight, stripWeight, ← Equiv.prod_comp (Equiv.neg (Fin n))]
  refine prod_congr rfl fun j _ => ?_
  simp only [Equiv.neg_apply, Fin.is_lt, if_true]
  rcases eq_or_ne j 0 with rfl | hj
  · simp [pathFactor]
  · have hj0 : 0 < (j : ℕ) := Fin.pos_iff_ne_zero.2 hj
    have hneg : ((-j : Fin n) : ℕ) = n - j := by
      rw [Fin.neg_def]
      exact Nat.mod_eq_of_lt (by omega)
    have hr := r.isLt
    have hjn := j.isLt
    rw [hneg, hw _ (by omega) (by omega), show n - (n - (j : ℕ)) = j by omega, pathFactor,
      pathFactor, inv_zpow', Fin.val_rev]
    congr 1
    by_cases h : (r : ℕ) < n - (j : ℕ)
    · rw [if_pos h, if_neg (by omega)]
      omega
    · rw [if_neg h, if_pos (by omega)]
      omega

/-- **The right corner is a left corner at the inverse roots, with the states reversed.** -/
theorem rightCorner_eq (z : ℕ → ℕ → Aˣ) (u v : ℕ → Aˣ)
    (hu : ∀ j, 1 ≤ j → j < n → u j = z (n - 1) (n - j))
    (hv : ∀ j, 1 ≤ j → j < n → v j = z (n - j - 1) (n - j)) :
    Matrix.diagonal (fun r : Fin n => (stripWeight u n r : A)) *
        ((List.range (n - 1)).reverse.map fun i => ((List.range (i + 1)).map fun j =>
          (rightSnake j (z i j) : Matrix (Fin n) (Fin n) A)).prod).prod *
        Matrix.diagonal (fun c : Fin n => (stripWeight v n c : A)) =
      (corner fun i j => (z i j)⁻¹).submatrix Fin.rev Fin.rev := by
  ext r c
  rw [rightTurn_eq, corner, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  congr 2
  · congr 1
    refine (stripWeight_rev _ u (fun j h1 h2 => ?_) r.rev).trans (by rw [Fin.rev_rev]) |>.symm
    rw [hu (n - j) (by omega) (by omega), show n - (n - j) = j by omega]
  · refine (stripWeight_rev _ v (fun j h1 h2 => ?_) c.rev).trans (by rw [Fin.rev_rev]) |>.symm
    rw [hv (n - j) (by omega) (by omega), show n - (n - j) = j by omega]

end Skein.SnakePaths
