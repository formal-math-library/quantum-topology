import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# The exchange form of a triangle on straight paths

Points of the `m`-triangle are written `(a, b)` for barycentric coordinates `(a, b, m - a - b)`,
with arrows along `(1, 0)`, `(-1, 1)` and `(0, -1)`, of double weight inside and single weight
along the sides.  A straight path along `b = m - i` starts on the side `a = 0`; a straight path
along `c = m - j` starts on the side `b = 0`.  This file evaluates the skew form of the triangle
on two such paths; these are the commutation exponents of the path monomials in the cluster
realisation of `U_q(sl_m)`.
-/

namespace QuantumGroup.ClusterTriangle

/-- Twice the weight of the arrow from `u` in direction `(1, 0)`, if it ends at `v`. -/
def stepA (u v : ℤ × ℤ) : ℤ :=
  if v.1 = u.1 + 1 ∧ v.2 = u.2 then (if u.2 = 0 then 1 else 2) else 0

/-- Twice the weight of the arrow from `u` in direction `(-1, 1)`, if it ends at `v`. -/
def stepB (m : ℕ) (u v : ℤ × ℤ) : ℤ :=
  if v.1 + 1 = u.1 ∧ v.2 = u.2 + 1 then (if u.1 + u.2 = m then 1 else 2) else 0

/-- Twice the weight of the arrow from `u` in direction `(0, -1)`, if it ends at `v`. -/
def stepC (u v : ℤ × ℤ) : ℤ :=
  if v.1 = u.1 ∧ v.2 + 1 = u.2 then (if u.1 = 0 then 1 else 2) else 0

/-- `stepA` in coordinates. -/
theorem stepA_mk (a b a' b' : ℤ) : stepA (a, b) (a', b') =
    if a' = a + 1 ∧ b' = b then (if b = 0 then 1 else 2) else 0 := rfl

/-- `stepB` in coordinates. -/
theorem stepB_mk (m : ℕ) (a b a' b' : ℤ) : stepB m (a, b) (a', b') =
    if a' + 1 = a ∧ b' = b + 1 then (if a + b = m then 1 else 2) else 0 := rfl

/-- `stepC` in coordinates. -/
theorem stepC_mk (a b a' b' : ℤ) : stepC (a, b) (a', b') =
    if a' = a ∧ b' + 1 = b then (if a = 0 then 1 else 2) else 0 := rfl

/-- Twice the exchange form of the `m`-triangle on two of its points. -/
def kernel (m : ℕ) (u v : ℤ × ℤ) : ℤ :=
  stepA v u - stepA u v + (stepB m v u - stepB m u v) + (stepC v u - stepC u v)

/-- The `k`th point of the path `b = m - i`. -/
def rowPoint (m i k : ℕ) : ℤ × ℤ := (k, (m : ℤ) - i)

/-- The `s`th point of the path `c = m - j`. -/
def diagPoint (j s : ℕ) : ℤ × ℤ := ((j : ℤ) - s, s)

/-- The form on an initial segment of `b = m - i` against one of `b = m - i'`. -/
def rowPairing (m i K i' T : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range (T + 1),
    kernel m (rowPoint m i k) (rowPoint m i' t)

/-- The form on an initial segment of `c = m - i` against one of `c = m - i'`. -/
def diagPairing (m i K i' T : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range (T + 1),
    kernel m (diagPoint i k) (diagPoint i' t)

/-- The form on an initial segment of `b = m - i` against one of `c = m - j`. -/
def crossPairing (m i K j s : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range (s + 1),
    kernel m (rowPoint m i k) (diagPoint j t)

/-- The kernel is skew. -/
theorem kernel_swap (m : ℕ) (u v : ℤ × ℤ) : kernel m v u = -kernel m u v := by
  simp only [kernel]
  ring

/-- Reversing the order of two row segments negates their pairing. -/
theorem rowPairing_swap (m i K i' T : ℕ) : rowPairing m i' T i K = -rowPairing m i K i' T := by
  simp only [rowPairing]
  rw [Finset.sum_comm]
  simp only [kernel_swap m (rowPoint m i _), Finset.sum_neg_distrib]

/-- The cyclic symmetry of the triangle carries row segments to diagonal segments. -/
theorem diagPairing_eq (m i K i' T : ℕ) : diagPairing m i K i' T = rowPairing m i K i' T := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  have hA : ∀ a b a' b' : ℕ, stepB m (diagPoint a b) (diagPoint a' b') =
      stepA (rowPoint m a b) (rowPoint m a' b') := fun a b a' b' => by
    simp only [stepA_mk, stepB_mk, rowPoint, diagPoint]; omega
  have hB : ∀ a b a' b' : ℕ, stepC (diagPoint a b) (diagPoint a' b') =
      stepB m (rowPoint m a b) (rowPoint m a' b') := fun a b a' b' => by
    simp only [stepB_mk, stepC_mk, rowPoint, diagPoint]; omega
  have hC : ∀ a b a' b' : ℕ, stepA (diagPoint a b) (diagPoint a' b') =
      stepC (rowPoint m a b) (rowPoint m a' b') := fun a b a' b' => by
    simp only [stepA_mk, stepC_mk, rowPoint, diagPoint]; omega
  simp only [kernel, hA, hB, hC]
  ring

/-- The kernel on two points of one row. -/
theorem kernel_rowPoint_self {m i : ℕ} (hi : i < m) (k t : ℕ) :
    kernel m (rowPoint m i k) (rowPoint m i t) =
      (if t = k + 1 then -2 else 0) + (if t + 1 = k then 2 else 0) := by
  have hA : ∀ a b : ℕ, stepA (rowPoint m i a) (rowPoint m i b) = if b = a + 1 then 2 else 0 :=
    fun a b => by simp only [stepA_mk, rowPoint, and_true]; omega
  have hB : ∀ a b : ℕ, stepB m (rowPoint m i a) (rowPoint m i b) = 0 :=
    fun a b => by simp only [stepB_mk, rowPoint]; omega
  have hC : ∀ a b : ℕ, stepC (rowPoint m i a) (rowPoint m i b) = 0 :=
    fun a b => by simp only [stepC_mk, rowPoint]; omega
  simp only [kernel, hA, hB, hC]
  omega

/-- The kernel on points of neighbouring rows. -/
theorem kernel_rowPoint_succ {m i : ℕ} (k t : ℕ) (hk : k ≤ i) :
    kernel m (rowPoint m i k) (rowPoint m (i + 1) t) =
      (if t = k then (if k = 0 then -1 else -2) else 0) +
        (if t = k + 1 then (if k = i then 1 else 2) else 0) := by
  have h1 : stepA (rowPoint m i k) (rowPoint m (i + 1) t) = 0 := by
    simp only [stepA_mk, rowPoint]; omega
  have h2 : stepA (rowPoint m (i + 1) t) (rowPoint m i k) = 0 := by
    simp only [stepA_mk, rowPoint]; omega
  have h3 : stepB m (rowPoint m i k) (rowPoint m (i + 1) t) = 0 := by
    simp only [stepB_mk, rowPoint]; omega
  have h4 : stepB m (rowPoint m (i + 1) t) (rowPoint m i k) =
      if t = k + 1 then (if k = i then 1 else 2) else 0 := by
    simp only [stepB_mk, rowPoint]; omega
  have h5 : stepC (rowPoint m (i + 1) t) (rowPoint m i k) = 0 := by
    simp only [stepC_mk, rowPoint]; omega
  have h6 : stepC (rowPoint m i k) (rowPoint m (i + 1) t) =
      if t = k then (if k = 0 then 1 else 2) else 0 := by
    simp only [stepC_mk, rowPoint]; omega
  rw [kernel, h1, h2, h3, h4, h5, h6]
  omega

/-- The kernel on a point of a row and a point of a diagonal. -/
theorem kernel_rowPoint_diagPoint {m i j : ℕ} (hi : i < m) (hj : j < m) (k t : ℕ) (hk : k ≤ i)
    (ht : t ≤ j) :
    kernel m (rowPoint m i k) (diagPoint j t) =
      (if t + i = m ∧ k + m = i + j + 1 then 2 else 0) -
      (if t + i = m ∧ k + 1 + m = i + j then 2 else 0) +
      (if t + (i + 1) = m ∧ k + m = i + j then 2 else 0) -
      (if t + i = m + 1 ∧ k + m = i + j then 2 else 0) -
      (if t + (i + 1) = m ∧ k + m = i + j + 1 then (if k = 0 then 1 else 2) else 0) +
      (if t + i = m + 1 ∧ k + 1 + m = i + j then (if k = 0 then 1 else 2) else 0) := by
  have h1 : stepA (diagPoint j t) (rowPoint m i k) =
      if t + i = m ∧ k + m = i + j + 1 then 2 else 0 := by
    simp only [stepA_mk, rowPoint, diagPoint]; omega
  have h2 : stepA (rowPoint m i k) (diagPoint j t) =
      if t + i = m ∧ k + 1 + m = i + j then 2 else 0 := by
    simp only [stepA_mk, rowPoint, diagPoint]; omega
  have h3 : stepB m (diagPoint j t) (rowPoint m i k) =
      if t + (i + 1) = m ∧ k + m = i + j then 2 else 0 := by
    simp only [stepB_mk, rowPoint, diagPoint]; omega
  have h4 : stepB m (rowPoint m i k) (diagPoint j t) =
      if t + i = m + 1 ∧ k + m = i + j then 2 else 0 := by
    simp only [stepB_mk, rowPoint, diagPoint]; omega
  have h5 : stepC (diagPoint j t) (rowPoint m i k) =
      if t + i = m + 1 ∧ k + 1 + m = i + j then (if k = 0 then 1 else 2) else 0 := by
    simp only [stepC_mk, rowPoint, diagPoint]; omega
  have h6 : stepC (rowPoint m i k) (diagPoint j t) =
      if t + (i + 1) = m ∧ k + m = i + j + 1 then (if k = 0 then 1 else 2) else 0 := by
    simp only [stepC_mk, rowPoint, diagPoint]; omega
  rw [kernel, h1, h2, h3, h4, h5, h6]
  ring

/-- Two initial segments of one row: only the order of their lengths matters. -/
theorem rowPairing_self {m i : ℕ} (hi : i < m) (K T : ℕ) (hK : K ≤ i) (hT : T ≤ i) :
    rowPairing m i K i T = if K < T then -2 else if T < K then 2 else 0 := by
  have inner : ∀ k ≤ i, ∀ T ≤ i, ∑ t ∈ Finset.range (T + 1),
      kernel m (rowPoint m i k) (rowPoint m i t) =
        (if k + 1 ≤ T then -2 else 0) + (if 1 ≤ k ∧ k ≤ T + 1 then 2 else 0) := by
    intro k hk T hT
    induction T with
    | zero =>
      rw [Finset.sum_range_one, kernel_rowPoint_self hi]
      omega
    | succ T ih =>
      rw [Finset.sum_range_succ, ih (by omega), kernel_rowPoint_self hi]
      omega
  unfold rowPairing
  induction K with
  | zero => rw [Finset.sum_range_one, inner 0 (by omega) T hT]; omega
  | succ K ih =>
    rw [Finset.sum_range_succ, ih (by omega), inner (K + 1) hK T hT]
    omega

/-- Initial segments of neighbouring rows. -/
theorem rowPairing_succ {m i : ℕ} (hi : 1 ≤ i) (K T : ℕ) (hK : K ≤ i)
    (hT : T ≤ i + 1) :
    rowPairing m i K (i + 1) T =
      if T ≤ K then -1 else if K = i ∧ T = i + 1 then 0 else 1 := by
  have inner : ∀ k ≤ i, ∀ T ≤ i + 1, ∑ t ∈ Finset.range (T + 1),
      kernel m (rowPoint m i k) (rowPoint m (i + 1) t) =
        (if k ≤ T then (if k = 0 then -1 else -2) else 0) +
          (if k + 1 ≤ T then (if k = i then 1 else 2) else 0) := by
    intro k hk T hT
    induction T with
    | zero =>
      rw [Finset.sum_range_one, kernel_rowPoint_succ _ _ hk]
      omega
    | succ T ih =>
      rw [Finset.sum_range_succ, ih (by omega), kernel_rowPoint_succ _ _ hk]
      omega
  unfold rowPairing
  induction K with
  | zero => rw [Finset.sum_range_one, inner 0 (by omega) T hT]; omega
  | succ K ih =>
    rw [Finset.sum_range_succ, ih (by omega), inner (K + 1) hK T hT]
    omega

/-- Rows at distance at least two do not interact. -/
theorem rowPairing_far {m i i' : ℕ} (h : i + 1 < i' ∨ i' + 1 < i) (K T : ℕ) :
    rowPairing m i K i' T = 0 := by
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
  have h0 : ∀ a a' : ℕ, (a + 1 < a' ∨ a' + 1 < a) → ∀ x y : ℕ,
      stepA (rowPoint m a x) (rowPoint m a' y) = 0 ∧
      stepB m (rowPoint m a x) (rowPoint m a' y) = 0 ∧
      stepC (rowPoint m a x) (rowPoint m a' y) = 0 := fun a a' ha x y => by
    simp only [stepA_mk, stepB_mk, stepC_mk, rowPoint]
    refine ⟨if_neg ?_, if_neg ?_, if_neg ?_⟩ <;> omega
  obtain ⟨a1, b1, c1⟩ := h0 i i' h k t
  obtain ⟨a2, b2, c2⟩ := h0 i' i h.symm t k
  rw [kernel, a1, b1, c1, a2, b2, c2]
  rfl

/-- The sum over `t ≤ s` of a term supported at `t + c = d`. -/
theorem sum_range_ite_add_eq (s c d : ℕ) (P : Prop) [Decidable P] (w : ℤ) :
    ∑ t ∈ Finset.range (s + 1), (if t + c = d ∧ P then w else 0) =
      if c ≤ d ∧ d ≤ s + c ∧ P then w else 0 := by
  by_cases hP : P
  · induction s with
    | zero => simp only [Nat.zero_add, Finset.sum_range_one, hP, and_true]; (repeat' split) <;> omega
    | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [hP, and_true]
      (repeat' split) <;> omega
  · simp [hP]

/-- `sum_range_ite_add_eq` with the conjunction in the other order. -/
theorem sum_range_ite_and_add_eq (s c d : ℕ) (P : Prop) [Decidable P] (w : ℤ) :
    ∑ t ∈ Finset.range (s + 1), (if P ∧ t + c = d then w else 0) =
      if c ≤ d ∧ d ≤ s + c ∧ P then w else 0 := by
  simp only [and_comm (a := P), sum_range_ite_add_eq]

/-- A row segment against a diagonal segment: they interact only near their intersection. -/
theorem crossPairing_eq {m i j : ℕ} (hi' : i < m) (hj : 1 ≤ j) (hj' : j < m)
    (K s : ℕ) (hK : K ≤ i) (hs : s ≤ j) :
    crossPairing m i K j s =
      if i + j + 1 = m then (if s = j then -1 else 0)
      else if i + j = m then
        (if s = j then 2 else 0) + (if K = 0 ∧ s + 1 = j then 2 else 0)
      else if m < i + j then
        (if K + m = i + j ∧ s + 1 + i = m then 2 else 0) -
          (if K + 1 + m = i + j ∧ s + i = m then 2 else 0) -
          (if i + j = m + 1 ∧ s = j then 1 else 0)
      else 0 := by
  have point : ∀ k ≤ i, ∀ t ≤ j, kernel m (rowPoint m i k) (diagPoint j t) =
      (if t + i = m ∧ k + m = i + j + 1 then 2 else 0) -
      (if t + i = m ∧ k + (m + 1) = i + j then 2 else 0) +
      (if t + (i + 1) = m ∧ k + m = i + j then 2 else 0) -
      (if t + i = m + 1 ∧ k + m = i + j then 2 else 0) -
      (if t + (i + 1) = m ∧ k + m = i + j + 1 then (if i + j + 1 = m then 1 else 2) else 0) +
      (if t + i = m + 1 ∧ k + (m + 1) = i + j then (if i + j = m + 1 then 1 else 2) else 0) := by
    intro k hk t ht
    have e : k + (m + 1) = i + j ↔ k + 1 + m = i + j := by omega
    have e1 : (if t + (i + 1) = m ∧ k + m = i + j + 1 then (if k = 0 then (1 : ℤ) else 2) else 0) =
        if t + (i + 1) = m ∧ k + m = i + j + 1 then (if i + j + 1 = m then 1 else 2) else 0 := by
      (repeat' split) <;> omega
    have e2 : (if t + i = m + 1 ∧ k + 1 + m = i + j then (if k = 0 then (1 : ℤ) else 2) else 0) =
        if t + i = m + 1 ∧ k + 1 + m = i + j then (if i + j = m + 1 then 1 else 2) else 0 := by
      (repeat' split) <;> omega
    rw [kernel_rowPoint_diagPoint hi' hj' k t hk ht, e1, e2]
    simp only [e]
  unfold crossPairing
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun t ht => point k
    (by rw [Finset.mem_range] at hk; omega) t (by rw [Finset.mem_range] at ht; omega)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_range_ite_add_eq, ← and_assoc]
  simp only [sum_range_ite_and_add_eq]
  by_cases hlow : s + i + 1 < m
  · simp (disch := omega) only [if_neg]
    omega
  by_cases hhigh : m < s + i
  · by_cases hij : i + j = m + 1 <;> simp (disch := omega) only [if_pos, if_neg] <;> omega
  obtain hsi | hsi : s + i + 1 = m ∨ s + i = m := by omega
  · simp (disch := omega) only [if_pos, if_neg]
    omega
  · simp (disch := omega) only [if_pos, if_neg]
    omega

end QuantumGroup.ClusterTriangle
