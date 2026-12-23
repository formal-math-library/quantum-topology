/-
Relations among the loop generators of an elliptic braid family in a group.
-/
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# Relations among the loop generators of elliptic braids

Let `T 0, …, T (m - 1)` be elements of a group satisfying the braid relations, let `x` commute
with every `T i`, `i ≥ 1`, and satisfy `T₀ x T₀ x = x T₀ x T₀`. The elements
`loopGen T x i`, defined by `x₀ = x` and `xᵢ₊₁ = Tᵢ xᵢ Tᵢ`, then commute pairwise, `T j` commutes
with `xᵢ` for `i ∉ {j, j + 1}`, and the product `loopProd T x i` of the first `i` of them commutes
with `T j` for `j + 1 ≠ i`. For a second such element `y` with `T₀ y T₀ x = x T₀ y T₀⁻¹` one gets
the cross relation `x y₁ = y₁ x T₀²`, and the relation of the closed torus, that the product of
all loop generators of `y` commutes with those of `x`, is equivalent to the single relation
`x⁻¹ y x y⁻¹ = T₀ ⋯ Tₘ₋₁² ⋯ T₀`, whose right side is the loop of the first point around all the
others.

These are the group-theoretic steps in building a representation of an elliptic braid group
from one pair of loop operators and the braiding.
-/

namespace EllipticBraidRelations

variable {G : Type*} [Group G]

/-- The loop generators: `x₀ = x` and `xᵢ₊₁ = Tᵢ xᵢ Tᵢ`. -/
def loopGen (T : ℕ → G) (x : G) : ℕ → G
  | 0 => x
  | i + 1 => T i * loopGen T x i * T i

/-- The loop generator `0` is the given element. -/
@[simp] theorem loopGen_zero (T : ℕ → G) (x : G) : loopGen T x 0 = x := rfl

/-- The next loop generator is the previous one between two copies of the braid generator. -/
theorem loopGen_succ (T : ℕ → G) (x : G) (i : ℕ) :
    loopGen T x (i + 1) = T i * loopGen T x i * T i := rfl

/-- The product `x₀ x₁ ⋯ xᵢ₋₁` of the first `i` loop generators. -/
def loopProd (T : ℕ → G) (x : G) : ℕ → G
  | 0 => 1
  | i + 1 => loopProd T x i * loopGen T x i

/-- The product of no loop generators is one. -/
@[simp] theorem loopProd_zero (T : ℕ → G) (x : G) : loopProd T x 0 = 1 := rfl

/-- The product of loop generators grows on the right. -/
theorem loopProd_succ (T : ℕ → G) (x : G) (i : ℕ) :
    loopProd T x (i + 1) = loopProd T x i * loopGen T x i := rfl

/-- An element commutes with the `i`-th loop generator if it commutes with `x` and with all
`T k`, `k < i`. -/
theorem commute_loopGen_of_forall {T : ℕ → G} {x g : G} (hgx : Commute g x) :
    ∀ {i : ℕ}, (∀ k < i, Commute g (T k)) → Commute g (loopGen T x i)
  | 0, _ => hgx
  | i + 1, h =>
    (((h i i.lt_succ_self).mul_right
      (commute_loopGen_of_forall hgx fun k hk => h k (hk.trans i.lt_succ_self))).mul_right
      (h i i.lt_succ_self))

variable {m : ℕ} {T : ℕ → G} {x y : G}

/-- `T j` commutes with the `i`-th loop generator for `i < j`. -/
theorem commute_T_loopGen_of_lt
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hx : ∀ i, 1 ≤ i → i < m → Commute (T i) x) {i j : ℕ} (hij : i < j) (hj : j < m) :
    Commute (T j) (loopGen T x i) :=
  commute_loopGen_of_forall (hx j (by omega) hj) fun k hk => (hc k j (by omega) hj).symm

/-- `T j` commutes with the `i`-th loop generator for `j + 2 ≤ i`. -/
theorem commute_T_loopGen_of_add_two_le
    (hb : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hx : ∀ i, 1 ≤ i → i < m → Commute (T i) x) :
    ∀ {i j : ℕ}, j + 2 ≤ i → i ≤ m → Commute (T j) (loopGen T x i)
  | 0, _, h, _ => absurd h (by omega)
  | i + 1, j, h, hi => by
    rcases Nat.lt_or_ge (j + 1) i with hlt | hge
    · have h1 : Commute (T j) (T i) := hc j i (by omega) (by omega)
      have h2 : Commute (T j) (loopGen T x i) :=
        commute_T_loopGen_of_add_two_le hb hc hx (by omega) (by omega)
      exact (h1.mul_right h2).mul_right h1
    · obtain rfl : i = j + 1 := by omega
      set a := loopGen T x j
      set s := T j
      set r := T (j + 1)
      have e : s * r * s = r * s * r := hb j (by omega)
      have ha : r * a = a * r := commute_T_loopGen_of_lt hc hx (by omega) (by omega)
      show s * (r * (s * a * s) * r) = r * (s * a * s) * r * s
      calc s * (r * (s * a * s) * r) = (s * r * s) * a * (s * r) := by group
        _ = r * s * (r * a) * (s * r) := by rw [e]; group
        _ = r * s * (a * r) * (s * r) := by rw [ha]
        _ = r * s * a * (r * s * r) := by group
        _ = r * s * a * (s * r * s) := by rw [e]
        _ = r * (s * a * s) * r * s := by group

/-- The loop generators commute pairwise. -/
theorem commute_loopGen_loopGen
    (hb : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hx : ∀ i, 1 ≤ i → i < m → Commute (T i) x)
    (hx0 : 0 < m → T 0 * x * T 0 * x = x * T 0 * x * T 0) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    Commute (loopGen T x i) (loopGen T x j) := by
  have key : ∀ i j, i < j → j ≤ m → Commute (loopGen T x i) (loopGen T x j) := by
    intro i
    induction i with
    | zero =>
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ hj
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · show x * (T 0 * x * T 0) = T 0 * x * T 0 * x
          rw [hx0 (by omega)]
          group
        · have h1 : Commute x (T j) := (hx j hpos (by omega)).symm
          exact (h1.mul_right (ih hpos (by omega))).mul_right h1
    | succ i ih =>
      intro j hij hj
      have h1 : Commute (T i) (loopGen T x j) :=
        commute_T_loopGen_of_add_two_le hb hc hx (by omega) hj
      exact (h1.mul_left (ih j (by omega) hj)).mul_left h1
  rcases lt_trichotomy i j with h | rfl | h
  · exact key i j h hj
  · rfl
  · exact (key j i h hi).symm

/-- `T i` commutes with `xᵢ xᵢ₊₁`. -/
theorem commute_T_loopGen_mul_loopGen
    (hb : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hx : ∀ i, 1 ≤ i → i < m → Commute (T i) x)
    (hx0 : 0 < m → T 0 * x * T 0 * x = x * T 0 * x * T 0) {i : ℕ} (hi : i < m) :
    Commute (T i) (loopGen T x i * loopGen T x (i + 1)) := by
  have h : loopGen T x (i + 1) * loopGen T x i = loopGen T x i * loopGen T x (i + 1) :=
    (commute_loopGen_loopGen hb hc hx hx0 hi hi.le).eq
  show T i * (loopGen T x i * loopGen T x (i + 1)) =
    loopGen T x i * loopGen T x (i + 1) * T i
  conv_rhs => rw [← h]
  rw [loopGen_succ]
  group

/-- `T j` commutes with the product of the first `i` loop generators, unless `j + 1 = i`. -/
theorem commute_T_loopProd
    (hb : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hx : ∀ i, 1 ≤ i → i < m → Commute (T i) x)
    (hx0 : 0 < m → T 0 * x * T 0 * x = x * T 0 * x * T 0) :
    ∀ {i j : ℕ}, j + 1 ≠ i → i ≤ m + 1 → j < m → Commute (T j) (loopProd T x i)
  | 0, _, _, _, _ => Commute.one_right _
  | 1, j, h, _, hj => by
    rw [loopProd_succ, loopProd_zero, one_mul]
    exact commute_T_loopGen_of_lt hc hx (by omega) hj
  | i + 2, j, h, hi, hj => by
    rcases eq_or_ne j i with rfl | hne
    · rw [loopProd_succ, loopProd_succ, mul_assoc]
      exact (commute_T_loopProd hb hc hx hx0 (by omega) (by omega) hj).mul_right
        (commute_T_loopGen_mul_loopGen hb hc hx hx0 hj)
    · refine (commute_T_loopProd hb hc hx hx0 (i := i + 1) (by omega) (by omega) hj).mul_right ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact commute_T_loopGen_of_add_two_le hb hc hx (by omega) (by omega)
      · exact commute_T_loopGen_of_lt hc hx (by omega) hj

/-- An element that commutes with every `T j` and with `x` commutes with every loop generator. -/
theorem commute_loopGen {g : G} (hgT : ∀ j < m, Commute g (T j)) (hgx : Commute g x) {i : ℕ}
    (hi : i ≤ m) : Commute g (loopGen T x i) :=
  commute_loopGen_of_forall hgx fun k hk => hgT k (by omega)

/-- If the full product of the loop generators of `y` commutes with `x`, it commutes with all
loop generators of `x`. -/
theorem commute_loopProd_loopGen
    (hb : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hy : ∀ i, 1 ≤ i → i < m → Commute (T i) y)
    (hy0 : 0 < m → T 0 * y * T 0 * y = y * T 0 * y * T 0)
    (h : Commute (loopProd T y (m + 1)) x) {i : ℕ} (hi : i ≤ m) :
    Commute (loopProd T y (m + 1)) (loopGen T x i) :=
  commute_loopGen
    (fun j hj => (commute_T_loopProd hb hc hy hy0 (i := m + 1) (j := j) (by omega) le_rfl hj).symm)
    h hi

/-- The cross relation `x y₁ = y₁ x T₀²` follows from `T₀ y T₀ x = x T₀ y T₀⁻¹`. -/
theorem mul_loopGen_one (hxy : T 0 * y * T 0 * x = x * T 0 * y * (T 0)⁻¹) :
    x * loopGen T y 1 = loopGen T y 1 * x * T 0 ^ 2 := by
  rw [loopGen_succ, loopGen_zero, hxy]
  group

/-- The product `T₀ T₁ ⋯ Tᵢ₋₁`. -/
def ascProd (T : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => ascProd T i * T i

/-- The loop of the first point around the points `1, …, i`, that is
`T₀ T₁ ⋯ Tᵢ₋₁ Tᵢ₋₁ ⋯ T₁ T₀`. -/
def pointLoop (T : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => ascProd T i * T i ^ 2 * (ascProd T i)⁻¹ * pointLoop T i

/-- The empty ascending product is one. -/
@[simp] theorem ascProd_zero (T : ℕ → G) : ascProd T 0 = 1 := rfl

/-- The ascending product grows on the right. -/
theorem ascProd_succ (T : ℕ → G) (i : ℕ) : ascProd T (i + 1) = ascProd T i * T i := rfl

/-- The point loop of no strands is one. -/
@[simp] theorem pointLoop_zero (T : ℕ → G) : pointLoop T 0 = 1 := rfl

/-- The next point loop adds a conjugated square of a generator on the left. -/
theorem pointLoop_succ (T : ℕ → G) (i : ℕ) :
    pointLoop T (i + 1) = ascProd T i * T i ^ 2 * (ascProd T i)⁻¹ * pointLoop T i := rfl

/-- The product `T₀ T₁ ⋯ Tᵢ₋₁ Tᵢ₋₁ ⋯ T₁ T₀` as an ascending product times the descending one. -/
theorem pointLoop_eq_mul (T : ℕ → G) : ∀ i, pointLoop T i =
    ascProd T i * ((List.range i).map T).reverse.prod
  | 0 => by simp
  | i + 1 => by
    rw [pointLoop_succ, pointLoop_eq_mul T i, ascProd_succ, List.range_succ, List.map_append,
      List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.prod_cons, pow_two]
    group

/-- An element that commutes with the first `i` of the `T k` commutes with their ascending
product. -/
theorem commute_ascProd {g : G} : ∀ {i : ℕ}, (∀ k < i, Commute g (T k)) →
    Commute g (ascProd T i)
  | 0, _ => Commute.one_right g
  | i + 1, h =>
    (commute_ascProd fun k hk => h k (hk.trans i.lt_succ_self)).mul_right (h i i.lt_succ_self)

/-- An element that commutes with the first `i` of the `T k` commutes with the loop of the first
point around the next `i`. -/
theorem commute_pointLoop {g : G} : ∀ {i : ℕ}, (∀ k < i, Commute g (T k)) →
    Commute g (pointLoop T i)
  | 0, _ => Commute.one_right g
  | i + 1, h => by
    have h' : ∀ k < i, Commute g (T k) := fun k hk => h k (hk.trans i.lt_succ_self)
    exact ((((commute_ascProd h').mul_right ((h i i.lt_succ_self).pow_right 2))).mul_right
      (commute_ascProd h').inv_right).mul_right (commute_pointLoop h')

/-- The cross relation between `x` and the loop generators of `y`:
`x yᵢ₊₁ = yᵢ₊₁ x (T₀ ⋯ Tᵢ₋₁) Tᵢ² (T₀ ⋯ Tᵢ₋₁)⁻¹`. -/
theorem mul_loopGen_succ
    (hb : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hx : ∀ i, 1 ≤ i → i < m → Commute (T i) x)
    (hxy : T 0 * y * T 0 * x = x * T 0 * y * (T 0)⁻¹) :
    ∀ {i : ℕ}, i < m → x * loopGen T y (i + 1) =
      loopGen T y (i + 1) * x * (ascProd T i * T i ^ 2 * (ascProd T i)⁻¹)
  | 0, _ => by
    rw [ascProd_zero, one_mul, inv_one, mul_one]
    exact mul_loopGen_one hxy
  | i + 1, hi => by
    have ih := mul_loopGen_succ hb hc hx hxy (i := i) (by omega)
    set a := loopGen T y (i + 1)
    set p := ascProd T i
    set s := T i
    set r := T (i + 1)
    have hrx : r * x = x * r := hx (i + 1) (by omega) hi
    have hp : Commute r p := commute_ascProd fun k hk => (hc k (i + 1) (by omega) hi).symm
    have e : s * r * s = r * s * r := hb i hi
    have conjPow : r⁻¹ * s ^ 2 * r = s * r ^ 2 * s⁻¹ := by
      calc r⁻¹ * s ^ 2 * r = r⁻¹ * s * (s * r * s) * s⁻¹ := by rw [pow_two]; group
        _ = r⁻¹ * s * r * (s * r) * s⁻¹ := by rw [e]; group
        _ = r⁻¹ * (s * r * s) * r * s⁻¹ := by group
        _ = r⁻¹ * (r * s * r) * r * s⁻¹ := by rw [e]
        _ = s * r ^ 2 * s⁻¹ := by rw [pow_two]; group
    have key : r⁻¹ * (p * s ^ 2 * p⁻¹) * r = p * s * r ^ 2 * (p * s)⁻¹ := by
      calc r⁻¹ * (p * s ^ 2 * p⁻¹) * r = (r⁻¹ * p) * s ^ 2 * (p⁻¹ * r) := by group
        _ = (p * r⁻¹) * s ^ 2 * (r * p⁻¹) := by rw [hp.inv_left.eq, hp.inv_right.eq]
        _ = p * (r⁻¹ * s ^ 2 * r) * p⁻¹ := by group
        _ = p * s * r ^ 2 * (p * s)⁻¹ := by rw [conjPow]; group
    show x * (r * a * r) = r * a * r * x * (ascProd T (i + 1) * r ^ 2 * (ascProd T (i + 1))⁻¹)
    rw [ascProd_succ, ← key]
    calc x * (r * a * r) = (x * r) * a * r := by group
      _ = r * (x * a) * r := by rw [← hrx]; group
      _ = r * a * x * (p * s ^ 2 * p⁻¹) * r := by rw [ih]; group
      _ = r * a * (r * x) * (r⁻¹ * (p * s ^ 2 * p⁻¹) * r) := by rw [hrx]; group
      _ = r * a * r * x * (r⁻¹ * (p * s ^ 2 * p⁻¹) * r) := by group

/-- The relation of the closed torus: the product of all loop generators of `y` commutes with `x` if
and only if `x⁻¹ y x y⁻¹` is the loop of the first point around all the others. -/
theorem commute_loopProd_iff
    (hb : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → Commute (T i) (T j))
    (hx : ∀ i, 1 ≤ i → i < m → Commute (T i) x)
    (hy : ∀ i, 1 ≤ i → i < m → Commute (T i) y)
    (hy0 : 0 < m → T 0 * y * T 0 * y = y * T 0 * y * T 0)
    (hxy : 0 < m → T 0 * y * T 0 * x = x * T 0 * y * (T 0)⁻¹) :
    Commute (loopProd T y (m + 1)) x ↔ x⁻¹ * y * x * y⁻¹ = pointLoop T m := by
  have key : ∀ i ≤ m, x * y⁻¹ * loopProd T y (i + 1) =
      y⁻¹ * loopProd T y (i + 1) * x * pointLoop T i := by
    intro i hi
    induction i with
    | zero => simp [loopProd_succ]
    | succ i ih =>
      have h1 := mul_loopGen_succ hb hc hx (hxy (by omega)) (i := i) (by omega)
      have h2 : Commute (pointLoop T i) (loopGen T y (i + 1)) :=
        (commute_pointLoop fun k hk =>
          (commute_T_loopGen_of_add_two_le hb hc hy (by omega) (by omega)).symm).symm
      rw [loopProd_succ T y (i + 1), pointLoop_succ]
      calc x * y⁻¹ * (loopProd T y (i + 1) * loopGen T y (i + 1))
          = (x * y⁻¹ * loopProd T y (i + 1)) * loopGen T y (i + 1) := by group
        _ = y⁻¹ * loopProd T y (i + 1) * x * (pointLoop T i * loopGen T y (i + 1)) := by
            rw [ih (by omega)]; group
        _ = y⁻¹ * loopProd T y (i + 1) * (x * loopGen T y (i + 1)) * pointLoop T i := by
            rw [h2.eq]; group
        _ = _ := by rw [h1]; group
  have hPy : Commute (loopProd T y (m + 1)) y := by
    have : ∀ i ≤ m + 1, Commute y (loopProd T y i) := by
      intro i hi
      induction i with
      | zero => exact Commute.one_right _
      | succ i ih =>
        exact (ih (by omega)).mul_right
          (commute_loopGen_loopGen hb hc hy hy0 (Nat.zero_le m) (by omega : i ≤ m))
    exact (this (m + 1) le_rfl).symm
  have k := key m le_rfl
  set P := loopProd T y (m + 1)
  have hP : P * y⁻¹ = y⁻¹ * P := hPy.inv_right.eq
  constructor
  · intro h
    have e : P * (x * y⁻¹) = P * (y⁻¹ * x * pointLoop T m) := by
      rw [← mul_assoc, h.eq, mul_assoc x, hP, ← mul_assoc, k, ← hP]
      simp only [mul_assoc]
    rw [mul_assoc _ x, mul_left_cancel e]
    group
  · intro h
    rw [← h] at k
    have : x * P * y⁻¹ = P * x * y⁻¹ := by
      rw [mul_assoc x, hP, ← mul_assoc, k, ← hP]
      group
    exact (mul_right_cancel this).symm

end EllipticBraidRelations
