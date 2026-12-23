import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Group

/-!
# Twists of a doubled planar surface, on tuples

The closed surface of genus `g` is the double of a disc with `g` holes. With loops `x i` around
the holes on the upper sheet and arcs `s i` across the holes, its group is presented by the one
relation `∏ s i * x i * (s i)⁻¹ = ∏ x i`. A value of the generators in a group
`G` is a tuple.

The twists along the holes, along the curves around the first `j` holes on the upper sheet and
around the last holes from the `j`-th on on the lower sheet act on tuples. They make sense with
any element commuting with the twisted curve in place of that curve.
-/

namespace Canon.CharacterVariety.HandlebodyDensity

variable {G H : Type*} [Group G] [Group H]

/-- The product `x 0 * x 1 * ⋯ * x (n - 1)`. -/
def prefixProd (x : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => prefixProd x n * x n

/-- The empty product is `1`. -/
@[simp] lemma prefixProd_zero (x : ℕ → G) : prefixProd x 0 = 1 := rfl

/-- One more factor multiplies on the right. -/
lemma prefixProd_succ (x : ℕ → G) (n : ℕ) : prefixProd x (n + 1) = prefixProd x n * x n := rfl

/-- Products of the first terms commute with homomorphisms. -/
lemma map_prefixProd (f : G →* H) (x : ℕ → G) (n : ℕ) :
    f (prefixProd x n) = prefixProd (f ∘ x) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [prefixProd_succ, ih]

/-- Products of the first terms only use those terms. -/
lemma prefixProd_congr {x y : ℕ → G} {n : ℕ} (h : ∀ i < n, x i = y i) :
    prefixProd x n = prefixProd y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixProd_succ, prefixProd_succ, ih fun i hi => h i (hi.trans n.lt_succ_self),
      h n n.lt_succ_self]

/-- Conjugating all factors conjugates the product. -/
lemma prefixProd_conj (a : G) (x : ℕ → G) (n : ℕ) :
    prefixProd (fun i => a * x i * a⁻¹) n = a * prefixProd x n * a⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [prefixProd_succ, prefixProd_succ, ih]; group

/-- The product `x j * ⋯ * x (g - 1)`, for `j ≤ g`. -/
def suffixProd (g : ℕ) (x : ℕ → G) (j : ℕ) : G := (prefixProd x j)⁻¹ * prefixProd x g

/-- The product of no last factors is `1`. -/
lemma suffixProd_self (g : ℕ) (x : ℕ → G) : suffixProd g x g = 1 := inv_mul_cancel _

/-- The product of all factors from the first on. -/
lemma suffixProd_zero (g : ℕ) (x : ℕ → G) : suffixProd g x 0 = prefixProd x g := by
  simp [suffixProd]

/-- The first of the last factors splits off. -/
lemma suffixProd_eq_mul (g : ℕ) (x : ℕ → G) (j : ℕ) :
    suffixProd g x j = x j * suffixProd g x (j + 1) := by
  simp [suffixProd, prefixProd_succ, mul_assoc]

/-- Products of the last terms commute with homomorphisms. -/
lemma map_suffixProd (f : G →* H) (g : ℕ) (x : ℕ → G) (j : ℕ) :
    f (suffixProd g x j) = suffixProd g (f ∘ x) j := by
  simp [suffixProd, map_prefixProd]

/-- Values of the generators: `x i` around the `i`-th hole, `s i` across it. -/
structure Tuple (G : Type*) where
  /-- The loops around the holes on the upper sheet. -/
  x : ℕ → G
  /-- The arcs across the holes. -/
  s : ℕ → G

namespace Tuple

/-- The loop around the `i`-th hole on the lower sheet. -/
def y (P : Tuple G) (i : ℕ) : G := P.s i * P.x i * (P.s i)⁻¹

/-- The image of a tuple under a map of groups. -/
def map (f : G → H) (P : Tuple G) : Tuple H := ⟨f ∘ P.x, f ∘ P.s⟩

/-- The lower loops commute with homomorphisms. -/
lemma y_map (f : G →* H) (P : Tuple G) : (P.map f).y = f ∘ P.y :=
  funext fun i => by simp [y, map]

/-- The tuple of a representation that extends over the handlebody of the upper sheet times an
interval: all arcs go to `1`. -/
def handlebody (x : ℕ → G) : Tuple G := ⟨x, 1⟩

/-- The relation of the surface group of genus `g`. -/
def Relation (g : ℕ) (P : Tuple G) : Prop := prefixProd P.y g = prefixProd P.x g

/-- A handlebody tuple satisfies the relation. -/
lemma relation_handlebody (g : ℕ) (x : ℕ → G) : Relation g (handlebody x) :=
  prefixProd_congr fun i _ => by simp [y, handlebody]

/-- Homomorphisms preserve the relation. -/
lemma Relation.map {g : ℕ} {P : Tuple G} (h : P.Relation g) (f : G →* H) :
    (P.map f).Relation g := by
  rw [Relation, y_map, ← map_prefixProd f, h, map_prefixProd f]
  rfl

end Tuple

/-- The twisted curves: the `i`-th hole, the curve around the first `j` holes on the upper sheet,
the curve around the holes from the `j`-th on on the lower sheet. -/
inductive Twist
  | handle (i : ℕ)
  | inner (j : ℕ)
  | outer (j : ℕ)

namespace Twist

/-- The element of the twisted curve. -/
def center (g : ℕ) : Twist → Tuple G → G
  | handle i, P => P.x i
  | inner j, P => prefixProd P.x j
  | outer j, P => suffixProd g P.y j

/-- The twist with `m` in place of the twisted curve. -/
def act : Twist → G → Tuple G → Tuple G
  | handle i, m, P => ⟨P.x, fun k => if k = i then P.s k * m else P.s k⟩
  | inner j, m, P => ⟨fun k => if k < j then m * P.x k * m⁻¹ else P.x k,
      fun k => if k < j then P.s k * m⁻¹ else P.s k⟩
  | outer j, m, P => ⟨P.x, fun k => if j ≤ k then m * P.s k else P.s k⟩

/-- The twist itself. -/
def self (g : ℕ) (τ : Twist) (P : Tuple G) : Tuple G := τ.act (τ.center g P) P

/-- Twisted curves commute with homomorphisms. -/
lemma center_map (f : G →* H) (g : ℕ) (τ : Twist) (P : Tuple G) :
    τ.center g (P.map f) = f (τ.center g P) := by
  cases τ with
  | handle i => rfl
  | inner j => exact (map_prefixProd f P.x j).symm
  | outer j => simp [center, map_suffixProd f, Tuple.y_map]

/-- Twisting commutes with homomorphisms. -/
lemma act_map (f : G →* H) (τ : Twist) (m : G) (P : Tuple G) :
    τ.act (f m) (P.map f) = (τ.act m P).map f := by
  cases τ <;> simp only [act, Tuple.map] <;> congr 1 <;> funext k <;>
    simp only [Function.comp_apply] <;> split_ifs <;> simp

/-- The twist itself commutes with homomorphisms. -/
lemma self_map (f : G →* H) (g : ℕ) (τ : Twist) (P : Tuple G) :
    τ.self g (P.map f) = (τ.self g P).map f := by
  rw [self, center_map, act_map]; rfl

/-- Twisting by `1` does nothing. -/
lemma act_one (τ : Twist) (P : Tuple G) : τ.act 1 P = P := by
  cases τ <;> simp only [act] <;> congr 1 <;> funext k <;> simp

/-- Two twists along one curve by commuting elements compose to the twist by their product. -/
lemma act_act {a b : G} (h : Commute a b) (τ : Twist) (P : Tuple G) :
    τ.act a (τ.act b P) = τ.act (a * b) P := by
  cases τ <;> simp only [act] <;> congr 1 <;> funext k <;> split_ifs <;>
    first | rfl | (rw [mul_assoc, h.eq]; done) | group

/-- Twisting does not move the products of at least as many factors as are twisted. -/
lemma prefixProd_inner {m : G} {P : Tuple G} {j : ℕ} (h : Commute m (prefixProd P.x j)) {k : ℕ}
    (hk : j ≤ k) : prefixProd ((inner j).act m P).x k = prefixProd P.x k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [prefixProd_congr (y := fun i => m * P.x i * m⁻¹) fun i hi => by simp [act, hi],
      prefixProd_conj, h.eq, mul_inv_cancel_right]
  | succ k hk ih =>
    rw [prefixProd_succ, prefixProd_succ, ih]
    simp [act, Nat.not_lt.2 hk]

/-- An inner twist fixes the loops of the lower sheet. -/
lemma y_inner (m : G) (P : Tuple G) (j : ℕ) : ((inner j).act m P).y = P.y := by
  funext k
  simp only [Tuple.y, act]
  split_ifs <;> group

/-- An outer twist conjugates the loops of the lower sheet from the `j`-th on. -/
lemma y_outer (m : G) (P : Tuple G) (j : ℕ) :
    ((outer j).act m P).y = fun k => if j ≤ k then m * P.y k * m⁻¹ else P.y k := by
  funext k
  simp only [Tuple.y, act]
  split_ifs <;> group

/-- Twisting the loops from the `j`-th on leaves the products from any earlier index alone. -/
lemma suffixProd_outer {g : ℕ} {m : G} {P : Tuple G} {j : ℕ} (hj : j ≤ g)
    (h : Commute m (suffixProd g P.y j)) {k : ℕ} (hk : k ≤ j) :
    suffixProd g ((outer j).act m P).y k = suffixProd g P.y k := by
  have key : ∀ n, n ≤ g - j → suffixProd g ((outer j).act m P).y (g - n) =
      m * suffixProd g P.y (g - n) * m⁻¹ := by
    intro n hn
    induction n with
    | zero => simp [suffixProd_self]
    | succ n ih =>
      have e : g - (n + 1) + 1 = g - n := by omega
      rw [suffixProd_eq_mul, suffixProd_eq_mul g P.y, e, ih (by omega), y_outer]
      simp only [show j ≤ g - (n + 1) by omega, if_true]
      group
  induction hk using Nat.decreasingInduction with
  | self =>
    have := key (g - j) le_rfl
    rw [Nat.sub_sub_self hj] at this
    rw [this, h.eq, mul_inv_cancel_right]
  | of_succ k hk ih =>
    rw [suffixProd_eq_mul, suffixProd_eq_mul g P.y, ih, y_outer]
    simp only [show ¬ j ≤ k by omega, if_false]

/-- A twist is well placed on a surface of genus `g` when its curve lies there. -/
def Valid (g : ℕ) : Twist → Prop
  | handle i => i < g
  | inner j => j ≤ g
  | outer j => j ≤ g

/-- An element commuting with the twisted curve does not move it. -/
lemma center_act {g : ℕ} {τ : Twist} (hτ : τ.Valid g) {m : G} {P : Tuple G}
    (h : Commute m (τ.center g P)) : τ.center g (τ.act m P) = τ.center g P := by
  cases τ with
  | handle i => rfl
  | inner j => exact prefixProd_inner h le_rfl
  | outer j => exact suffixProd_outer hτ h le_rfl

/-- The `n`-fold twist is the twist by the `n`-th power of the twisted curve. -/
lemma iterate_self {g : ℕ} {τ : Twist} (hτ : τ.Valid g) (P : Tuple G) (n : ℕ) :
    (τ.self g)^[n] P = τ.act (τ.center g P ^ n) P := by
  induction n with
  | zero => simp [act_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, self,
      center_act hτ (Commute.pow_self _ n), act_act (Commute.self_pow _ n), ← pow_succ']

/-- Twists by commuting elements preserve the relation. -/
lemma relation_act {g : ℕ} {τ : Twist} (hτ : τ.Valid g) {m : G} {P : Tuple G}
    (h : Commute m (τ.center g P)) (hP : P.Relation g) : (τ.act m P).Relation g := by
  cases τ with
  | handle i =>
    refine (prefixProd_congr fun k _ => ?_).trans hP
    simp only [Tuple.y, act]
    split_ifs with hk
    · subst hk
      have h' : m * P.x k = P.x k * m := h.eq
      rw [mul_inv_rev, mul_assoc (P.s k) m, h']
      group
    · rfl
  | inner j => rw [Tuple.Relation, prefixProd_inner h hτ, y_inner]; exact hP
  | outer j =>
    rw [Tuple.Relation, ← suffixProd_zero, suffixProd_outer hτ h (Nat.zero_le j),
      suffixProd_zero]
    exact hP

/-- A sequence of twists, the last of the list first. -/
def seq (g : ℕ) : List Twist → Tuple G → Tuple G
  | [], P => P
  | τ :: L, P => τ.self g (seq g L P)

/-- Sequences of twists commute with homomorphisms. -/
lemma seq_map (f : G →* H) (g : ℕ) (L : List Twist) (P : Tuple G) :
    seq g L (P.map f) = (seq g L P).map f := by
  induction L with
  | nil => rfl
  | cons τ L ih => simp only [seq]; rw [ih, self_map]

/-- A concatenated sequence is the composite. -/
lemma seq_append (g : ℕ) (L L' : List Twist) (P : Tuple G) :
    seq g (L ++ L') P = seq g L (seq g L' P) := by
  induction L with
  | nil => rfl
  | cons τ L ih => simp [seq, ih]

/-- A repeated twist is an iterate. -/
lemma seq_replicate (g : ℕ) (τ : Twist) (n : ℕ) (P : Tuple G) :
    seq g (List.replicate n τ) P = (τ.self g)^[n] P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, seq, ih, Function.iterate_succ_apply']

end Twist

end Canon.CharacterVariety.HandlebodyDensity
