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

namespace Port.CharacterVariety.HandlebodyDensity

variable {G H : Type*} [Group G] [Group H]

/-- The product `x 0 * x 1 * ⋯ * x (n - 1)`. -/
def prefixProd (x : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => prefixProd x n * x n

/-- The empty product is `1`. -/
@[simp] lemma prefixProd_zero (x : ℕ → G) : prefixProd x 0 = 1 := rfl

/-- One more factor multiplies on the right. -/
lemma prefixProd_succ (x : ℕ → G) (n : ℕ) : prefixProd x (n + 1) = prefixProd x n * x n := rfl

/-- The product `x j * ⋯ * x (g - 1)`, for `j ≤ g`. -/
def suffixProd (g : ℕ) (x : ℕ → G) (j : ℕ) : G := (prefixProd x j)⁻¹ * prefixProd x g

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

/-- The tuple of a representation that extends over the handlebody of the upper sheet times an
interval: all arcs go to `1`. -/
def handlebody (x : ℕ → G) : Tuple G := ⟨x, 1⟩

/-- The relation of the surface group of genus `g`. -/
def Relation (g : ℕ) (P : Tuple G) : Prop := prefixProd P.y g = prefixProd P.x g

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

/-- A twist is well placed on a surface of genus `g` when its curve lies there. -/
def Valid (g : ℕ) : Twist → Prop
  | handle i => i < g
  | inner j => j ≤ g
  | outer j => j ≤ g

end Twist

end Port.CharacterVariety.HandlebodyDensity
