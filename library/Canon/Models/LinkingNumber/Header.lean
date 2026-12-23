import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The linking number, by counting passages through a ray

Two disjoint loops `α` and `β` in space give a square `(u, v) ↦ α u - β v` that never meets the
origin. We axiomatise what it means to assign to each square in space an integer that behaves
like the algebraic number of times it passes through a fixed ray. Applying such a count to the
square of differences yields the linking number.
-/

noncomputable section

open Set Function
open scoped unitInterval

local notation "ℝ³" =>
  EuclideanSpace ℝ (Fin 3)

namespace Linking

/-- Three-dimensional space, written as a threefold product of the real line. -/
abbrev E := ℝ × ℝ × ℝ

/-- The nonnegative half of the second coordinate axis, origin included. -/
def ray : Set E := {p | p.1 = 0 ∧ 0 ≤ p.2.1 ∧ p.2.2 = 0}

/-- A face of a cube: the coordinate with the given index is frozen at the given value, and the
two remaining coordinates parametrise the square in their original order. -/
def face (K : C(I × I × I, E)) :
    Fin 3 → I → C(I × I, E)
  | 0, a => K.comp ⟨fun p => (a, p.1, p.2), by fun_prop⟩
  | 1, a => K.comp ⟨fun p => (p.1, a, p.2), by fun_prop⟩
  | 2, a => K.comp ⟨fun p => (p.1, p.2, a), by fun_prop⟩

/-- The map changing the sign of the first coordinate and fixing the other two. -/
def mirror : C(E, E) :=
  ⟨fun p => (-p.1, p.2.1, p.2.2), by fun_prop⟩

/-- What is required of an integer `cnt F` for it to count algebraically how often the square `F`
passes through the ray. Squares off the ray and degenerate squares contribute nothing, the
boundary of a cube that avoids the origin has total zero, exchanging the parameters reverses the
sign, as does reflection for tori, and a standard transverse square has count `1`. -/
structure IsCount (cnt : C(I × I, E) → ℤ) : Prop where
  /-- The count vanishes on a square disjoint from the ray. -/
  van : ∀ S, (∀ p, S p ∉ ray) → cnt S = 0
  /-- For a cube that avoids the origin, the counts of the faces, taken with alternating signs,
  sum to zero. -/
  cube : ∀ K : C(I × I × I, E), (∀ p, K p ≠ 0) →
    cnt (face K 0 1) - cnt (face K 0 0) - (cnt (face K 1 1) - cnt (face K 1 0)) +
      (cnt (face K 2 1) - cnt (face K 2 0)) = 0
  /-- The count vanishes on a square that is a path in just one of its parameters. -/
  deg : ∀ δ : C(I, E), (∀ s, δ s ≠ 0) →
    cnt (δ.comp ContinuousMap.fst) = 0 ∧ cnt (δ.comp ContinuousMap.snd) = 0
  /-- The count is odd under interchange of the two parameters. -/
  swap : ∀ S : C(I × I, E), (∀ p, S p ≠ 0) → cnt (S.comp ContinuousMap.prodSwap) = -cnt S
  /-- The count is odd under reflection, for squares whose opposite sides agree. -/
  reflect : ∀ S : C(I × I, E), (∀ p, S p ≠ 0) → (∀ a, S (a, 0) = S (a, 1)) →
    (∀ b, S (0, b) = S (1, b)) → cnt (mirror.comp S) = -cnt S
  /-- The flat square whose centre is its only point on the ray has count one. -/
  std : cnt ⟨fun p => ((p.1 : ℝ) - 1 / 2, 1, (p.2 : ℝ) - 1 / 2), by fun_prop⟩ = 1

/-- The statement that a count obeying all the laws exists. -/
def CountEx : Prop := ∃ k, IsCount k

/-- For two paths, the count of the square formed by their pointwise differences. -/
def pass (cnt : C(I × I, E) → ℤ) (γ δ : C(I, E)) : ℤ :=
  cnt (γ.comp ContinuousMap.fst - δ.comp ContinuousMap.snd)

open scoped Classical in
/-- A count picked by choice, with the zero function as fallback should there be none. -/
def theCount : C(I × I, E) → ℤ :=
  if hex : CountEx then hex.choose else fun _ => 0

/-- The passage from Euclidean space to `E`, which shifts the three axes cyclically. -/
def coords : C(ℝ³, E) where
  toFun p := (p 1, p 2, p 0)
  continuous_toFun := by fun_prop

/-- A continuous path in Euclidean space, meant to have period `2π`, followed over a single
period and reparametrised by the unit interval. -/
def loopOf (g : ℝ → ℝ³) (hg : Continuous g) : C(I, E) :=
  coords.comp ⟨fun s => g (2 * Real.pi * s), by fun_prop⟩

/-- The linking number of a pair of loops, as measured by the chosen count. -/
def lk (α β : C(I, E)) : ℤ :=
  pass theCount α β

end Linking
