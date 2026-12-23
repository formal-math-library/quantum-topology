import Canon.Lemmas.YangLeeNet.Corner

/-!
# Exact arithmetic for the corner weights of golden string nets

The four coordinates of an element of `ℤ[s]/(s⁴ - s² - 1)` in the basis `1, s, s², s³`, with
sum and product that evaluate to those of any ring with a parameter, so that identities between
weights of finitely many labellings can be checked by the kernel.
-/

namespace YangLeeNet

/-- An element of `ℤ[s]/(s⁴ - s² - 1)` by its coordinates in `1, s, s², s³`. -/
@[ext] structure Quartic where
  /-- The coefficient of `1`. -/
  c₀ : ℤ
  /-- The coefficient of `s`. -/
  c₁ : ℤ
  /-- The coefficient of `s²`. -/
  c₂ : ℤ
  /-- The coefficient of `s³`. -/
  c₃ : ℤ
deriving DecidableEq

namespace Quartic

/-- The zero element. -/
def zero : Quartic := ⟨0, 0, 0, 0⟩

/-- The unit element. -/
def one : Quartic := ⟨1, 0, 0, 0⟩

/-- The quantum dimension `d = s²`. -/
def dim : Quartic := ⟨0, 0, 1, 0⟩

/-- The sum. -/
def add (a b : Quartic) : Quartic :=
  ⟨a.c₀ + b.c₀, a.c₁ + b.c₁, a.c₂ + b.c₂, a.c₃ + b.c₃⟩

/-- The product, reduced by `s⁴ = s² + 1`. -/
def mul (a b : Quartic) : Quartic :=
  ⟨a.c₀ * b.c₀ + (a.c₁ * b.c₃ + a.c₂ * b.c₂ + a.c₃ * b.c₁) + a.c₃ * b.c₃,
    a.c₀ * b.c₁ + a.c₁ * b.c₀ + (a.c₂ * b.c₃ + a.c₃ * b.c₂),
    a.c₀ * b.c₂ + a.c₁ * b.c₁ + a.c₂ * b.c₀ + (a.c₁ * b.c₃ + a.c₂ * b.c₂ + a.c₃ * b.c₁)
      + 2 * (a.c₃ * b.c₃),
    a.c₀ * b.c₃ + a.c₁ * b.c₂ + a.c₂ * b.c₁ + a.c₃ * b.c₀ + (a.c₂ * b.c₃ + a.c₃ * b.c₂)⟩

variable {K : Type*} [CommRing K] (p : Param K)

/-- The value of the coordinates at a parameter. -/
def eval (a : Quartic) : K :=
  a.c₀ + a.c₁ * p.s + a.c₂ * p.s ^ 2 + a.c₃ * p.s ^ 3

theorem eval_zero : zero.eval p = 0 := by simp [eval, zero]

theorem eval_one : one.eval p = 1 := by simp [eval, one]

theorem eval_dim : dim.eval p = p.d := by simp [eval, dim, Param.d]

theorem eval_add (a b : Quartic) : (a.add b).eval p = a.eval p + b.eval p := by
  simp only [eval, add]; push_cast; ring

theorem eval_mul (a b : Quartic) : (a.mul b).eval p = a.eval p * b.eval p := by
  have h := p.s_pow_four
  simp only [eval, mul]; push_cast; grind

/-- The corner weight in coordinates. -/
def corner (l x y x' y' : Bool) : Quartic :=
  if admissible l x y && admissible l x' y' && (x || x') && (y || y') then
    if l && y && x' then
      if x then (if y' then ⟨1, 0, -1, 0⟩ else ⟨0, -1, 0, 1⟩)
      else (if y' then ⟨0, -1, 0, 1⟩ else ⟨-1, 0, 1, 0⟩)
    else one
  else zero

theorem eval_corner (l x y x' y' : Bool) :
    (corner l x y x' y').eval p = YangLeeNet.corner p l x y x' y' := by
  cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [eval, corner, YangLeeNet.corner, admissible, block, Param.d, Param.sInv, one, zero] <;>
    ring

/-- The weight of a hexagon in coordinates, the corners in their cyclic order. -/
def weight (l x x' : Fin 6 → Bool) : Quartic :=
  let w := fun i : Fin 6 => corner (l i) (x i) (x (i + 1)) (x' i) (x' (i + 1))
  mul (mul (mul (mul (mul (w 0) (w 1)) (w 2)) (w 3)) (w 4)) (w 5)

theorem eval_weight (l x x' : Fin 6 → Bool) :
    (weight l x x').eval p = YangLeeNet.weight p l x x' := by
  simp [weight, YangLeeNet.weight, Fin.prod_univ_six, eval_mul, eval_corner]

end Quartic

end YangLeeNet
