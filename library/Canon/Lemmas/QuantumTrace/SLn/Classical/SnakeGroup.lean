/-
The snake matrices as elements of `SLₙ` and the relations between them up to sign.
-/
import Canon.Lemmas.QuantumTrace.SLn.SnakeLaws
import Canon.Lemmas.QuantumTrace.SLn.Tighten.FacePaths
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The snake matrices in `SLₙ`

The matrices of crossings, turns and U-turns of a triangulated surface lie in `SLₙ`.  Up to the sign
`(-1) ^ (n - 1)` they satisfy the relations of the groupoid of the surface: crossing an edge,
turning back and crossing it again is a U-turn, and two turns in a face joined by a U-turn are the
third turn.

## Main definitions and statements

* `Skein.SnakePaths.uTurnSL`, `Skein.SnakePaths.crossingSL`, `Skein.SnakePaths.turnSL`.
* `Skein.SnakePaths.signGroup`: the signs of `SLₙ`.
* `Skein.SnakePaths.exists_turnSL_eq`: turns are quotients of frames at the sides.
-/

open Surface Surface.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Skein.SnakePaths

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The signs `±1` of `SLₙ`, for odd `n` only `1`. -/
def signGroup (n : ℕ) (A : Type*) [CommRing A] : Subgroup SL(n, A) where
  carrier := {g | ∃ ε : ℤˣ, (Odd n → ε = 1) ∧ g.1 = ((ε : ℤ) : A) • (1 : Matrix (Fin n) (Fin n) A)}
  mul_mem' := by
    rintro a b ⟨ε, h, ha⟩ ⟨δ, h', hb⟩
    refine ⟨ε * δ, fun ho => by rw [h ho, h' ho, one_mul], ?_⟩
    change a.1 * b.1 = _
    rw [ha, hb, Matrix.smul_mul, one_mul, smul_smul]
    push_cast
    rfl
  one_mem' := ⟨1, fun _ => rfl, by simp⟩
  inv_mem' := by
    rintro a ⟨ε, h, ha⟩
    have h1 : a * a = 1 := Subtype.ext (by
      change a.1 * a.1 = 1
      rw [ha, Matrix.smul_mul, one_mul, smul_smul, ← Int.cast_mul, ← Units.val_mul,
        Int.units_mul_self]
      simp)
    exact ⟨ε, h, by rw [inv_eq_of_mul_eq_one_left h1, ha]⟩

instance : (signGroup n A).Normal :=
  ⟨by
    rintro a ⟨ε, h, ha⟩ g
    refine ⟨ε, h, ?_⟩
    change g.1 * a.1 * (g⁻¹).1 = _
    rw [ha, Matrix.mul_smul, mul_one, Matrix.smul_mul]
    exact congrArg _ (congrArg Subtype.val (mul_inv_cancel g))⟩

/-- Matrices which are equal up to the signs differ by a sign. -/
theorem exists_sign_of_mk_eq {a b : SL(n, A)} (h : (a : SL(n, A) ⧸ signGroup n A) = b) :
    ∃ ε : ℤˣ, (Odd n → ε = 1) ∧ b.1 = ((ε : ℤ) : A) • a.1 := by
  obtain ⟨ε, ho, hε⟩ := QuotientGroup.eq.1 h
  refine ⟨ε, ho, ?_⟩
  rw [← mul_inv_cancel_left a b]
  change a.1 * (a⁻¹ * b).1 = _
  rw [hε, Matrix.mul_smul, mul_one]

/-- The clockwise U-turn in `SLₙ`. -/
def uTurnSL : SL(n, A) :=
  ⟨uTurnMatrix n, det_uTurnMatrix⟩

/-- The U-turn is its own inverse up to sign. -/
theorem mk_uTurnSL_mul_self :
    ((uTurnSL * uTurnSL : SL(n, A)) : SL(n, A) ⧸ signGroup n A) = 1 := by
  refine (QuotientGroup.eq_one_iff (N := signGroup n A) (uTurnSL * uTurnSL)).2
    ⟨(-1) ^ (n - 1), fun ho => (Nat.Odd.sub_odd ho odd_one).neg_one_pow, ?_⟩
  have hs : (-1 : A) ^ (n - 1) * (-1) ^ (n - 1) = 1 := by rw [← mul_pow]; simp
  change uTurnMatrix n * uTurnMatrix n = _
  rw [uTurnMatrix_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul, uTurn_mul_uTurn]
  push_cast
  rfl

/-- Turns that satisfy the 2-gon and the hexagon relation are quotients of values at the sides. -/
theorem exists_turn_eq {G : Type*} [Group G] {T : Fin 3 → Bool → G} {W : G} (hW : W * W = 1)
    (h1 : ∀ e, T e true * W * T (e + 2) false = W)
    (h2 : ∀ e, T e true * W * T (e + 2) true = T e false) :
    ∃ P : Fin 3 → G, ∀ a left, T a left = P a * (P (exitSide a left))⁻¹ * W := by
  have hi : W⁻¹ = W := inv_eq_of_mul_eq_one_left hW
  have hc : ∀ g, W * (W * g) = g := fun g => by rw [← mul_assoc, hW, one_mul]
  have h1' : ∀ e, T (e + 2) false = W * (T e true)⁻¹ * W := fun e => by
    calc T (e + 2) false = W⁻¹ * (T e true)⁻¹ * (T e true * W * T (e + 2) false) := by group
      _ = W * (T e true)⁻¹ * W := by rw [h1 e, hi]
  have e0 : T 2 false = W * (T 0 true)⁻¹ * W := h1' 0
  have e1 : T 0 false = W * (T 1 true)⁻¹ * W := h1' 1
  have e2 : T 1 false = W * (T 2 true)⁻¹ * W := h1' 2
  have f1 : T 1 true * W * T 0 true = T 1 false := h2 1
  have e3 : T 2 true = W * (T 1 false)⁻¹ * W := by
    rw [e2]
    simp only [mul_inv_rev, inv_inv, hi, mul_assoc, hc, hW, mul_one]
  refine ⟨![1, T 1 true * W, T 2 false * W], fun a left => ?_⟩
  fin_cases a <;> cases left
  · change T 0 false = 1 * (T 1 true * W)⁻¹ * W
    rw [e1, mul_inv_rev, hi, one_mul]
  · change T 0 true = 1 * (T 2 false * W)⁻¹ * W
    rw [e0]
    simp only [mul_inv_rev, inv_inv, hi, mul_assoc, hW, mul_one, one_mul]
  · change T 1 false = T 1 true * W * (T 2 false * W)⁻¹ * W
    rw [e0, ← f1]
    simp only [mul_inv_rev, inv_inv, hi, mul_assoc, hW, mul_one]
  · change T 1 true = T 1 true * W * 1⁻¹ * W
    simp only [inv_one, mul_one, mul_assoc, hW]
  · change T 2 false = T 2 false * W * 1⁻¹ * W
    simp only [inv_one, mul_one, mul_assoc, hW]
  · change T 2 true = T 2 false * W * (T 1 true * W)⁻¹ * W
    rw [e3, ← f1, e0]
    simp only [mul_inv_rev, hi, mul_assoc, hW, mul_one]

section Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  (x : lam.smallVertices n → Aˣ)

/-- The crossing into a face through the side `q` in `SLₙ`. -/
def crossingSL (q : F × Fin 3) : SL(n, A) :=
  ⟨lam.crossingMatrix x q.1 q.2, det_crossingMatrix x _ _⟩

/-- The turn in a face in `SLₙ`. -/
def turnSL (f : F) (a : Fin 3) (left : Bool) : SL(n, A) :=
  ⟨lam.turnMatrix x f a left, det_turnMatrix x _ _ _⟩

/-- Crossing an edge, turning back and crossing it again is a U-turn. -/
theorem crossingSL_mul_uTurnSL_mul_crossingSL [Fintype F] {p q : F × Fin 3} (h : lam.IsMate p q) :
    crossingSL x p * uTurnSL * crossingSL x q = uTurnSL :=
  Subtype.ext (by
    change lam.crossingMatrix x p.1 p.2 * uTurnMatrix n * lam.crossingMatrix x q.1 q.2 =
      uTurnMatrix n
    rw [uTurnMatrix_eq, Matrix.mul_smul, Matrix.smul_mul,
      crossingMatrix_mul_uTurn_mul_crossingMatrix x h.2.symm fun e => h.1 e.symm])

/-- A turn, a U-turn and the turn back are a U-turn. -/
theorem turnSL_mul_uTurnSL_mul_turnSL_back (f : F) (e : Fin 3) :
    turnSL x f e true * uTurnSL * turnSL x f (e + 2) false = uTurnSL :=
  Subtype.ext (by
    change lam.turnMatrix x f e true * uTurnMatrix n * lam.turnMatrix x f (e + 2) false =
      uTurnMatrix n
    rw [uTurnMatrix_eq, Matrix.mul_smul, Matrix.smul_mul, turnMatrix_mul_uTurn_mul_turnMatrix_back])

/-- Two left turns joined by a U-turn are the right turn. -/
theorem turnSL_mul_uTurnSL_mul_turnSL (f : F) (e : Fin 3) :
    turnSL x f e true * uTurnSL * turnSL x f (e + 2) true = turnSL x f e false :=
  Subtype.ext (by
    change lam.turnMatrix x f e true * uTurnMatrix n * lam.turnMatrix x f (e + 2) true =
      lam.turnMatrix x f e false
    have hs : (-1 : A) ^ (n - 1) * (-1) ^ (n - 1) = 1 := by rw [← mul_pow]; simp
    rw [uTurnMatrix_eq, Matrix.mul_smul, Matrix.smul_mul, turnMatrix_mul_uTurn_mul_turnMatrix,
      smul_smul, hs, one_smul])

/-- Turns are quotients of frames at the sides, up to sign. -/
theorem exists_turnSL_eq (x : lam.smallVertices n → Aˣ) :
    ∃ P : F × Fin 3 → SL(n, A), ∀ f a left, (turnSL x f a left : SL(n, A) ⧸ signGroup n A) =
      (P (f, a) * (P (f, exitSide a left))⁻¹ * uTurnSL : SL(n, A)) := by
  let π := QuotientGroup.mk' (signGroup n A)
  choose P hP using fun f => exists_turn_eq (T := fun a left => π (turnSL x f a left))
    (W := π uTurnSL) mk_uTurnSL_mul_self
    (fun e => congrArg π (turnSL_mul_uTurnSL_mul_turnSL_back x f e))
    (fun e => congrArg π (turnSL_mul_uTurnSL_mul_turnSL x f e))
  choose P' hP' using fun q : F × Fin 3 => QuotientGroup.mk'_surjective _ (P q.1 q.2)
  refine ⟨P', fun f a left => (hP f a left).trans ?_⟩
  rw [← hP' (f, a), ← hP' (f, exitSide a left)]
  rfl

end Surface

end Skein.SnakePaths
