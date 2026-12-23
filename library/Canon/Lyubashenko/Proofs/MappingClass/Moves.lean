/-
Moves of twists in a group: conjugation by a product there and back, and chains of three.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.BraidIdentities
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Moving twists by twists

In a group an element `b` that braids with `U` and with `X` carries `U` to `X` through `b * Q * b`
as soon as `Q` commutes with `U` and the quotient of `Q` by `U * X` commutes with `b`. In a group
of operators the last condition is an identity of ribbon twists, so this is the one way in which
Dehn twists about curves that are not given in advance are identified.

## Main results

* `Lyubashenko.MappingClass.move`: the move.
* `Lyubashenko.MappingClass.chain_three`: the fourth power of a chain of three.
-/

open Braid

namespace Lyubashenko.MappingClass

variable {G : Type*} [Group G]

/-- The braid relation of two elements. -/
def Braids (x y : G) : Prop := x * y * x = y * x * y

/-- The braid relation is symmetric. -/
theorem Braids.symm {x y : G} (h : Braids x y) : Braids y x := Eq.symm h

/-- A homomorphism preserves the braid relation. -/
theorem Braids.map {H : Type*} [Group H] {x y : G} (h : Braids x y) (f : G →* H) :
    Braids (f x) (f y) := by
  simpa only [Braids, map_mul] using congrArg f h

/-- Conjugation preserves the braid relation. -/
theorem Braids.conj {x y : G} (h : Braids x y) (c : G) :
    Braids (c * x * c⁻¹) (c * y * c⁻¹) := by
  have := congrArg (MulAut.conj c) h
  simpa only [Braids, map_mul, MulAut.conj_apply] using this

/-- A commutation is kept by conjugation. -/
theorem commute_conj {x y : G} (h : Commute x y) (c : G) :
    Commute (c * x * c⁻¹) (c * y * c⁻¹) := by
  simpa using h.map (MulAut.conj c)

/-- An element moved by a product is the conjugate by it. -/
theorem conj_eq_of_mul_eq {m x y : G} (h : m * x = y * m) : m * x * m⁻¹ = y := by
  rw [h, mul_inv_cancel_right]

/-- An element commuting with the conjugator is its own conjugate. -/
theorem conj_eq_self {c x : G} (h : Commute c x) : c * x * c⁻¹ = x := conj_eq_of_mul_eq h.eq

/-- **The move.** If `b` braids with `U` and with `X`, if `Q` commutes with `U`, and if
`X⁻¹ * U⁻¹ * Q` commutes with `b`, then `b * Q * b` carries `U` to `X`. -/
theorem move {b Q U X : G} (hU : Braids U b) (hX : Braids X b) (hQ : Commute Q U)
    (hc : Commute (X⁻¹ * U⁻¹ * Q) b) : b * Q * b * U = X * (b * Q * b) := by
  have hU' : b * U = U⁻¹ * b * U * b :=
    calc b * U = U⁻¹ * (U * b * U) := by group
      _ = U⁻¹ * (b * U * b) := by rw [hU]
      _ = U⁻¹ * b * U * b := by group
  have hX' : b⁻¹ * X * b = X * b * X⁻¹ :=
    calc b⁻¹ * X * b = b⁻¹ * (X * b * X) * X⁻¹ := by group
      _ = b⁻¹ * (b * X * b) * X⁻¹ := by rw [hX]
      _ = X * b * X⁻¹ := by group
  calc b * Q * b * U = b * (Q * U⁻¹) * b * U * b := by rw [mul_assoc _ b U, hU']; group
    _ = b * (U⁻¹ * Q) * b * U * b := by rw [hQ.inv_right.eq]
    _ = b * X * ((X⁻¹ * U⁻¹ * Q) * b) * U * b := by group
    _ = b * X * (b * (X⁻¹ * U⁻¹ * Q)) * U * b := by rw [hc.eq]
    _ = b * (X * b * X⁻¹) * U⁻¹ * (Q * U) * b := by group
    _ = b * (b⁻¹ * X * b) * U⁻¹ * (U * Q) * b := by rw [hX', hQ.eq]
    _ = X * (b * Q * b) := by group

/-- The outer two of three elements of a chain commute. -/
theorem threeHom_comm {x y w : G} (hxw : Commute x w) :
    ∀ i j : Fin (4 - 1), (i : ℕ) + 2 ≤ (j : ℕ) →
      ![x, y, w] i * ![x, y, w] j = ![x, y, w] j * ![x, y, w] i := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h
  exact hxw.eq

/-- Neighbours in a chain of three braid. -/
theorem threeHom_braid {x y w : G} (hxy : Braids x y) (hyw : Braids y w) :
    ∀ i j : Fin (4 - 1), (i : ℕ) + 1 = (j : ℕ) →
      ![x, y, w] i * ![x, y, w] j * ![x, y, w] i =
        ![x, y, w] j * ![x, y, w] i * ![x, y, w] j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h <;> first | exact hxy | exact hyw

/-- The braid homomorphism of three consecutive elements of a chain. -/
def threeHom {x y w : G} (hxy : Braids x y) (hyw : Braids y w) (hxw : Commute x w) :
    BraidGroup 4 →* G :=
  BraidGroup.lift (n := 4) ![x, y, w] (threeHom_comm hxw) (threeHom_braid hxy hyw)

/-- The generators of the braid group on four strands. -/
private abbrev S (i : Fin 3) : BraidGroup 4 := BraidGroup.σ i

/-- The braid homomorphism sends the generators to the three elements. -/
private theorem threeHom_S {x y w : G} (hxy : Braids x y) (hyw : Braids y w)
    (hxw : Commute x w) :
    threeHom hxy hyw hxw (S 0) = x ∧ threeHom hxy hyw hxw (S 1) = y ∧
      threeHom hxy hyw hxw (S 2) = w :=
  ⟨BraidGroup.lift_σ (n := 4) _ (threeHom_comm hxw) (threeHom_braid hxy hyw) 0,
    BraidGroup.lift_σ (n := 4) _ (threeHom_comm hxw) (threeHom_braid hxy hyw) 1,
    BraidGroup.lift_σ (n := 4) _ (threeHom_comm hxw) (threeHom_braid hxy hyw) 2⟩

private theorem braid_four :
    (S 0 * S 1 * S 2) ^ 4 = (S 0 * S 1) ^ 3 * (S 2 * (S 1 * (S 0 * S 0) * S 1) * S 2) ∧
    (S 0 * S 1) ^ 3 = S 1 * (S 0 * S 0) * S 1 * (S 0 * S 0) ∧
    S 1 * (S 0 * S 0) * S 1 * S 0 = S 0 * (S 1 * (S 0 * S 0) * S 1) ∧
    S 1 * (S 0 * S 2) * S 1 * (S 2 * S 0) * S 1 =
      S 1 * (S 1 * (S 0 * S 2) * S 1 * (S 2 * S 0)) ∧
    S 1 * (S 0 * S 2) * S 1 * S 0 = S 2 * (S 1 * (S 0 * S 2) * S 1) ∧
    S 1 * (S 0 * S 2) * S 1 * S 2 = S 0 * (S 1 * (S 0 * S 2) * S 1) ∧
    (S 1 * (S 0 * S 2) * S 1 * (S 2 * S 0)) * (S 1 * (S 0 * S 2) * S 1 * (S 2 * S 0)) =
      (S 0 * S 1 * S 2) ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Surface.Wajnryb.braid_eq_of_reducedAction ?_ <;> decide +kernel

section Pair

variable {v b : G}

/-- The product there and back of a braiding pair commutes with its first member. -/
theorem commute_thereBack (h : Braids v b) : Commute (b * (v * v) * b) v := by
  show b * (v * v) * b * v = v * (b * (v * v) * b)
  calc b * (v * v) * b * v = b * v * (v * b * v) := by group
    _ = b * v * (b * v * b) := by rw [h]
    _ = b * v * b * (v * b) := by group
    _ = v * b * v * (v * b) := by rw [h]
    _ = v * (b * (v * v) * b) := by group

/-- The third power of a braiding pair through the product there and back. -/
theorem pair_pow_three (h : Braids v b) : (v * b) ^ 3 = b * (v * v) * b * (v * v) := by
  calc (v * b) ^ 3 = v * b * v * (b * v * b) := by simp only [pow_three]; group
    _ = b * v * b * (v * b * v) := by rw [h]
    _ = b * v * (b * v * b) * v := by group
    _ = b * v * (v * b * v) * v := by rw [h]
    _ = b * (v * v) * b * (v * v) := by group

end Pair

variable {v b D R : G}

/-- **A chain of three.** If the product there and back of `v, b` carries `D` to `R` and commutes
with `D * R`, then `(v * b * D) ^ 4` is the sixth power of `v * b` times `D * R` over the square
of `v`. -/
theorem chain_three (hvb : Braids v b) (hbD : Braids b D) (hvD : Commute v D)
    (hG : b * (v * v) * b * D = R * (b * (v * v) * b))
    (hc : Commute (b * (v * v) * b) (D * R)) :
    (v * b * D) ^ 4 = (v * b) ^ 6 * (v * v)⁻¹ * (D * R) := by
  have hv : Commute (b * (v * v) * b) (v * v) :=
    (commute_thereBack hvb).mul_right (commute_thereBack hvb)
  have h4 := congrArg (threeHom hvb hbD hvD) braid_four.1
  obtain ⟨e0, e1, e2⟩ := threeHom_S hvb hbD hvD
  simp only [map_mul, map_pow, e0, e1, e2] at h4
  replace h4 : (v * b * D) ^ 4 = (v * b) ^ 3 * (D * (b * (v * v) * b) * D) := h4
  rw [h4, show (6 : ℕ) = 3 + 3 from rfl, pow_add, pair_pow_three hvb]
  generalize b * (v * v) * b = M at hv hG hc ⊢
  calc M * (v * v) * (D * M * D) = M * (v * v) * (D * (M * D)) := by group
    _ = M * (v * v) * (D * (R * M)) := by rw [hG]
    _ = M * (v * v) * (D * R * M) := by group
    _ = M * (v * v) * (M * (D * R)) := by rw [hc.eq]
    _ = M * (v * v) * (M * (v * v)) * (v * v)⁻¹ * (D * R) := by
      rw [show M * (v * v) * (M * (v * v)) * (v * v)⁻¹ = M * (v * v) * M by group]; group

/-- The chain of three `x, y, w`: facts about the product `y * (x * w) * y`. -/
theorem three_swap {x y w : G} (hxy : Braids x y) (hyw : Braids y w) (hxw : Commute x w) :
    let H := y * (x * w) * y
    Commute (H * (w * x)) y ∧ H * x = w * H ∧ H * w = x * H ∧
      H * (w * x) * (H * (w * x)) = (x * y * w) ^ 4 := by
  obtain ⟨-, -, -, h1, h2, h3, h4⟩ := braid_four
  replace h1 := congrArg (threeHom hxy hyw hxw) h1
  replace h2 := congrArg (threeHom hxy hyw hxw) h2
  replace h3 := congrArg (threeHom hxy hyw hxw) h3
  replace h4 := congrArg (threeHom hxy hyw hxw) h4
  obtain ⟨e0, e1, e2⟩ := threeHom_S hxy hyw hxw
  simp only [map_mul, map_pow, e0, e1, e2] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Lyubashenko.MappingClass
