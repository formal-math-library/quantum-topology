/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence

/-!
# The bottoms of the images of two and of three crossings

The character and the parity of the degree zero generator of the image of a product of positive
crossings, with the scalar action of the torus and the parity they give.

## Main definitions

* `OblomkovRozansky.farBottomCharacter`, `OblomkovRozansky.adjacentBottomCharacter`: the bottoms
  of two crossings; both orders of two adjacent ones share one.
* `OblomkovRozansky.tripleBottomCharacter`: that of the products on the two sides of the cubic
  relation.
* `OblomkovRozansky.bottomScalar`: the action on the bottom.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The bottom of the image of two crossings of disjoint pairs of strands. -/
def farBottomCharacter (i j : Fin (n - 1)) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  unitBottomCharacter n * (torusEntry _ 0 (leftStrand i) * torusEntry _ 0 (leftStrand j) *
    (torusEntry _ 1 (leftStrand i) * torusEntry _ 1 (leftStrand j))⁻¹ *
      (scaleCharacter _ n 2)⁻¹ ^ 2)

/-- The bottom of the image of two adjacent crossings in either order, `i` the first strand. -/
def adjacentBottomCharacter (i : Fin (n - 1)) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  unitBottomCharacter n * (torusEntry _ 0 (leftStrand i) ^ 2 * torusEntry _ 0 (rightStrand i) *
    (torusEntry _ 1 (leftStrand i) ^ 2 * torusEntry _ 1 (rightStrand i))⁻¹ *
      (scaleCharacter _ n 2)⁻¹ ^ 2)

/-- The bottom of the two sides of the cubic relation, `i` the first strand. -/
def tripleBottomCharacter (i : Fin (n - 1)) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  adjacentBottomCharacter i * (scaleCharacter _ n 2)⁻¹

theorem farBottomCharacter_mem (i j : Fin (n - 1)) :
    farBottomCharacter i j ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
  mul_mem unitBottomCharacter_mem (mul_mem (mul_mem (mul_mem (torusEntry_mem _ _)
    (torusEntry_mem _ _)) (inv_mem (mul_mem (torusEntry_mem _ _) (torusEntry_mem _ _))))
      (pow_mem (inv_mem scaleCharacter_mem) 2))

theorem adjacentBottomCharacter_mem (i : Fin (n - 1)) :
    adjacentBottomCharacter i ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
  mul_mem unitBottomCharacter_mem (mul_mem (mul_mem (mul_mem (pow_mem (torusEntry_mem _ _) 2)
    (torusEntry_mem _ _)) (inv_mem (mul_mem (pow_mem (torusEntry_mem _ _) 2)
      (torusEntry_mem _ _)))) (pow_mem (inv_mem scaleCharacter_mem) 2))

theorem farBottomCharacter_comm (i j : Fin (n - 1)) :
    farBottomCharacter i j = farBottomCharacter j i := by
  simp only [farBottomCharacter, mul_comm (torusEntry _ _ (leftStrand i))]

/-- The torus and the parity on a bottom with a character and a parity. -/
def bottomScalar (χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ) (p : ℕ) :
    ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ where
  toFun x := ((χ ((1 : GL (Fin n) ℂ), x.1) : ℂ) * ((x.2 : ℤ) : ℂ) ^ p) • LinearMap.id
  map_one' := LinearMap.ext fun v => by
    simp [Prod.mk_one_one]
  map_mul' x y := LinearMap.ext fun v => by
    rw [Prod.fst_mul, Prod.snd_mul,
      show ((1 : GL (Fin n) ℂ), x.1 * y.1) = ((1 : GL (Fin n) ℂ), x.1) * (1, y.1) by simp, map_mul]
    simp [mul_pow, smul_smul, mul_comm, mul_assoc, mul_left_comm]

theorem bottomScalar_apply (χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ) (p : ℕ)
    (s : ScaledTorus n 2) (u : ℤˣ) (v : ℂ) :
    bottomScalar χ p (s, u) v = (χ ((1 : GL (Fin n) ℂ), s) : ℂ) * ((u : ℤ) : ℂ) ^ p * v :=
  rfl

end OblomkovRozansky
