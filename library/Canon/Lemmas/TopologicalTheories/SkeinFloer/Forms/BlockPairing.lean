/-
The cup product along one commutator of the relator of a surface.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# The cup product along one commutator

A group `G` acts linearly on `M`, preserving a symmetric bilinear form.  For `A, B : G` a pair
`(a, b)` gives on the prefixes of the word `A B A⁻¹ B⁻¹` the values of a crossed homomorphism,
and two pairs have a cup product along the word.  We compute it against an infinitesimal
conjugation, and show that corrected by the product of the values at the whole word it has no
radical, whatever `A` and `B` are.

## Main results

* `FarTopology.SkeinFloer.blockPairing_conj`: the product with a conjugation.
* `FarTopology.SkeinFloer.blockPairing_add_fst`, `FarTopology.SkeinFloer.blockPairing_add_snd`:
  the pairs that recover `a` and, when `a = 0`, `b`.
-/

noncomputable section

namespace FarTopology.SkeinFloer

variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
  (ad : G →* Module.End ℂ M) (β : LinearMap.BilinForm ℂ M)

/-- The values at the prefixes of `A B A⁻¹ B⁻¹` of the crossed homomorphism with values `a` at `A`
and `b` at `B`. -/
def blockCocycle (A B : G) (a b : M) : ℕ → M
  | 0 => 0
  | 1 => a
  | 2 => a + ad A b
  | 3 => a + ad A b - ad (A * B * A⁻¹) a
  | _ => a + ad A b - ad (A * B * A⁻¹) a - ad (A * B * A⁻¹ * B⁻¹) b

/-- The antisymmetrised cup product of two crossed homomorphisms along one commutator. -/
def blockPairing (A B : G) (a b a' b' : M) : ℂ :=
  ∑ m ∈ Finset.range 4, (β (blockCocycle ad A B a b m) (blockCocycle ad A B a' b' (m + 1)) -
    β (blockCocycle ad A B a' b' m) (blockCocycle ad A B a b (m + 1)))

/-- The values at the prefixes are additive. -/
theorem blockCocycle_sub (A B : G) (a a₁ b b₁ : M) (m : ℕ) :
    blockCocycle ad A B (a - a₁) (b - b₁) m =
      blockCocycle ad A B a b m - blockCocycle ad A B a₁ b₁ m := by
  unfold blockCocycle
  split <;> simp only [map_sub, sub_zero] <;> abel

/-- The product is additive in the first pair. -/
theorem blockPairing_sub (A B : G) (a a₁ b b₁ a' b' : M) :
    blockPairing ad β A B (a - a₁) (b - b₁) a' b' =
      blockPairing ad β A B a b a' b' - blockPairing ad β A B a₁ b₁ a' b' := by
  simp only [blockPairing, blockCocycle_sub, map_sub, LinearMap.sub_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {ad β} (hβ : ∀ g x y, β (ad g x) (ad g y) = β x y) (hs : ∀ x y, β x y = β y x)

include hβ in
/-- The action moves to the other side of the form. -/
theorem apply_ad_left (g : G) (x y : M) : β (ad g x) y = β x (ad g⁻¹ y) := by
  conv_rhs => rw [← hβ g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

include hβ hs in
/-- **The product with an infinitesimal conjugation.** -/
theorem blockPairing_conj (A B : G) (a b X : M) :
    blockPairing ad β A B a b (X - ad A X) (X - ad B X) =
      -β (blockCocycle ad A B a b 4) X -
        β (blockCocycle ad A B a b 4) (ad (A * B * A⁻¹ * B⁻¹) X) := by
  have h1 : blockCocycle ad A B (X - ad A X) (X - ad B X) 1 = X - ad A X := rfl
  have h2 : blockCocycle ad A B (X - ad A X) (X - ad B X) 2 = X - ad (A * B) X := by
    simp only [blockCocycle, map_sub, map_mul, Module.End.mul_apply]
    abel
  have h3 : blockCocycle ad A B (X - ad A X) (X - ad B X) 3 = X - ad (A * B * A⁻¹) X := by
    rw [show blockCocycle ad A B (X - ad A X) (X - ad B X) 3 =
      blockCocycle ad A B (X - ad A X) (X - ad B X) 2 - ad (A * B * A⁻¹) (X - ad A X) from rfl,
      h2, map_sub, ← Module.End.mul_apply (ad (A * B * A⁻¹)) (ad A), ← map_mul,
      inv_mul_cancel_right]
    abel
  have h4 : blockCocycle ad A B (X - ad A X) (X - ad B X) 4 =
      X - ad (A * B * A⁻¹ * B⁻¹) X := by
    rw [show blockCocycle ad A B (X - ad A X) (X - ad B X) 4 =
      blockCocycle ad A B (X - ad A X) (X - ad B X) 3 -
        ad (A * B * A⁻¹ * B⁻¹) (X - ad B X) from rfl,
      h3, map_sub, ← Module.End.mul_apply (ad (A * B * A⁻¹ * B⁻¹)) (ad B), ← map_mul,
      inv_mul_cancel_right]
    abel
  simp only [blockPairing, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h1, h2, h3, h4]
  simp only [blockCocycle, hs X, hs (ad A X), hs (ad (A * B) X), map_zero, LinearMap.zero_apply,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, apply_ad_left hβ,
    ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
    mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, mul_one, map_one, Module.End.one_apply]
  ring

include hβ hs in
/-- **Recovering the value at `A`.** -/
theorem blockPairing_add_fst (A B : G) (a b X : M) :
    blockPairing ad β A B a b (X - ad A⁻¹ X) (ad (B * A⁻¹) X) +
      β (blockCocycle ad A B a b 4)
        (blockCocycle ad A B (X - ad A⁻¹ X) (ad (B * A⁻¹) X) 4) = 2 * β a X := by
  simp only [blockPairing, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    blockCocycle, map_zero, LinearMap.zero_apply, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, ← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel_left,
    hs X, hs (ad _ X)]
  simp only [apply_ad_left hβ, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel, mul_one, map_one,
    Module.End.one_apply]
  ring

include hβ hs in
/-- **Recovering the value at `B`** when the one at `A` is zero. -/
theorem blockPairing_add_snd (A B : G) (b X : M) :
    blockPairing ad β A B 0 b (ad (A * B⁻¹) X) 0 +
      β (blockCocycle ad A B 0 b 4) (blockCocycle ad A B (ad (A * B⁻¹) X) 0 4) =
        -(2 * β b X) := by
  simp only [blockPairing, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    blockCocycle, map_zero, LinearMap.zero_apply, map_sub, LinearMap.sub_apply, add_zero, sub_zero,
    zero_sub, ← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel_left, hs (ad _ X)]
  simp only [apply_ad_left hβ, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left, inv_mul_cancel, mul_inv_cancel, mul_one, map_one, Module.End.one_apply]
  ring

end FarTopology.SkeinFloer
