/-
The two modular structures of the toric code with Gauss sums `2` and `-2`.
-/
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.VecG.CharacterModular
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TwistSum
import Canon.TensorCat.GaussSum

/-!
# Two twists on the toric code

The toric code, graded vector spaces of `ℤ/2 × ℤ/2` with the braiding `(-1)^(a b')`, has the
twist `c g g`, with the scalars `1, 1, 1, -1` on `(0,0), (0,1), (1,0), (1,1)`.  Multiplying
it by the character `(a, b) ↦ (-1)^(a + b)` gives a second ribbon structure on the same braided
category, with the twist scalars `1, -1, -1, -1` and the dimensions `1, -1, -1, 1`.  Over a
field in which `2 ≠ 0` both are modular; the sum `∑ θ^(±1) d^2` over the classes of simple
objects is `2` for the first and `-2` for the second.
-/

universe u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable (k : Type u) [Field k]

/-- The character `(a, b) ↦ (-1)^(a + b)` of `ℤ/2 × ℤ/2`. -/
def toricSumCharacter : Multiplicative (ZMod 2 × ZMod 2) →* kˣ where
  toFun p := zsign k (p.toAdd.1 + p.toAdd.2)
  map_one' := zsign_zero k
  map_mul' p q := by
    rw [← zsign_add]
    congr 1
    change (p.toAdd + q.toAdd).1 + (p.toAdd + q.toAdd).2 = _
    rw [Prod.fst_add, Prod.snd_add]
    ring

/-- The character `toricSumCharacter k` sends `(a, b)` to the sign `zsign k (a + b)`. -/
theorem toricSumCharacter_apply (p : Multiplicative (ZMod 2 × ZMod 2)) :
    toricSumCharacter k p = zsign k (p.toAdd.1 + p.toAdd.2) := rfl

/-- The values of the character `(a, b) ↦ (-1)^(a + b)` have square `1`. -/
theorem toricSumCharacter_sq (p : Multiplicative (ZMod 2 × ZMod 2)) :
    toricSumCharacter k p ^ 2 = 1 := by
  rw [toricSumCharacter_apply, sq, ← zsign_add, CharTwo.add_self_eq_zero, zsign_zero]

variable {k}

/-- The toric code with the twist `c g g` multiplied by the character `(a, b) ↦ (-1)^(a + b)`
is modular when `2 ≠ 0`. -/
theorem isModular_toric_trans_charAut (h2 : (2 : k) ≠ 0) :
    IsModular k (twist (toricCocycle k) ≪≫
      charAut (toCocycle (toricCocycle k)) (toricSumCharacter k)) :=
  (isModular_twist_trans_charAut_iff _ _ (toricSumCharacter_sq k)).2
    (toricCocycle_nondegenerate h2)

/-- A sum over the group `ℤ/2 × ℤ/2`, written multiplicatively. -/
theorem sum_multiplicative_zmod_two_prod {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod 2 × ZMod 2) → M) :
    ∑ p, f p = f (Multiplicative.ofAdd (0, 0)) + f (Multiplicative.ofAdd (0, 1)) +
      f (Multiplicative.ofAdd (1, 0)) + f (Multiplicative.ofAdd (1, 1)) := by
  rw [Fintype.sum_equiv Multiplicative.toAdd f (fun x => f (Multiplicative.ofAdd x))
    (fun _ => rfl), Pointed.sum_zmod_two_prod]

/-- The toric code with the twist `c g g`: the sum `∑ θ^(±1) d^2` over the classes of simple
objects is `1 + 1 + 1 - 1 = 2`. -/
theorem gaussSumAux_toric (ε : ℤˣ) : gaussSumAux k (twist (toricCocycle k)) ε = 2 := by
  rw [gaussSumAux, finsum_simpleClass_twist _ fun t d => t ^ (ε : ℤ) * d ^ 2,
    sum_multiplicative_zmod_two_prod]
  simp only [toricCocycle_braid_self, toAdd_ofAdd]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

/-- The toric code with the twist `c g g` multiplied by the character `(a, b) ↦ (-1)^(a + b)`:
the sum `∑ θ^(±1) d^2` over the classes of simple objects is `1 - 1 - 1 - 1 = -2`. -/
theorem gaussSumAux_toric_trans_charAut (ε : ℤˣ) :
    gaussSumAux k (twist (toricCocycle k) ≪≫
      charAut (toCocycle (toricCocycle k)) (toricSumCharacter k)) ε = -2 := by
  rw [gaussSumAux, finsum_simpleClass_twist_trans_charAut _ _ fun t d => t ^ (ε : ℤ) * d ^ 2,
    sum_multiplicative_zmod_two_prod]
  simp only [toricCocycle_braid_self, toricSumCharacter_apply, toAdd_ofAdd]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [zsign_zero, zsign_one, h11] <;> norm_num

end VecG

end TensorCat
