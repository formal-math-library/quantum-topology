import Canon.Lemmas.TensorCat.VecG.CoendHopfMatrix
import Canon.Lemmas.TensorCat.VecG.CoendModels
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex

/-!
# The twisted sums of the pairing for the toric code and for `ℤ/3`

For the coend of graded vector spaces of a finite group with a bicharacter, the integral `μ` and
the constant `λ` of the modular category are read off the two sums `∑ θ_g^∓¹ P(g, h)` of the
twist and the pairing `P`.  For the toric code they are both `2 θ_h`.  For `ℤ/3` over `ℂ` with
`c(x, y) = ω ^ (x y)` they are `(1 + 2 ω²) θ_h` and `(1 + 2 ω) θ_h⁻¹`, so that `μ = c ∑ e_g` with
`c = -i (1 + 2 ω) / 3`, a square root of `1/3`, and `λ = i`.

* `TensorCat.VecG.sum_twist_pairingScalar_toricCocycle`: the sums for the toric code.
* `TensorCat.VecG.eq_zero_of_sum_mul_pairingScalar_cyclicThreeComplex`: nondegeneracy.
* `TensorCat.VecG.sum_twist_inv_pairingScalar_cyclicThreeComplex`,
  `TensorCat.VecG.sum_twist_pairingScalar_cyclicThreeComplex`: the sums for `ℤ/3`.
-/

open CategoryTheory groupCohomology

namespace TensorCat

namespace VecG

section Toric

variable {k : Type} [Field k]

/-- The associator of the toric code is trivial. -/
theorem toricCocycle_assoc (a b c : Multiplicative (ZMod 2 × ZMod 2)) :
    (mulAbelianCocycles₃.toCocycle (toricCocycle k)).1 a b c = 1 := rfl

/-- The sums of the twist, or its inverse, against the pairing of the toric code. -/
theorem sum_twist_pairingScalar_toricCocycle (h : Multiplicative (ZMod 2 × ZMod 2)) :
    ∑ g, ((toricCocycle k).1.2 g g : k) * (pairingScalar (toricCocycle k) g h : k) =
      2 * ((toricCocycle k).1.2 h h : k) := by
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  have hh : ∀ x : Multiplicative (ZMod 2 × ZMod 2),
      x = Multiplicative.ofAdd (0, 0) ∨ x = Multiplicative.ofAdd (0, 1) ∨
        x = Multiplicative.ofAdd (1, 0) ∨ x = Multiplicative.ofAdd (1, 1) := by decide
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 2 × ZMod 2))) =
      {Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0),
        Multiplicative.ofAdd (1, 1)} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases hh h with rfl | rfl | rfl | rfl <;>
    simp [pairingScalar_toricCocycle, toricCocycle_braid, zsign_zero, zsign_one, e] <;> norm_num

/-- The twist of the toric code is its own inverse. -/
theorem inv_braid_self_toricCocycle (g : Multiplicative (ZMod 2 × ZMod 2)) :
    ((toricCocycle k).1.2 g g)⁻¹ = (toricCocycle k).1.2 g g := by
  rw [toricCocycle_braid]
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz (g.toAdd.1 * g.toAdd.2) with h | h <;> simp [h, zsign_zero, zsign_one]

end Toric

section CyclicThree

/-- The associator of the example is trivial. -/
theorem cyclicThreeComplex_assoc (a b c : Multiplicative (ZMod 3)) :
    (mulAbelianCocycles₃.toCocycle cyclicThreeComplex).1 a b c = 1 := by
  simp [cyclicThreeComplex, mulAbelianCocycles₃.toCocycle_apply,
    mulAbelianCocycles₃.cyclic, cyclicAssoc, pow_mul, cubeRootUnit_pow_three]

private theorem pow_mod_three (n : ℕ) :
    (cubeRootUnit : ℂ) ^ n = (cubeRootUnit : ℂ) ^ (n % 3) := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
  exact congrArg Units.val (cubeRootUnit_pow_eq_pow_iff.2 (Nat.mod_modEq n 3).symm)

/-- The cube root of unity satisfies `1 + ω + ω² = 0`. -/
theorem one_add_cubeRootUnit_add_sq :
    1 + (cubeRootUnit : ℂ) + (cubeRootUnit : ℂ) ^ 2 = 0 := by
  have h := (IsPrimitiveRoot.coe_units_iff.2 isPrimitiveRoot_cubeRootUnit).geom_sum_eq_zero
    (by norm_num : 1 < 3)
  simpa [Finset.sum_range_succ, add_assoc] using h

private theorem univ_three : (Finset.univ : Finset (Multiplicative (ZMod 3))) =
    {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by decide

/-- The values of the pairing of the coend of the example. -/
theorem pairingScalar_cyclicThreeComplex (g h : Multiplicative (ZMod 3)) :
    (pairingScalar cyclicThreeComplex g h : ℂ) =
      (cubeRootUnit : ℂ) ^ (g.toAdd.val * h.toAdd.val) := by
  rw [pairingScalar_eq_of_assoc _ cyclicThreeComplex_assoc, cyclicThreeComplex_braid,
    cyclicThreeComplex_braid, ← pow_add, Units.val_pow_eq_pow_val, pow_mod_three]
  conv_rhs => rw [pow_mod_three]
  congr 1
  revert g h
  decide

/-- The pairing of the coend of the example is nondegenerate. -/
theorem eq_zero_of_sum_mul_pairingScalar_cyclicThreeComplex (v : Multiplicative (ZMod 3) → ℂ)
    (hv : ∀ h, ∑ g, v g * (pairingScalar cyclicThreeComplex g h : ℂ) = 0) : v = 0 := by
  have hs := one_add_cubeRootUnit_add_sq
  have h0 := hv (Multiplicative.ofAdd 0)
  have h1 := hv (Multiplicative.ofAdd 1)
  have h2 := hv (Multiplicative.ofAdd 2)
  rw [univ_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h0 h1 h2
  simp only [pairingScalar_cyclicThreeComplex, toAdd_ofAdd, show (0 : ZMod 3).val = 0 from rfl,
    show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl] at h0 h1 h2
  rw [pow_mod_three (2 * 2)] at h2
  norm_num at h0 h1 h2
  have hcube : (cubeRootUnit : ℂ) ^ 3 = 1 := by rw [pow_mod_three]; norm_num
  generalize (cubeRootUnit : ℂ) = w at hs h1 h2 hcube
  generalize ha : v (Multiplicative.ofAdd 0) = a at h0 h1 h2
  generalize hb : v (Multiplicative.ofAdd 1) = b at h0 h1 h2
  generalize hc : v (Multiplicative.ofAdd 2) = c at h0 h1 h2
  have ea : (3 : ℂ) * a = 0 := by linear_combination h0 + h1 + h2 - (b + c) * hs
  have eb : (3 : ℂ) * b = 0 := by
    linear_combination h0 + w ^ 2 * h1 + w * h2 - a * hs - c * hs - 2 * b * hcube -
      c * w * hcube
  have ec : (3 : ℂ) * c = 0 := by linear_combination 3 * h0 - ea - eb
  funext g
  have hg : ∀ g : Multiplicative (ZMod 3), g = Multiplicative.ofAdd 0 ∨
      g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 2 := by decide
  rcases hg g with rfl | rfl | rfl
  · exact ha.trans ((mul_eq_zero.1 ea).resolve_left three_ne_zero)
  · exact hb.trans ((mul_eq_zero.1 eb).resolve_left three_ne_zero)
  · exact hc.trans ((mul_eq_zero.1 ec).resolve_left three_ne_zero)

private theorem cases_three (g : Multiplicative (ZMod 3)) : g = Multiplicative.ofAdd 0 ∨
    g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 2 := by
  revert g
  decide

/-- The inverse twist of the example, as a power of `ω`. -/
theorem inv_braid_self_cyclicThreeComplex (g : Multiplicative (ZMod 3)) :
    (cyclicThreeComplex.1.2 g g)⁻¹ = cubeRootUnit ^ (2 * (g.toAdd.val * g.toAdd.val)) := by
  rw [inv_eq_iff_mul_eq_one, cyclicThreeComplex_braid, ← pow_add, ← pow_zero cubeRootUnit,
    cubeRootUnit_pow_eq_pow_iff]
  revert g
  decide

/-- The sum of the inverse twist against the pairing. -/
theorem sum_twist_inv_pairingScalar_cyclicThreeComplex (h : Multiplicative (ZMod 3)) :
    ∑ g, (((cyclicThreeComplex.1.2 g g)⁻¹ : ℂˣ) : ℂ) *
        (pairingScalar cyclicThreeComplex g h : ℂ) =
      (1 + 2 * (cubeRootUnit : ℂ) ^ 2) * (cyclicThreeComplex.1.2 h h : ℂ) := by
  have e : ∀ g : Multiplicative (ZMod 3), (((cyclicThreeComplex.1.2 g g)⁻¹ : ℂˣ) : ℂ) *
      (pairingScalar cyclicThreeComplex g h : ℂ) = (cubeRootUnit : ℂ) ^
        ((2 * (g.toAdd.val * g.toAdd.val) + g.toAdd.val * h.toAdd.val) % 3) := fun g => by
    rw [inv_braid_self_cyclicThreeComplex, pairingScalar_cyclicThreeComplex,
      Units.val_pow_eq_pow_val, ← pow_add, pow_mod_three]
  have hs := one_add_cubeRootUnit_add_sq
  rw [Finset.sum_congr rfl fun g _ => e g, univ_three, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, cyclicThreeComplex_braid,
    Units.val_pow_eq_pow_val, pow_mod_three (h.toAdd.val * h.toAdd.val)]
  rcases cases_three h with rfl | rfl | rfl <;>
    simp only [toAdd_ofAdd, show (0 : ZMod 3).val = 0 from rfl,
      show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl] <;>
    norm_num <;>
    first
      | ring1
      | linear_combination (2 - 2 * (cubeRootUnit : ℂ)) * hs

/-- The sum of the twist against the pairing. -/
theorem sum_twist_pairingScalar_cyclicThreeComplex (h : Multiplicative (ZMod 3)) :
    ∑ g, (cyclicThreeComplex.1.2 g g : ℂ) * (pairingScalar cyclicThreeComplex g h : ℂ) =
      (1 + 2 * (cubeRootUnit : ℂ)) * (((cyclicThreeComplex.1.2 h h)⁻¹ : ℂˣ) : ℂ) := by
  have e : ∀ g : Multiplicative (ZMod 3), (cyclicThreeComplex.1.2 g g : ℂ) *
      (pairingScalar cyclicThreeComplex g h : ℂ) = (cubeRootUnit : ℂ) ^
        ((g.toAdd.val * g.toAdd.val + g.toAdd.val * h.toAdd.val) % 3) := fun g => by
    rw [cyclicThreeComplex_braid, pairingScalar_cyclicThreeComplex,
      Units.val_pow_eq_pow_val, ← pow_add, pow_mod_three]
  have hs := one_add_cubeRootUnit_add_sq
  rw [Finset.sum_congr rfl fun g _ => e g, univ_three, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, inv_braid_self_cyclicThreeComplex,
    Units.val_pow_eq_pow_val, pow_mod_three (2 * (h.toAdd.val * h.toAdd.val))]
  rcases cases_three h with rfl | rfl | rfl <;>
    simp only [toAdd_ofAdd, show (0 : ZMod 3).val = 0 from rfl,
      show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl] <;>
    norm_num <;>
    first
      | ring1
      | linear_combination (2 - 2 * (cubeRootUnit : ℂ)) * hs

/-- The scalar `c = -i (1 + 2 ω) / 3` of the integral of the example. -/
noncomputable def cyclicThreeScalar : ℂ := -Complex.I * (1 + 2 * (cubeRootUnit : ℂ)) / 3

/-- The constant `λ = i` of the example. -/
noncomputable def cyclicThreeLambda : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

theorem cyclicThreeScalar_mul_sq :
    cyclicThreeScalar * (1 + 2 * (cubeRootUnit : ℂ) ^ 2) = -Complex.I := by
  rw [cyclicThreeScalar]
  linear_combination (-Complex.I / 3) * (4 * (cubeRootUnit : ℂ) - 2) * one_add_cubeRootUnit_add_sq

theorem cyclicThreeScalar_mul :
    cyclicThreeScalar * (1 + 2 * (cubeRootUnit : ℂ)) = Complex.I := by
  rw [cyclicThreeScalar]
  linear_combination (-Complex.I / 3) * 4 * one_add_cubeRootUnit_add_sq

theorem cyclicThreeScalar_sq : cyclicThreeScalar * cyclicThreeScalar = 1 / 3 := by
  have h := cyclicThreeScalar_mul
  have hc : cyclicThreeScalar = -Complex.I * (1 + 2 * (cubeRootUnit : ℂ)) / 3 := rfl
  linear_combination (-Complex.I / 3) * h + cyclicThreeScalar * hc +
    (-1 / 3 : ℂ) * Complex.I_mul_I

end CyclicThree

end VecG

end TensorCat
