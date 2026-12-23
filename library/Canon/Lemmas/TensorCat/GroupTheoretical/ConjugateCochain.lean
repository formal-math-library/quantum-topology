/-
The two corrections of a conjugated cochain by a normalised 3-cocycle.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Tactic.Abel

/-!
# Corrections of a conjugated cochain

Conjugating a function on a subgroup by `g` in presence of a 3-cocycle `ω` needs a correcting
factor. Two such factors appear: `fixCorrection`, from an object fixed by the subgroup, and
`moveCorrection`, from moving the algebra past `δ_{g⁻¹}`.

* `groupCohomology.fixCorrection_eq`: they differ by the coboundary of `correctionShift`.
* `groupCohomology.algebraCorrection_eq`: the factor in the product of the conjugated algebra
  differs from `fixCorrection` by the coboundary of `algebraShift`.
-/

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M] (ω : G → G → G → M) (g : G)

/-- The factor in the cochain of an object fixed by the conjugated subgroup. -/
def fixCorrection (x y : G) : M :=
  ω (g * x * g⁻¹) g y * (ω g x y * ω (g * x * g⁻¹) (g * y * g⁻¹) g)⁻¹

/-- The factor from moving the conjugated subgroup past `g⁻¹`. -/
def moveCorrection (x y : G) : M :=
  ω x y g⁻¹ * ω g⁻¹ (g * x * g⁻¹) (g * y * g⁻¹) * (ω x g⁻¹ (g * y * g⁻¹))⁻¹

/-- The function whose coboundary relates the two factors. -/
def correctionShift (u : G) : M :=
  ω g (u * g⁻¹) g * ω u g⁻¹ g * ω g g⁻¹ (g * u * g⁻¹) * (ω g g⁻¹ g)⁻¹

/-- The function whose coboundary relates the factor in the product of the conjugated algebra
with `fixCorrection`. -/
def algebraShift (u : G) : M :=
  ω g⁻¹ (g * u * g⁻¹) g * (ω g g⁻¹ (g * u))⁻¹ * (ω g⁻¹ g g⁻¹)⁻¹

variable {ω}

/-- A normalised 3-cocycle is `1` when its first argument is `1`. -/
theorem IsNormalizedMulCocycle₃.map_one_fst (hω : IsNormalizedMulCocycle₃ ω) (a b : G) :
    ω 1 a b = 1 := by
  have h := hω.1 1 1 a b
  simp only [one_mul, hω.2, mul_one] at h
  exact mul_eq_left.mp h.symm

/-- A normalised 3-cocycle is `1` when its last argument is `1`. -/
theorem IsNormalizedMulCocycle₃.map_one_thd (hω : IsNormalizedMulCocycle₃ ω) (a b : G) :
    ω a b 1 = 1 := by
  have h := hω.1 a b 1 1
  simp only [mul_one, hω.2, one_mul] at h
  exact mul_eq_left.mp h.symm

/-- The two factors differ by a coboundary. -/
theorem fixCorrection_eq (hω : IsNormalizedMulCocycle₃ ω) (x y : G) :
    fixCorrection ω g x y * correctionShift ω g (x * y) =
      moveCorrection ω g x y * (correctionShift ω g x * correctionShift ω g y) := by
  apply Additive.ofMul.injective
  let F : G → G → G → Additive M := fun a b c => Additive.ofMul (ω a b c)
  have hR : ∀ a b c d : G,
      F (a * b) c d + F a b (c * d) - (F a b c + F a (b * c) d + F b c d) = 0 := fun a b c d =>
    sub_eq_zero.mpr (congrArg Additive.ofMul (hω.1 a b c d))
  have h1 : ∀ a b : G, F 1 a b = 0 := fun a b => congrArg Additive.ofMul (hω.map_one_fst a b)
  have h2 : ∀ a b : G, F a 1 b = 0 := fun a b => congrArg Additive.ofMul (hω.2 a b)
  have h3 : ∀ a b : G, F a b 1 = 0 := fun a b => congrArg Additive.ofMul (hω.map_one_thd a b)
  have r1 := hR g g⁻¹ g y
  have r2 := hR g g⁻¹ (g * x * g⁻¹) (g * y * g⁻¹)
  have r3 := hR g g⁻¹ (g * y * g⁻¹) g
  have r4 := hR g (x * g⁻¹) g y
  have r5 := hR g (x * g⁻¹) (g * y * g⁻¹) g
  have r6 := hR x g⁻¹ g y
  have r7 := hR x g⁻¹ (g * y * g⁻¹) g
  have r8 := hR x y g⁻¹ g
  simp only [fixCorrection, moveCorrection, correctionShift, ofMul_mul, ofMul_inv]
  change F (g * x * g⁻¹) g y + -(F g x y + F (g * x * g⁻¹) (g * y * g⁻¹) g) +
      (F g (x * y * g⁻¹) g + F (x * y) g⁻¹ g + F g g⁻¹ (g * (x * y) * g⁻¹) + -F g g⁻¹ g) =
    F x y g⁻¹ + F g⁻¹ (g * x * g⁻¹) (g * y * g⁻¹) + -F x g⁻¹ (g * y * g⁻¹) +
      (F g (x * g⁻¹) g + F x g⁻¹ g + F g g⁻¹ (g * x * g⁻¹) + -F g g⁻¹ g +
        (F g (y * g⁻¹) g + F y g⁻¹ g + F g g⁻¹ (g * y * g⁻¹) + -F g g⁻¹ g))
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_inv_cancel, mul_one, h1, h2, h3] at r1 r2 r3 r4 r5 r6 r7 r8 ⊢
  rw [← sub_eq_zero]
  rw [show (0 : Additive M) = -(0 : Additive M) + 0 + 0 + 0 - 0 + 0 - 0 + 0 by abel]
  conv_rhs => arg 2; rw [← r8]
  conv_rhs => arg 1; arg 2; rw [← r7]
  conv_rhs => arg 1; arg 1; arg 2; rw [← r6]
  conv_rhs => arg 1; arg 1; arg 1; arg 2; rw [← r5]
  conv_rhs => arg 1; arg 1; arg 1; arg 1; arg 2; rw [← r4]
  conv_rhs => arg 1; arg 1; arg 1; arg 1; arg 1; arg 2; rw [← r3]
  conv_rhs => arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2; rw [← r2]
  conv_rhs => arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; rw [← r1]
  abel

/-- The factor in the product of `δ_{g⁻¹} ⊗ δ_a ⊗ δ_g` and `δ_{g⁻¹} ⊗ δ_b ⊗ δ_g`, for
`a = g x g⁻¹` and `b = g y g⁻¹`, differs from `fixCorrection` by a coboundary. -/
theorem algebraCorrection_eq (hω : IsNormalizedMulCocycle₃ ω) (x y : G) :
    ω (x * g⁻¹) g y * ω g⁻¹ (g * y * g⁻¹) g * (ω g g⁻¹ (g * y))⁻¹ * (ω g⁻¹ g g⁻¹)⁻¹ *
        ω g⁻¹ (g * x * g⁻¹) (g * y) * (ω (g * x * g⁻¹) (g * y * g⁻¹) g)⁻¹ *
        (ω g⁻¹ (g * (x * y) * g⁻¹) g)⁻¹ * algebraShift ω g (x * y) =
      fixCorrection ω g x y * (algebraShift ω g x * algebraShift ω g y) := by
  apply Additive.ofMul.injective
  let F : G → G → G → Additive M := fun a b c => Additive.ofMul (ω a b c)
  have hR : ∀ a b c d : G,
      F (a * b) c d + F a b (c * d) - (F a b c + F a (b * c) d + F b c d) = 0 := fun a b c d =>
    sub_eq_zero.mpr (congrArg Additive.ofMul (hω.1 a b c d))
  have h1 : ∀ a b : G, F 1 a b = 0 := fun a b => congrArg Additive.ofMul (hω.map_one_fst a b)
  have r1 := hR g g⁻¹ (g * x * g⁻¹) g
  have r2 := hR g g⁻¹ (g * x * g⁻¹) (g * y)
  have r3 := hR g (x * g⁻¹) g y
  simp only [fixCorrection, algebraShift, ofMul_mul, ofMul_inv]
  change F (x * g⁻¹) g y + F g⁻¹ (g * y * g⁻¹) g + -F g g⁻¹ (g * y) + -F g⁻¹ g g⁻¹ +
        F g⁻¹ (g * x * g⁻¹) (g * y) + -F (g * x * g⁻¹) (g * y * g⁻¹) g +
        -F g⁻¹ (g * (x * y) * g⁻¹) g +
        (F g⁻¹ (g * (x * y) * g⁻¹) g + -F g g⁻¹ (g * (x * y)) + -F g⁻¹ g g⁻¹) =
    F (g * x * g⁻¹) g y + -(F g x y + F (g * x * g⁻¹) (g * y * g⁻¹) g) +
      (F g⁻¹ (g * x * g⁻¹) g + -F g g⁻¹ (g * x) + -F g⁻¹ g g⁻¹ +
        (F g⁻¹ (g * y * g⁻¹) g + -F g g⁻¹ (g * y) + -F g⁻¹ g g⁻¹))
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_inv_cancel, mul_one,
    h1] at r1 r2 r3 ⊢
  rw [← sub_eq_zero]
  rw [show (0 : Additive M) = 0 - 0 - 0 by abel]
  conv_rhs => arg 2; rw [← r3]
  conv_rhs => arg 1; arg 2; rw [← r2]
  conv_rhs => arg 1; arg 1; rw [← r1]
  abel

end groupCohomology
