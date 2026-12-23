/-
Real differential forms on `ℂ^d` in coordinates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Forms on `ℂ^d` in coordinates

A form at a point of `ℂ^d` is given by its coefficients at the sets of the `2 d` real coordinates
`(k, 0)`, the real part of `z k`, and `(k, 1)`, its imaginary part, ordered lexicographically.
The product is that of the exterior algebra; a real linear map pulls forms back; the exterior
derivative of a field of forms is `∑ dx_a ∧ ∂_a`.

* `HodgeRiemann.Form`: the forms at a point, an algebra.
* `HodgeRiemann.Form.gr`: the forms of a given degree.
* `HodgeRiemann.Form.pullback`: pullback along a linear map.
* `HodgeRiemann.Form.J`: pullback along multiplication by `i`.
* `HodgeRiemann.Form.extD`: the exterior derivative.
-/

open Module

noncomputable section

namespace HodgeRiemann

/-- The real coordinates of `ℂ^d`: the real and the imaginary part of every coordinate. -/
abbrev Coord (d : ℕ) : Type := Fin d ×ₗ Fin 2

/-- A form at a point of `ℂ^d`: its coefficients at the sets of real coordinates. -/
def Form (d : ℕ) : Type := Finset (Coord d) → ℝ

namespace Form

variable {d e : ℕ}

instance : AddCommGroup (Form d) := inferInstanceAs (AddCommGroup (Finset (Coord d) → ℝ))

instance : Module ℝ (Form d) := inferInstanceAs (Module ℝ (Finset (Coord d) → ℝ))

instance : NormedAddCommGroup (Form d) :=
  inferInstanceAs (NormedAddCommGroup (Finset (Coord d) → ℝ))

instance : NormedSpace ℝ (Form d) := inferInstanceAs (NormedSpace ℝ (Finset (Coord d) → ℝ))

instance : FiniteDimensional ℝ (Form d) :=
  inferInstanceAs (FiniteDimensional ℝ (Finset (Coord d) → ℝ))

/-- The coefficients of a form in the exterior algebra of the coordinate covectors. -/
def exteriorEquiv (d : ℕ) : ExteriorAlgebra ℝ (Coord d → ℝ) ≃ₗ[ℝ] Form d :=
  (Pi.basisFun ℝ (Coord d)).ExteriorAlgebra.equivFun

instance : Mul (Form d) :=
  ⟨fun a b => exteriorEquiv d ((exteriorEquiv d).symm a * (exteriorEquiv d).symm b)⟩

instance : One (Form d) := ⟨exteriorEquiv d 1⟩

theorem mul_def (a b : Form d) :
    a * b = exteriorEquiv d ((exteriorEquiv d).symm a * (exteriorEquiv d).symm b) := rfl

theorem one_def : (1 : Form d) = exteriorEquiv d 1 := rfl

theorem symm_mul (a b : Form d) : (exteriorEquiv d).symm (a * b) =
    (exteriorEquiv d).symm a * (exteriorEquiv d).symm b := by
  rw [mul_def, LinearEquiv.symm_apply_apply]

instance : Ring (Form d) where
  mul_assoc a b c := by simp only [mul_def, LinearEquiv.symm_apply_apply, mul_assoc]
  one_mul a := by simp only [mul_def, one_def, LinearEquiv.symm_apply_apply, one_mul,
    LinearEquiv.apply_symm_apply]
  mul_one a := by simp only [mul_def, one_def, LinearEquiv.symm_apply_apply, mul_one,
    LinearEquiv.apply_symm_apply]
  left_distrib a b c := by simp only [mul_def, map_add, mul_add]
  right_distrib a b c := by simp only [mul_def, map_add, add_mul]
  zero_mul a := by simp only [mul_def, map_zero, zero_mul]
  mul_zero a := by simp only [mul_def, map_zero, mul_zero]

instance : Algebra ℝ (Form d) :=
  Algebra.ofModule
    (fun r a b => by simp only [mul_def, map_smul, smul_mul_assoc])
    (fun r a b => by simp only [mul_def, map_smul, mul_smul_comm])

/-- The exterior algebra of the coordinate covectors and the forms are the same algebra. -/
def exteriorAlgEquiv (d : ℕ) : ExteriorAlgebra ℝ (Coord d → ℝ) ≃ₐ[ℝ] Form d :=
  AlgEquiv.ofLinearEquiv (exteriorEquiv d) rfl fun a b => by
    simp only [mul_def, LinearEquiv.symm_apply_apply]

/-- The monomial of a set of coordinates. -/
def monomial (s : Finset (Coord d)) : Form d :=
  (Pi.single s 1 : Finset (Coord d) → ℝ)

/-- The coordinate covector `dx_a`. -/
def coordForm (a : Coord d) : Form d := monomial {a}

/-- The forms of degree `k`. -/
def gr (d k : ℕ) : Submodule ℝ (Form d) where
  carrier := {f | ∀ s : Finset (Coord d), s.card ≠ k → f s = 0}
  add_mem' ha hb s hs := by
    change _ + _ = (0 : ℝ)
    rw [ha s hs, hb s hs, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r f hf s hs := by
    change r • f s = 0
    rw [hf s hs, smul_zero]

/-- The coefficient of the volume form `dx₁ ∧ dy₁ ∧ dx₂ ∧ …`. -/
def top (d : ℕ) : Form d →ₗ[ℝ] ℝ where
  toFun f := f Finset.univ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vector of the coordinate `a`. -/
def coordVec (a : Coord d) : Fin d → ℂ :=
  Pi.single (ofLex a).1 (if (ofLex a).2 = 0 then 1 else Complex.I)

/-- The value of the coordinate `a` at a vector. -/
def coordFun (a : Coord d) : (Fin d → ℂ) →ₗ[ℝ] ℝ :=
  (if (ofLex a).2 = 0 then Complex.reLm else Complex.imLm) ∘ₗ
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) (ofLex a).1)

/-- The covectors of `ℂ^e` pulled back along a linear map. -/
def dualMap (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) : (Coord e → ℝ) →ₗ[ℝ] (Coord d → ℝ) where
  toFun x b := ∑ a, x a * coordFun a (f (coordVec b))
  map_add' x y := by
    funext b
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    funext b
    simp [Finset.mul_sum, mul_assoc]

/-- Pullback of forms along a real linear map. -/
def pullback (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) : Form e →ₐ[ℝ] Form d :=
  ((exteriorAlgEquiv d).toAlgHom.comp (ExteriorAlgebra.map (dualMap f))).comp
    (exteriorAlgEquiv e).symm.toAlgHom

/-- Pullback along multiplication by `i`. -/
def J (d : ℕ) : Form d →ₐ[ℝ] Form d :=
  pullback ((Complex.I • LinearMap.id : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).restrictScalars ℝ)

/-- The exterior derivative of a field of forms. -/
def extD (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ) : Form d :=
  ∑ a, coordForm a * fderiv ℝ f z (coordVec a)

end Form

end HodgeRiemann
