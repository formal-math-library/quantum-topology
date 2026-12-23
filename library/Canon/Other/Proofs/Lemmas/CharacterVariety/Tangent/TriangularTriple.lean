import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Twisted triples of first and second order upper and lower terms

A bilinear pairing `P : A → B → C` gives a group of quadruples of a scalar `u`, an upper term in
`A`, a lower term in `B` and a diagonal term in `C`. It is the group in which the second order
deformations of a diagonal representation in `SL₂` live: `u` is the square of the eigenvalue, `A`
and `B` carry the two first order off-diagonal terms and `P` their product on the diagonal.
-/

noncomputable section

namespace Canon.CharacterVariety.Tangent

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

/-- The terms of a second order deformation of a diagonal matrix of `SL₂`, for a pairing `P`. -/
@[ext]
structure TriangularTriple (P : A →ₗ[ℂ] B →ₗ[ℂ] C) where
  /-- The ratio of the eigenvalues. -/
  unit : ℂˣ
  /-- The first order upper term. -/
  left : A
  /-- The first order lower term. -/
  right : B
  /-- The second order diagonal term. -/
  centre : C

namespace TriangularTriple

variable {P : A →ₗ[ℂ] B →ₗ[ℂ] C}

instance : Mul (TriangularTriple P) :=
  ⟨fun x y => ⟨x.unit * y.unit, y.left + (y.unit : ℂ)⁻¹ • x.left,
    (y.unit : ℂ) • x.right + y.right,
    x.centre + y.centre + (y.unit : ℂ)⁻¹ • P x.left y.right⟩⟩

instance : One (TriangularTriple P) :=
  ⟨⟨1, 0, 0, 0⟩⟩

instance : Inv (TriangularTriple P) :=
  ⟨fun x => ⟨x.unit⁻¹, -((x.unit : ℂ) • x.left), -((x.unit : ℂ)⁻¹ • x.right),
    -x.centre + P x.left x.right⟩⟩

@[simp] theorem unit_mul (x y : TriangularTriple P) : (x * y).unit = x.unit * y.unit := rfl

@[simp] theorem left_mul (x y : TriangularTriple P) :
    (x * y).left = y.left + (y.unit : ℂ)⁻¹ • x.left := rfl

@[simp] theorem right_mul (x y : TriangularTriple P) :
    (x * y).right = (y.unit : ℂ) • x.right + y.right := rfl

@[simp] theorem centre_mul (x y : TriangularTriple P) :
    (x * y).centre = x.centre + y.centre + (y.unit : ℂ)⁻¹ • P x.left y.right := rfl

@[simp] theorem unit_one : (1 : TriangularTriple P).unit = 1 := rfl

@[simp] theorem left_one : (1 : TriangularTriple P).left = 0 := rfl

@[simp] theorem right_one : (1 : TriangularTriple P).right = 0 := rfl

@[simp] theorem centre_one : (1 : TriangularTriple P).centre = 0 := rfl

@[simp] theorem unit_inv (x : TriangularTriple P) : x⁻¹.unit = x.unit⁻¹ := rfl

@[simp] theorem left_inv (x : TriangularTriple P) : x⁻¹.left = -((x.unit : ℂ) • x.left) := rfl

@[simp] theorem right_inv (x : TriangularTriple P) :
    x⁻¹.right = -((x.unit : ℂ)⁻¹ • x.right) := rfl

@[simp] theorem centre_inv (x : TriangularTriple P) :
    x⁻¹.centre = -x.centre + P x.left x.right := rfl

instance : Group (TriangularTriple P) :=
  Group.ofLeftAxioms
    (fun x y z => by
      have hy : (y.unit : ℂ) ≠ 0 := y.unit.ne_zero
      ext
      · simp [mul_assoc]
      · simp [smul_add, smul_smul, mul_comm, add_assoc]
      · simp [smul_add, smul_smul, mul_comm, add_assoc]
      · simp only [centre_mul, unit_mul, left_mul, right_mul, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, Units.val_mul, smul_add, smul_smul]
        match_scalars <;> field_simp)
    (fun x => by ext <;> simp)
    (fun x => by
      have hx : (x.unit : ℂ) ≠ 0 := x.unit.ne_zero
      ext
      · simp
      · simp [smul_smul, hx]
      · simp [smul_smul, hx]
      · simp [smul_smul, hx])

variable {A' B' C' : Type*} [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B']
  [AddCommGroup C'] [Module ℂ C'] {P' : A' →ₗ[ℂ] B' →ₗ[ℂ] C'}

/-- Linear maps of the terms that respect the pairings give a map of the groups. -/
def map (α : A →ₗ[ℂ] A') (β : B →ₗ[ℂ] B') (γ : C →ₗ[ℂ] C')
    (h : ∀ a b, γ (P a b) = P' (α a) (β b)) : TriangularTriple P →* TriangularTriple P' where
  toFun x := ⟨x.unit, α x.left, β x.right, γ x.centre⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [h]

end TriangularTriple

end Canon.CharacterVariety.Tangent

end
