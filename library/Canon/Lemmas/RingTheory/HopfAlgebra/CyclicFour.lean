/-
An element of `ℂ[ℤ/4] ⊗ ℂ[ℤ/4]` that is multiplicative in its second leg but not in its first.
-/
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# A twist of the group algebra of `ℤ/4` that is a bicharacter in one leg only

In the group algebra `U = ℂ[ℤ/4]` with generator `g`, the element

`R = ½ ((1 + g²) ⊗ 1 + (1 - g²) ⊗ g)`

of `U ⊗ U` is, in the basis of the characters `χ_a (g) = i ^ a` of `ℤ/4`, the function
`R (a, c) = i ^ (ā c)` with `ā ∈ {0, 1}` the parity of `a`.  It is invertible, satisfies
`(id ⊗ Δ) R = R₁₃ R₁₂`, and with `v = ½ (1 + g - g² + g³)` (the function `(1, 1, -1, 1)`) it
satisfies `Δ v · R₂₁ R = v ⊗ v`; its Drinfeld element is `u = g³ v`.  But
`(Δ ⊗ id) R ≠ R₁₃ R₂₃`: at the character `χ_1`, `((χ_1 χ_1) ⊗ id) R = 1` while
`((χ_1 ⊗ id) R)² = g²`.
-/

open scoped TensorProduct
open Coalgebra

noncomputable section

namespace HopfAlgebra.CyclicFour

/-- The group algebra `ℂ[ℤ/4]`. -/
abbrev C4 : Type := MonoidAlgebra ℂ (Multiplicative (ZMod 4))

/-- The generator `g` of `ℂ[ℤ/4]`. -/
def g : C4 := MonoidAlgebra.of ℂ (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 1)

/-- The element `g²` of `ℂ[ℤ/4]`. -/
def g2 : C4 := MonoidAlgebra.of ℂ (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 2)

/-- The element `g³` of `ℂ[ℤ/4]`. -/
def g3 : C4 := MonoidAlgebra.of ℂ (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 3)

/-- In `ℂ[ℤ/4]` the product of `g` with itself is `g2`. -/
theorem g_mul_g : g * g = g2 := by
  rw [g, g2, ← map_mul, ← ofAdd_add]
  rfl

/-- In `ℂ[ℤ/4]` the product of `g` and `g2` is `g3`. -/
theorem g_mul_g2 : g * g2 = g3 := by
  rw [g, g2, g3, ← map_mul, ← ofAdd_add]
  rfl

/-- In `ℂ[ℤ/4]` the product of `g` and `g3` is `1`. -/
theorem g_mul_g3 : g * g3 = 1 := by
  rw [g, g3, ← map_mul, ← ofAdd_add, show (1 : ZMod 4) + 3 = 0 by decide, ofAdd_zero, map_one]

/-- In `ℂ[ℤ/4]` the product of `g2` and `g` is `g3`. -/
theorem g2_mul_g : g2 * g = g3 := by rw [mul_comm, g_mul_g2]

/-- The element `g2` is the square of `g`. -/
theorem g2_eq : g2 = g * g := g_mul_g.symm

/-- The element `g3` is the cube of `g`. -/
theorem g3_eq : g3 = g * g * g := by rw [g_mul_g, mul_comm, g_mul_g2]

/-- The fourth power of `g` is `1`. -/
theorem g_pow_four : g * g * g * g = 1 := by rw [← g3_eq, mul_comm, g_mul_g3]

/-- The generator `g` is group-like: its comultiplication is `g ⊗ g`. -/
theorem comul_g : comul (R := ℂ) g = g ⊗ₜ[ℂ] g :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℂ) _).comul_eq_tmul_self

/-- The element `g2` is group-like: its comultiplication is `g2 ⊗ g2`. -/
theorem comul_g2 : comul (R := ℂ) g2 = g2 ⊗ₜ[ℂ] g2 :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℂ) _).comul_eq_tmul_self

/-- The element `g3` is group-like: its comultiplication is `g3 ⊗ g3`. -/
theorem comul_g3 : comul (R := ℂ) g3 = g3 ⊗ₜ[ℂ] g3 :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℂ) _).comul_eq_tmul_self

/-- The antipode of `ℂ[ℤ/4]` sends `g` to `g3`. -/
theorem antipode_g : antipode ℂ g = g3 := by
  rw [g, g3, MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single, MonoidAlgebra.of_apply]
  rfl

/-- The antipode of `ℂ[ℤ/4]` fixes `g2`. -/
theorem antipode_g2 : antipode ℂ g2 = g2 := by
  rw [g2, MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single]
  rfl

/-- The antipode of `ℂ[ℤ/4]` sends `g3` to `g`. -/
theorem antipode_g3 : antipode ℂ g3 = g := by
  rw [g, g3, MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single, MonoidAlgebra.of_apply]
  rfl

/-- `ℂ[ℤ/4]` is cocommutative. -/
theorem comm_comul (x : C4) : Algebra.TensorProduct.comm ℂ C4 C4 (comul x) = comul x := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    rw [(MonoidAlgebra.isGroupLikeElem_of (R := ℂ) m).comul_eq_tmul_self,
      Algebra.TensorProduct.comm_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- The antipode of `ℂ[ℤ/4]` is an involution. -/
theorem antipode_antipode (x : C4) : antipode ℂ (antipode ℂ x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of m => simp [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- Twice one half is one, in any algebra over `ℂ`. -/
theorem two_mul_half (A : Type) [Ring A] [Algebra ℂ A] : (2 : A) * algebraMap ℂ A 2⁻¹ = 1 := by
  rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
  norm_num

/-- The element `R = ½ ((1 + g²) ⊗ 1 + (1 - g²) ⊗ g)` of `ℂ[ℤ/4] ⊗ ℂ[ℤ/4]`.  It obeys the law of a
universal R-matrix in its second leg (`map_id_comul_rMatrix`) and breaks it in its first
(`map_chi_mul_chi_rMatrix_ne`), so it is not a universal R-matrix. -/
def rMatrix : C4 ⊗[ℂ] C4 :=
  (2⁻¹ : ℂ) • ((1 : C4) ⊗ₜ[ℂ] (1 : C4) + g2 ⊗ₜ[ℂ] (1 : C4) + (1 : C4) ⊗ₜ[ℂ] g - g2 ⊗ₜ[ℂ] g)

/-- The element `½ ((1 + g²) ⊗ 1 + (1 - g²) ⊗ g³)`, the inverse of `R`. -/
def rMatrixInv : C4 ⊗[ℂ] C4 :=
  (2⁻¹ : ℂ) • ((1 : C4) ⊗ₜ[ℂ] (1 : C4) + g2 ⊗ₜ[ℂ] (1 : C4) + (1 : C4) ⊗ₜ[ℂ] g3 - g2 ⊗ₜ[ℂ] g3)

/-- The element `v = ½ (1 + g - g² + g³)` of `ℂ[ℤ/4]`. -/
def ribbonElement : C4 := (2⁻¹ : ℂ) • (1 + g - g2 + g3)

/-- The element `rMatrix` is `½ (1 + a² + b - a² b)`, with `a = g ⊗ 1` and `b = 1 ⊗ g`. -/
theorem rMatrix_eq : rMatrix = algebraMap ℂ _ 2⁻¹ *
    (1 + g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) + (1 : C4) ⊗ₜ[ℂ] g -
      g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) * (1 : C4) ⊗ₜ[ℂ] g) := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, g_mul_g]
  exact Algebra.smul_def (2⁻¹ : ℂ) ((1 : C4) ⊗ₜ[ℂ] (1 : C4) + g2 ⊗ₜ[ℂ] (1 : C4) +
    (1 : C4) ⊗ₜ[ℂ] g - g2 ⊗ₜ[ℂ] g)

/-- The element `rMatrixInv` is `½ (1 + a² + b³ - a² b³)`, with `a = g ⊗ 1` and `b = 1 ⊗ g`. -/
theorem rMatrixInv_eq : rMatrixInv = algebraMap ℂ _ 2⁻¹ *
    (1 + g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) +
      (1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g -
      g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) *
        ((1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g)) := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, g_mul_g, g2_mul_g]
  exact Algebra.smul_def (2⁻¹ : ℂ) ((1 : C4) ⊗ₜ[ℂ] (1 : C4) + g2 ⊗ₜ[ℂ] (1 : C4) +
    (1 : C4) ⊗ₜ[ℂ] g3 - g2 ⊗ₜ[ℂ] g3)

/-- The element `ribbonElement` is `½ (1 + g - g² + g³)`, the powers written as products of `g`. -/
theorem ribbonElement_eq :
    ribbonElement = algebraMap ℂ C4 2⁻¹ * (1 + g - g * g + g * g * g) := by
  rw [← g3_eq, g_mul_g]
  exact Algebra.smul_def (2⁻¹ : ℂ) (1 + g - g2 + g3)

/-- The fourth power of `g ⊗ 1` is `1`. -/
theorem g_tmul_one_pow_four : g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) *
    g ⊗ₜ[ℂ] (1 : C4) = 1 := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, g_pow_four,
    Algebra.TensorProduct.one_def]

/-- The fourth power of `1 ⊗ g` is `1`. -/
theorem one_tmul_g_pow_four : (1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g *
    (1 : C4) ⊗ₜ[ℂ] g = 1 := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, g_pow_four,
    Algebra.TensorProduct.one_def]

/-- `R` is invertible. -/
theorem rMatrix_mul_rMatrixInv : rMatrix * rMatrixInv = 1 := by
  have hx := g_tmul_one_pow_four
  have hy := one_tmul_g_pow_four
  have hc := two_mul_half (C4 ⊗[ℂ] C4)
  rw [rMatrix_eq, rMatrixInv_eq]
  grind

/-- `v² = 1`. -/
theorem ribbonElement_mul_self : ribbonElement * ribbonElement = 1 := by
  have hg := g_pow_four
  have hc := two_mul_half C4
  rw [ribbonElement_eq]
  grind

/-- `S v = v`. -/
theorem antipode_ribbonElement : antipode ℂ ribbonElement = ribbonElement := by
  rw [ribbonElement, map_smul, map_add, map_sub, map_add, antipode_one, antipode_g, antipode_g2,
    antipode_g3]
  congr 1
  abel

/-- `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
theorem map_id_comul_rMatrix :
    Algebra.TensorProduct.map (AlgHom.id ℂ C4) (Bialgebra.comulAlgHom ℂ C4) rMatrix =
      Algebra.TensorProduct.map (AlgHom.id ℂ C4)
          (Algebra.TensorProduct.includeRight : C4 →ₐ[ℂ] C4 ⊗[ℂ] C4) rMatrix *
        Algebra.TensorProduct.map (AlgHom.id ℂ C4)
          (Algebra.TensorProduct.includeLeft : C4 →ₐ[ℂ] C4 ⊗[ℂ] C4) rMatrix := by
  have hx : g ⊗ₜ[ℂ] (1 : C4 ⊗[ℂ] C4) * g ⊗ₜ[ℂ] (1 : C4 ⊗[ℂ] C4) * g ⊗ₜ[ℂ] (1 : C4 ⊗[ℂ] C4) *
      g ⊗ₜ[ℂ] (1 : C4 ⊗[ℂ] C4) = 1 := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, g_pow_four,
      Algebra.TensorProduct.one_def]
  have hyz : (1 : C4) ⊗ₜ[ℂ] (g ⊗ₜ[ℂ] g) =
      (1 : C4) ⊗ₜ[ℂ] (g ⊗ₜ[ℂ] (1 : C4)) * (1 : C4) ⊗ₜ[ℂ] ((1 : C4) ⊗ₜ[ℂ] g) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hc := two_mul_half (C4 ⊗[ℂ] (C4 ⊗[ℂ] C4))
  simp only [rMatrix_eq, map_mul, map_add, map_sub, map_one, AlgHom.commutes,
    Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, comul_g,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.coe_id, id_eq, hyz]
  grind

/-- `Δ v · R₂₁ R = v ⊗ v`. -/
theorem comul_ribbonElement :
    comul (R := ℂ) ribbonElement * (Algebra.TensorProduct.comm ℂ C4 C4 rMatrix * rMatrix) =
      ribbonElement ⊗ₜ[ℂ] ribbonElement := by
  have hx := g_tmul_one_pow_four
  have hy := one_tmul_g_pow_four
  have hc := two_mul_half (C4 ⊗[ℂ] C4)
  have hΔ : comul (R := ℂ) ribbonElement = algebraMap ℂ _ 2⁻¹ *
      (1 + g ⊗ₜ[ℂ] (1 : C4) * (1 : C4) ⊗ₜ[ℂ] g -
        g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) * ((1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g) +
        g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) * g ⊗ₜ[ℂ] (1 : C4) *
          ((1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g * (1 : C4) ⊗ₜ[ℂ] g)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, g_mul_g, g2_mul_g]
    rw [ribbonElement, map_smul, map_add, map_sub, map_add, Bialgebra.comul_one, comul_g,
      comul_g2, comul_g3]
    exact Algebra.smul_def (2⁻¹ : ℂ) (1 + g ⊗ₜ[ℂ] g - g2 ⊗ₜ[ℂ] g2 + g3 ⊗ₜ[ℂ] g3)
  have hvv : ribbonElement ⊗ₜ[ℂ] ribbonElement =
      (Algebra.TensorProduct.includeLeft : C4 →ₐ[ℂ] C4 ⊗[ℂ] C4) ribbonElement *
        (Algebra.TensorProduct.includeRight : C4 →ₐ[ℂ] C4 ⊗[ℂ] C4) ribbonElement := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hΔ, hvv, ribbonElement_eq, rMatrix_eq]
  simp only [map_mul, map_add, map_sub, map_one, AlgHom.commutes, AlgEquiv.commutes,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]
  grind

/-- The Drinfeld element `u = Σ S(r') r` of `R` is `g³ v`. -/
theorem drinfeld_rMatrix :
    g3 * ribbonElement = LinearMap.mul' ℂ C4
      (TensorProduct.map (antipode ℂ) LinearMap.id (Algebra.TensorProduct.comm ℂ C4 C4 rMatrix)) := by
  rw [rMatrix, map_smul, map_sub, map_add, map_add, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.comm_tmul, map_smul, map_sub, map_add, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, map_smul, map_sub, map_add, map_add, LinearMap.mul'_apply,
    LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, antipode_one, antipode_g,
    LinearMap.id_apply, LinearMap.id_apply, mul_one, one_mul, mul_one, ribbonElement,
    mul_smul_comm, mul_add, mul_sub, mul_add, mul_one]
  congr 1
  have h1 : g3 * g = 1 := by rw [mul_comm, g_mul_g3]
  have h2 : g3 * g2 = g := by rw [g2_eq, ← mul_assoc, h1, one_mul]
  have h3 : g3 * g3 = g2 := by
    have hg := g_pow_four
    rw [g3_eq, g2_eq]
    grind
  rw [h1, h2, h3]
  abel

/-- `S² = Ad g³` on the commutative algebra `ℂ[ℤ/4]`. -/
theorem antipode_antipode_eq (x : C4) :
    antipode ℂ (antipode ℂ x) = g3 * x * antipode ℂ g3 := by
  rw [antipode_antipode, antipode_g3, mul_comm g3 x, mul_assoc, mul_comm g3 g, g_mul_g3, mul_one]

/-- The character `a ↦ i ^ a` of `ℤ/4`. -/
def chiHom : Multiplicative (ZMod 4) →* ℂ where
  toFun m := Complex.I ^ (Multiplicative.toAdd m).val
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ Complex.I_pow_four).symm

/-- The character `χ` of `ℂ[ℤ/4]` with `χ g = i`. -/
def chi : C4 →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ (Multiplicative (ZMod 4)) chiHom

/-- The character `chi` takes the value `i` at `g`. -/
theorem chi_g : chi g = Complex.I := by
  rw [chi, g, MonoidAlgebra.lift_of]
  show Complex.I ^ (1 : ZMod 4).val = Complex.I
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

/-- The character `chi` takes the value `-1` at `g2`. -/
theorem chi_g2 : chi g2 = -1 := by
  rw [chi, g2, MonoidAlgebra.lift_of]
  show Complex.I ^ (2 : ZMod 4).val = -1
  rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]

/-- `(Δ ⊗ id) R ≠ R₁₃ R₂₃`, seen at the character `χ`: `((χ χ) ⊗ id) R = 1` and
`((χ ⊗ id) R)² = g²`. -/
theorem map_chi_mul_chi_rMatrix_ne :
    Algebra.TensorProduct.map ((Algebra.TensorProduct.lift chi chi fun _ _ => Commute.all _ _).comp
      (Bialgebra.comulAlgHom ℂ C4)) (AlgHom.id ℂ C4) rMatrix ≠
    Algebra.TensorProduct.map chi (AlgHom.id ℂ C4) rMatrix *
      Algebra.TensorProduct.map chi (AlgHom.id ℂ C4) rMatrix := by
  intro h
  have h1 := congrArg (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) chi fun _ _ => Commute.all _ _) h
  simp only [rMatrix, map_smul, map_add, map_sub, map_mul, Algebra.TensorProduct.map_tmul,
    AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_g2, Algebra.TensorProduct.lift_tmul,
    chi_g, chi_g2, map_one, AlgHom.id_apply] at h1
  norm_num [Complex.ext_iff] at h1

end HopfAlgebra.CyclicFour
