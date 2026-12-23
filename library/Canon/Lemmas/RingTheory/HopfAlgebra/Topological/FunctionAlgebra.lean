import Canon.Lemmas.Hopf.FunctionGroup
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Functions on a finite group: the antipode and the coordinates of the tensor square

For a commutative ring `R` and a finite group `G`, the Hopf algebra `G → R` of functions on `G`
(`Hadic.FunctionMonoid.hopfAlgebra`) has coproduct `Δ f = ∑ f (x y) δ_x ⊗ δ_y`; it is not
cocommutative when `G` is not commutative. This file proves that its antipode is bijective and
reads the coefficient of `δ_u ⊗ δ_w` in an element of the second tensor power of `G → R`
(`Hadic.FunctionMonoid.tprodCoord`): the coefficient of `∑ f (x y) δ_x ⊗ δ_y`, the sum over `x`
and `y` or over the pairs `Fin 2 → G`, is `f (u w)`, that of the sum with the two factors
exchanged is `f (w u)`.
-/

open scoped TensorProduct

namespace Hadic.FunctionMonoid

variable (R : Type*) [CommRing R] (G : Type*)

/-- The antipode of the functions on a group, `f ↦ (x ↦ f x⁻¹)`, is bijective: it is an
involution. -/
theorem antipode_bijective [Group G] : Function.Bijective (antipode R G) :=
  Function.Involutive.bijective fun f => funext fun x => by
    rw [antipode_apply, antipode_apply, inv_inv]

/-- The coefficient of `δ_u ⊗ δ_w` in an element of the second tensor power of `G → R`: the
linear map with `a ⊗ b ↦ a u * b w`. -/
noncomputable def tprodCoord (u w : G) : (⨂[R]^2 (G → R)) →ₗ[R] R :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin R 2 R).compLinearMap
    fun i => (LinearMap.proj (![u, w] i) : (G → R) →ₗ[R] R))

variable {R G}

/-- The coefficient of `δ_u ⊗ δ_w` in `a ⊗ b` is `a u * b w`. -/
theorem tprodCoord_tprod (u w : G) (a b : G → R) :
    tprodCoord R G u w (PiTensorProduct.tprod R ![a, b]) = a u * b w := by
  rw [tprodCoord, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  simp [List.ofFn_succ]

variable [Fintype G] [DecidableEq G] [Mul G]

/-- The coefficient of `δ_u ⊗ δ_w` in `∑ f (x y) δ_x ⊗ δ_y` is `f (u w)`. -/
theorem tprodCoord_sum (f : G → R) (u w : G) :
    tprodCoord R G u w (∑ x : G, ∑ y : G, f (x * y) •
      PiTensorProduct.tprod R ![(Pi.single x 1 : G → R), Pi.single y 1]) = f (u * w) := by
  simp only [map_sum, map_smul, tprodCoord_tprod, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single w]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · simp

/-- The coefficient of `δ_u ⊗ δ_w` in `∑ f (x y) δ_y ⊗ δ_x`, the two factors exchanged, is
`f (w u)`. -/
theorem tprodCoord_sum_flip (f : G → R) (u w : G) :
    tprodCoord R G u w (∑ x : G, ∑ y : G, f (x * y) •
      PiTensorProduct.tprod R ![(Pi.single y 1 : G → R), Pi.single x 1]) = f (w * u) := by
  simp only [map_sum, map_smul, tprodCoord_tprod, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w, Finset.sum_eq_single u]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · simp

/-- The coefficient of `δ_u ⊗ δ_w` in `∑ f (x₁ x₂) δ_{x₁} ⊗ δ_{x₂}`, the sum over the pairs
`x : Fin 2 → G`, is `f (u w)`. -/
theorem tprodCoord_sum_fin {G : Type*} [Fintype G] [DecidableEq G] [Monoid G] (f : G → R)
    (u w : G) :
    tprodCoord R G u w (∑ x : Fin 2 → G, f (List.ofFn x).prod •
      PiTensorProduct.tprod R fun i => (Pi.single (x i) 1 : G → R)) = f (u * w) := by
  rw [← tprodCoord_sum f u w, ← (finTwoArrowEquiv G).symm.sum_comp, Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  have h₁ : (List.ofFn ((finTwoArrowEquiv G).symm (x, y))).prod = x * y := by
    simp [List.ofFn_succ]
  have h₂ : (fun i => (Pi.single ((finTwoArrowEquiv G).symm (x, y) i) 1 : G → R)) =
      ![Pi.single x 1, Pi.single y 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h₁, h₂]

end Hadic.FunctionMonoid
