import Canon.Algebra.Vertex.FieldTheory.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Complex.Basic

/-!
# Constant fields

Fields with a single mode, and the vertex algebra of the functions on a set, whose fields
`Y(a, z) = a` are constant, with its evaluations.
-/

open VertexOperator

noncomputable section

universe w

namespace CFT.ConstantField

/-- A single mode is bounded below. -/
theorem bddBelow_modeField {N : Type w} [AddCommGroup N] [Module ℂ N] (k : ℤ)
    (g : Module.End ℂ N) (x : N) :
    BddBelow (Function.support fun y : ℤ => (if y = -k - 1 then g else 0) x) :=
  ⟨-k - 1, fun y hy => by
    by_contra hy'
    exact hy (show (if y = -k - 1 then g else 0) x = 0 by rw [if_neg (by omega)]; rfl)⟩

/-- The field with the one mode `g`, at the index `k`. -/
def modeField {N : Type w} [AddCommGroup N] [Module ℂ N] (k : ℤ) :
    Module.End ℂ N →ₗ[ℂ] VertexOperator ℂ N where
  toFun g := VertexOperator.of_coeff (fun y => if y = -k - 1 then g else 0)
    (bddBelow_modeField k g)
  map_add' g g' := by
    refine HVertexOperator.coeff_inj ?_
    rw [map_add]
    simp only [VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff]
    funext y
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r g := by
    refine HVertexOperator.coeff_inj ?_
    rw [map_smul]
    simp only [VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff]
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The modes of `modeField k g`. -/
theorem ncoeff_modeField {N : Type w} [AddCommGroup N] [Module ℂ N] (k n : ℤ)
    (g : Module.End ℂ N) : (modeField k g)[[n]] = if n = k then g else 0 := by
  show (VertexOperator.of_coeff _ (bddBelow_modeField k g))[[n]] = _
  rw [VertexOperator.ncoeff_of_coeff]
  exact if_congr (by omega) rfl rfl

variable {κ : Type}

/-- The fields `Y(a, z) = a` of the algebra `κ → ℂ`. -/
def piField (κ : Type) : (κ → ℂ) →ₗ[ℂ] VertexOperator ℂ (κ → ℂ) :=
  modeField (-1) ∘ₗ LinearMap.mul ℂ (κ → ℂ)

/-- The representation of `κ → ℂ` on `ℂ` by evaluation at `i`. -/
def evalField (i : κ) : (κ → ℂ) →ₗ[ℂ] VertexOperator ℂ ℂ :=
  modeField (-1) ∘ₗ LinearMap.mul ℂ ℂ ∘ₗ LinearMap.proj i

theorem ncoeff_piField_apply (a : κ → ℂ) (n : ℤ) (v : κ → ℂ) :
    ((piField κ a)[[n]]) v = if n = -1 then a * v else 0 := by
  rw [piField, LinearMap.comp_apply, ncoeff_modeField]
  split_ifs <;> rfl

theorem ncoeff_evalField_apply (i : κ) (a : κ → ℂ) (n : ℤ) (v : ℂ) :
    ((evalField i a)[[n]]) v = if n = -1 then a i * v else 0 := by
  rw [evalField, LinearMap.comp_apply, ncoeff_modeField]
  split_ifs <;> rfl

/-- The vertex algebra of functions on `κ`. -/
def piAlgebra (κ : Type) : VertexAlgebra ℂ (κ → ℂ) where
  vacuum := 1
  translation := 0
  Y := piField κ
  Y_vacuum n := by
    refine LinearMap.ext fun v => ?_
    rw [ncoeff_piField_apply, one_mul]
    split_ifs <;> rfl
  ncoeff_vacuum a n hn := by rw [ncoeff_piField_apply, if_neg (by omega)]
  ncoeff_neg_one_vacuum a := by rw [ncoeff_piField_apply, if_pos rfl, mul_one]
  translation_vacuum := rfl
  lie_translation a n := by
    refine LinearMap.ext fun v => ?_
    simp only [LieRing.of_associative_ring_bracket, zero_mul, mul_zero, sub_self,
      LinearMap.zero_apply, LinearMap.smul_apply, ncoeff_piField_apply]
    split_ifs with h
    · simp [show n = 0 by omega]
    · simp
  locality a b := ⟨0, fun m n => by
    refine LinearMap.ext fun v => ?_
    simp [LieRing.of_associative_ring_bracket, ncoeff_piField_apply]
    split_ifs <;> simp [mul_left_comm]⟩

end CFT.ConstantField

end
