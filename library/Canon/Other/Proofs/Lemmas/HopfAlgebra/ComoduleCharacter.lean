import Canon.Other.Proofs.HopfAlgebra.Comodule.Degree
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Characters of comodules

The character of a finite-dimensional comodule over a bialgebra `H` is the trace of its coaction,
an element of `H`. It only depends on the isomorphism class, is additive on biproducts and
multiplicative on tensor products.

## Main definitions

* `Canon.FDComodule.character V`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

namespace Canon.FDComodule

universe v u

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- A diagonal coefficient of the coaction in a basis. -/
def diagonalCoefficient {V : FDComodule k H} {ι : Type*} (b : Module.Basis ι k V) (i : ι) : H :=
  TensorProduct.lid k H ((b.coord i).rTensor H (V.coact (b i)))

/-- The character of a comodule: the trace of the coaction. -/
def character (V : FDComodule k H) : H :=
  ∑ i, diagonalCoefficient (Module.finBasis k V) i

/-- A functional takes the sum of the diagonal coefficients to the trace of its action. -/
theorem apply_sum_diagonalCoefficient {V : FDComodule k H} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k V) (f : H →ₗ[k] k) :
    f (∑ i, diagonalCoefficient b i) = LinearMap.trace k V (act f V) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k b, map_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply, diagonalCoefficient,
    act, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction V.coact (b i) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v h => simp [mul_comm]

/-- The trace of the action of a functional is its value at the character. -/
theorem apply_character (V : FDComodule k H) (f : H →ₗ[k] k) :
    f (character V) = LinearMap.trace k V (act f V) :=
  apply_sum_diagonalCoefficient _ f

/-- An element whose value under every functional is the trace is the character. -/
theorem eq_character_of_forall {V : FDComodule k H} {x : H}
    (h : ∀ f : H →ₗ[k] k, f x = LinearMap.trace k V (act f V)) : x = character V :=
  sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => by
    rw [map_sub, h, apply_character, sub_self]

/-- The character does not depend on the basis. -/
theorem character_eq {V : FDComodule k H} {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    character V = ∑ i, diagonalCoefficient b i :=
  (eq_character_of_forall (apply_sum_diagonalCoefficient b)).symm

/-- Isomorphic comodules have the same character. -/
theorem character_congr {V W : FDComodule k H} (e : V ≅ W) : character V = character W := by
  refine (eq_character_of_forall fun f => ?_).symm
  rw [apply_character]
  have h₁ : e.inv.hom ∘ₗ (act f W ∘ₗ e.hom.hom) = act f V := by
    rw [← act_natural, ← LinearMap.comp_assoc, ← comp_hom, e.hom_inv_id, id_hom,
      LinearMap.id_comp]
  have h₂ : (act f W ∘ₗ e.hom.hom) ∘ₗ e.inv.hom = act f W := by
    rw [LinearMap.comp_assoc, ← comp_hom, e.inv_hom_id, id_hom, LinearMap.comp_id]
  rw [← h₁]
  conv_lhs => rw [← h₂]
  exact LinearMap.trace_comp_comm' _ _

/-- Forgetting the coaction commutes with sums of maps. -/
theorem sum_hom {V W : FDComodule k H} {ι : Type*} (s : Finset ι) (f : ι → (V ⟶ W)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (homLinearMap V W) f s

/-- The character is additive on biproducts. -/
theorem character_biproduct {J : Type} [Fintype J] (F : J → FDComodule k H) [HasBiproduct F] :
    character (⨁ F) = ∑ j, character (F j) := by
  classical
  refine (eq_character_of_forall fun f => ?_).symm
  simp only [map_sum, apply_character]
  have hid : ∑ j, (biproduct.ι F j).hom ∘ₗ (biproduct.π F j).hom = LinearMap.id := by
    rw [← id_hom (⨁ F), ← biproduct.total, sum_hom]
    simp [comp_hom]
  have h : act f (⨁ F) =
      ∑ j, (biproduct.ι F j).hom ∘ₗ (act f (F j) ∘ₗ (biproduct.π F j).hom) := by
    simp only [← LinearMap.comp_assoc, act_natural]
    conv_lhs => rw [← LinearMap.comp_id (act f (⨁ F)), ← hid]
    ext x
    simp
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, ← comp_hom, biproduct.ι_π_self, id_hom,
    LinearMap.comp_id]

/-- The character is multiplicative. -/
theorem character_tensor (V W : FDComodule k H) :
    character (tensor V W) = character V * character W := by
  classical
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  rw [character_eq (V := tensor V W) (bV.tensorProduct bW), character_eq bV, character_eq bW,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have key : ∀ (x : V ⊗[k] H) (y : W ⊗[k] H),
      TensorProduct.lid k H (((bV.tensorProduct bW).coord (i, j)).rTensor H
          (combine V W H (x ⊗ₜ[k] y))) =
        TensorProduct.lid k H ((bV.coord i).rTensor H x) *
          TensorProduct.lid k H ((bW.coord j).rTensor H y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_mul]
    | tmul v a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd, mul_add]
      | tmul w b => simp [combine_tmul, smul_smul, mul_comm]
  have e : (bV.tensorProduct bW) (i, j) = bV i ⊗ₜ[k] bW j := Module.Basis.tensorProduct_apply ..
  show TensorProduct.lid k H (((bV.tensorProduct bW).coord (i, j)).rTensor H
    (combine V W H (TensorProduct.map V.coact W.coact ((bV.tensorProduct bW) (i, j))))) = _
  rw [e, TensorProduct.map_tmul, key]
  rfl

end Canon.FDComodule

end
