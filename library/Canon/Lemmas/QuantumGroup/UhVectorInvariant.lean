/-
The universal invariant of the arcs with one curl for the h-adic quantum group of rank one, in
the vector representation.
-/
import Canon.Lemmas.QuantumGroup.UhVectorContract
import Canon.Lemmas.Hadic.UniversalInvariantCurl

/-!
# The arcs with one curl in the vector representation

For the `h`-adic quantum group `QuantumGroup.UhB k C t` of rank one, this file evaluates the
matrix coefficients of the vector representation `ρ`, as linear forms, on the universal
invariant, as a product of beads, of the two arcs with one curl, for the antipode or the
identity as the map `S`, a two-tensor `R` with image `diag (u, u⁻¹, u⁻¹, u) (1 + c • F ⊗ E)` in
the tensor square of `ρ`, and an element `g` with diagonal image.  Here `u = e^{t h d / 2}`.
The values tell the universal invariant of `U_h(𝔰𝔩₂)` from its variants with another balanced
element, without the antipode, or with another two-tensor.

## Main results

* `Hadic.completedPowerForm_tprod_fin_one`: a linear form on the completed tensor power of
  order one.
* `Hadic.completedTensorForm_entry_tensorRep`: the tensor product of two matrix coefficients is
  a matrix coefficient of the tensor product of two representations.
* `QuantumGroup.UhB.completedPowerForm_universalInvariant_kink`: the arc with a positive curl,
  `∑ S(α) g⁻¹ S(β)`.
* `QuantumGroup.UhB.completedPowerForm_universalInvariant_curl`: the arc with a curl through a
  minimum, `∑ S(α) g β`.
* `QuantumGroup.UhB.completedPowerForm_universalInvariant_curl_id`: the same arc without the
  antipode, `∑ α g β`.
* `QuantumGroup.UhB.coeff_one_q_half`, `QuantumGroup.UhB.coeff_one_q_half_mul_inv_sq`: the
  linear coefficients of `u` and of `u u⁻² = u⁻¹`.
-/

open PowerSeries TensorProduct Diagram.Sliced BottomWord
open scoped Kronecker

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- In order one, the form of a linear form `f` sends the image of `x` to `f x`. -/
theorem completedPowerForm_tprod_fin_one (f : A →ₗ[k⟦X⟧] k⟦X⟧) (x : A) :
    completedPowerForm k (fun _ : Fin 1 => f)
      (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => x)) = f x := by
  rw [completedPowerForm, completionLinearLift_toCompletion, PiTensorProduct.lift.tprod]
  simp

section TensorRep

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] {m n : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The tensor product of two matrix coefficients, as a linear form on the completed tensor
product, is a matrix coefficient of the tensor product of the two representations. -/
theorem completedTensorForm_entry_tensorRep (ρ : A →ₐ[k⟦X⟧] Matrix m m k⟦X⟧)
    (σ : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (a a' : m) (b b' : n) (z : completedTensor k A B) :
    completedTensorForm k (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a a' ∘ₗ ρ.toLinearMap)
        (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ b b' ∘ₗ σ.toLinearMap) z =
      tensorRep k ρ σ z (a, b) (a', b') := by
  have h : completedTensorForm k (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a a' ∘ₗ ρ.toLinearMap)
        (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ b b' ∘ₗ σ.toLinearMap) =
      Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (a, b) (a', b') ∘ₗ (tensorRep k ρ σ).toLinearMap :=
    completedTensor_linearMap_ext k fun x y => by
      rw [completedTensorForm_tmul]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply]
      rw [tensorRep_tmul, Matrix.kroneckerMap_apply]
  exact LinearMap.congr_fun h z

end TensorRep

/-- The entry at the place of `E ⊗ F` of a matrix of the form of that of the clasp element. -/
theorem clasp_matrix_apply_swap {R : Type*} [CommRing R] (a b c d e f : R) :
    (a • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          b • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          c • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          d • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          e • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          f • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) (0, 1) (1, 0) = f := by
  simp

end Hadic

namespace QuantumGroup

namespace UhB

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Subsingleton I]
  {C : CartanDatum I} {t : k⟦X⟧}

/-- The linear coefficient of `u = e^{t h d / 2}` is `d / 2` times the constant coefficient of
`t`. -/
theorem coeff_one_q_half (t : k⟦X⟧) (d : ℕ) :
    coeff 1 ((q k (t * PowerSeries.C (algebraMap ℚ k (d / 2))) : k⟦X⟧ˣ) : k⟦X⟧) =
      constantCoeff t * algebraMap ℚ k (d / 2) := by
  rw [q_coeff_one, map_mul, constantCoeff_C]

/-- The linear coefficient of `u u⁻² = u⁻¹`, for `u = e^{t h d / 2}`, is `-d / 2` times the
constant coefficient of `t`. -/
theorem coeff_one_q_half_mul_inv_sq (t : k⟦X⟧) (d : ℕ) :
    coeff 1 (((q k (t * PowerSeries.C (algebraMap ℚ k (d / 2))) : k⟦X⟧ˣ) : k⟦X⟧) *
        (((q k (t * PowerSeries.C (algebraMap ℚ k (d / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2) =
      -(constantCoeff t * algebraMap ℚ k (d / 2)) := by
  rw [pow_two, ← mul_assoc, Units.mul_inv, one_mul, ← q_neg_eq, q_coeff_one, map_neg, map_mul,
    constantCoeff_C]

/-- The matrix coefficients of the vector representation on the universal invariant of the arc
with a positive curl, `∑ S(α) g⁻¹ S(β)`: for a two-tensor `R = ∑ α ⊗ β` with image
`diag (u, u⁻¹, u⁻¹, u) (1 + c • F ⊗ E)` and `g⁻¹` with image `diag (a, b)`, they are the entries
of `diag (u a, u b + u⁻¹ c a)`. -/
theorem completedPowerForm_universalInvariant_kink (i : I) (g : UhB k C t)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) {c a b : k⟦X⟧}
    (hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) R =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))))
    (hg : rankOneRep k C t (Ring.inverse g) = !![a, 0; 0, b]) (p r : Fin 2) :
    Hadic.completedPowerForm k
        (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ p r ∘ₗ
          (rankOneRep k C t).toLinearMap)
        (Hadic.beadProduct k (antipode k C t) R g 1
      (bottomBeads kink 1)) =
      (!![((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) * a, 0; 0,
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) * b +
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * c * a] :
        Matrix (Fin 2) (Fin 2) k⟦X⟧) p r := by
  rw [Hadic.universalInvariant_kink_eq, Hadic.completedPowerForm_tprod_fin_one,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply,
    rankOneRep_contract_antipode_antipode i _ R hR hg]

/-- The matrix coefficients of the vector representation on the universal invariant of the arc
with a curl through a minimum, `∑ S(α) g β`: for a two-tensor `R = ∑ α ⊗ β` with image
`diag (u, u⁻¹, u⁻¹, u) (1 + c • F ⊗ E)` and `g` with image `diag (a, b)`, they are the entries of
`diag (u⁻¹ a, u⁻¹ b - u⁻¹ c u² a)`. -/
theorem completedPowerForm_universalInvariant_curl (i : I) (g : UhB k C t)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) {c a b : k⟦X⟧}
    (hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) R =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))))
    (hg : rankOneRep k C t g = !![a, 0; 0, b]) (p r : Fin 2) :
    Hadic.completedPowerForm k
        (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ p r ∘ₗ
          (rankOneRep k C t).toLinearMap)
        (Hadic.beadProduct k (antipode k C t) R g 1
      (bottomBeads curl 1)) =
      (!![(((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * a, 0; 0,
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * b -
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * c *
            ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 * a] :
        Matrix (Fin 2) (Fin 2) k⟦X⟧) p r := by
  rw [Hadic.universalInvariant_curl_eq, Hadic.completedPowerForm_tprod_fin_one,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply,
    Hadic.ribbonFormula, rankOneRep_contract_antipode_id i _ R hR hg]

/-- The matrix coefficients of the vector representation on the universal invariant of the arc
with a curl through a minimum computed without the antipode, `∑ α g β`: for a two-tensor
`R = ∑ α ⊗ β` with image `diag (x, y, y, x) (1 + c • F ⊗ E)` and `g` with image `diag (a, b)`,
they are the entries of `diag (x a, x b + y c a)`. -/
theorem completedPowerForm_universalInvariant_curl_id (g : UhB k C t)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) {x y c a b : k⟦X⟧}
    (hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) R =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))))
    (hg : rankOneRep k C t g = !![a, 0; 0, b]) (p r : Fin 2) :
    Hadic.completedPowerForm k
        (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ p r ∘ₗ
          (rankOneRep k C t).toLinearMap)
        (Hadic.beadProduct k LinearMap.id R g 1
      (bottomBeads curl 1)) =
      (!![x * a, 0; 0, x * b + y * c * a] : Matrix (Fin 2) (Fin 2) k⟦X⟧) p r := by
  rw [Hadic.universalInvariant_curl_eq, Hadic.completedPowerForm_tprod_fin_one,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply,
    Hadic.ribbonFormula, rankOneRep_contract_id_id _ R hR hg]

end UhB

end QuantumGroup
