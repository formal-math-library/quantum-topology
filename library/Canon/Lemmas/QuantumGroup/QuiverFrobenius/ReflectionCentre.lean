/-
The central matrix of the reflection equation algebra and its universal property.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionPurity
import Canon.Lemmas.Algebra.QOscillatorChebyshev

/-!
# The matrix `C` of `ℓ`-th powers

The matrix `C` over the reflection equation algebra is defined by
`(z A)_j ^ ℓ = ∑ z_i ^ ℓ C_ij` in the model.  The same identity holds in every algebra for a plane
crossed with a reflection matrix by either sign.

* `QuantumGroup.QuiverFrobenius.reflectionCoeff`: the matrix `C`.
* `QuantumGroup.QuiverFrobenius.row_mul_pow`: its universal property.
* `QuantumGroup.QuiverFrobenius.IsCross.isPlane_mul`: `z A` is a plane.
* `QuantumGroup.QuiverFrobenius.IsPlane.mul_pow_of_exch`: `(z T')_j ^ ℓ = ∑ z_i ^ ℓ T'_ij ^ ℓ`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

variable (q N ℓ) in
/-- The matrix `C` with `(z A)_j ^ ℓ = ∑ z_i ^ ℓ C_ij`. -/
def reflectionCoeff : Matrix (Fin N) (Fin N) (ReflectionAlgebra q N) :=
  Matrix.of fun i j => planeTensorEquiv q N (ReflectionAlgebra q N)
    ((modelRow (q := q) false (reflGen q N) 0 j ^ ℓ) (1 ⊗ₜ 1)) (Pi.single i ℓ)

/-- The value of `w_j ^ ℓ` at `1 ⊗ 1`. -/
theorem modelRow_pow_eq (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (j : Fin N) :
    (modelRow (q := q) false (reflGen q N) 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] reflectionCoeff q N ℓ i j := by
  obtain ⟨c, hc⟩ := exists_modelRow_pow_eq hq hℓ hℓ1 (isReflection_reflGen q).1 j
  suffices ∀ i, reflectionCoeff q N ℓ i j = c i by simpa only [this] using hc
  intro i
  rw [reflectionCoeff, Matrix.of_apply, hc]
  simp only [map_sum, planeTensorEquiv_gen_pow, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i (fun m _ hm => ?_) (by simp), Finsupp.single_eq_same]
  refine Finsupp.single_eq_of_ne fun h => hm ?_
  by_contra hne
  have := congrFun h i
  simp [Pi.single_eq_of_ne (Ne.symm hne)] at this
  omega

section Universal

variable {z : Matrix (Fin 1) (Fin N) B}

/-- Multiplication `plane ⊗ algebra → B`. -/
def spanMap (hz : IsPlane q z) (f : ReflectionAlgebra q N →ₐ[k] B) :
    PlaneAlgebra q N ⊗[k] ReflectionAlgebra q N →ₗ[k] B :=
  TensorProduct.lift ((LinearMap.mul k B).compl₁₂ (planeLift z hz).toLinearMap f.toLinearMap)

/-- The spanning map on elementary tensors is the product of the two images. -/
theorem spanMap_tmul (hz : IsPlane q z) (f : ReflectionAlgebra q N →ₐ[k] B)
    (p : PlaneAlgebra q N) (r : ReflectionAlgebra q N) :
    spanMap hz f (p ⊗ₜ r) = planeLift z hz p * f r := rfl

/-- The spanning map is linear in the plane. -/
theorem spanMap_modelGen (hz : IsPlane q z) (f : ReflectionAlgebra q N →ₐ[k] B) (l : Fin N)
    (y : PlaneAlgebra q N ⊗[k] ReflectionAlgebra q N) :
    spanMap hz f (modelGen q N _ 0 l y) = z 0 l * spanMap hz f y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | tmul p r =>
    rw [modelGen_tmul, spanMap_tmul, spanMap_tmul, map_mul, planeLift_gen, mul_assoc]

/-- The spanning map carries the model matrix to left multiplication. -/
theorem spanMap_modelMat (hz : IsPlane q z) (f : ReflectionAlgebra q N →ₐ[k] B) {σ : Bool}
    (hc : IsCross q σ z ((reflGen q N).map f)) (a c : Fin N)
    (y : PlaneAlgebra q N ⊗[k] ReflectionAlgebra q N) :
    spanMap hz f (modelMat (q := q) σ (reflGen q N) a c y) =
      f (reflGen q N a c) * spanMap hz f y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | tmul p r =>
    revert a c
    refine plane_induction (p :=
      { carrier := {p | ∀ a c, spanMap hz f (modelMat (q := q) σ (reflGen q N) a c (p ⊗ₜ r)) =
          f (reflGen q N a c) * spanMap hz f (p ⊗ₜ r)}
        zero_mem' := fun a c => by simp
        add_mem' := fun {u v} hu hv a c => by
          simp only [add_tmul, map_add, mul_add, hu a c, hv a c]
        smul_mem' := fun t u hu a c => by
          simp only [← smul_tmul', map_smul, hu a c, mul_smul_comm] }) ?_ (fun l g hg => ?_) p
    · intro a c
      simp only [modelMat_one_tmul, spanMap_tmul, map_one, one_mul, map_mul]
    · intro a c
      have e := LinearMap.congr_fun ((isCross_model σ (reflGen q N)).apply a c l) (g ⊗ₜ r)
      simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        modelGen_tmul] at e
      rw [e, ← modelGen_tmul, spanMap_modelGen, ← mul_assoc]
      have hg' : ∀ b e, spanMap hz f (modelMat (q := q) σ (reflGen q N) b e (g ⊗ₜ r)) =
          f (reflGen q N b e) * spanMap hz f (g ⊗ₜ r) := hg
      simp only [map_sum, map_smul, spanMap_modelGen, hg']
      have e' := hc.apply a c l
      simp only [Matrix.map_apply] at e'
      simp only [e', Finset.sum_mul, smul_mul_assoc, mul_assoc]

/-- **The universal property of `C`**: `(z A)_j ^ ℓ = ∑ z_i ^ ℓ C_ij` for a plane crossed with a
reflection matrix by either sign. -/
theorem row_mul_pow (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hz : IsPlane q z) (f : ReflectionAlgebra q N →ₐ[k] B) {σ : Bool}
    (hc : IsCross q σ z ((reflGen q N).map f)) (j : Fin N) :
    (z * (reflGen q N).map f) 0 j ^ ℓ = ∑ i, z 0 i ^ ℓ * f (reflectionCoeff q N ℓ i j) := by
  have key : ∀ n, ∀ y, spanMap hz f ((modelRow (q := q) σ (reflGen q N) 0 j ^ n) y) =
      (z * (reflGen q N).map f) 0 j ^ n * spanMap hz f y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc, ← ih y, modelRow,
        Matrix.mul_apply, LinearMap.sum_apply, map_sum, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Module.End.mul_apply, spanMap_modelGen, spanMap_modelMat hz f hc, Matrix.map_apply,
        mul_assoc]
  have e : (modelRow (q := q) σ (reflGen q N) 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] reflectionCoeff q N ℓ i j := by
    cases σ
    · exact modelRow_pow_eq hq hℓ hℓ1 j
    · rw [← modelRow_pow_sign hq]
      exact modelRow_pow_eq hq hℓ hℓ1 j
  have h := key ℓ (1 ⊗ₜ 1)
  rw [e, map_sum, spanMap_tmul, map_one, map_one, mul_one, mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by rw [spanMap_tmul, map_pow, planeLift_gen]

/-- The swapped reflection equation. -/
theorem IsReflection.swap {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A) :
    rMat q N * legTwo N A * rMat21 q N * legOne A N =
      legOne A N * rMat q N * legTwo N A * rMat21 q N := by
  have e := congrArg (fun X => X.submatrix Prod.swap Prod.swap) hA
  simp only [← Equiv.coe_prodComm, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _] at e
  simpa only [Equiv.coe_prodComm, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
    Matrix.submatrix_submatrix, Prod.swap_swap_eq, Matrix.submatrix_id_id] using e

/-- `w = z A` is again a plane. -/
theorem IsCross.isPlane_mul {A : Matrix (Fin N) (Fin N) B} (hz : IsPlane q z)
    (hA : IsReflection q A) (hc : IsCross q false z A) : IsPlane q (z * A) := by
  have e₁ := congrArg (fun X => X.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) hc
  simp only [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _, Equiv.coe_prodComm,
    kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] at e₁
  have e : legTwo 1 A * legOne z N =
      legOne z N * (rMat q N : Matrix _ _ B) * legTwo N A * (rMat21 q N : Matrix _ _ B) := e₁
  rw [isPlane_iff_exchange] at hz ⊢
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  have hz' : ∀ (Y : Matrix (Fin N × Fin N) (Fin N × Fin N) B),
      (rMat q 1 : Matrix _ _ B) * (legTwo 1 z * (legOne z N * Y)) =
        legOne z 1 * (legTwo N z * ((rMat21 q N : Matrix _ _ B) * Y)) := fun Y => by
    have := congrArg (· * Y) hz
    simpa only [Matrix.mul_assoc] using this
  have hc' : ∀ (Y : Matrix (Fin N × Fin N) (Fin N × Fin N) B),
      legOne A 1 * (legTwo N z * Y) = legTwo N z * ((rMat21 q N : Matrix _ _ B) *
        (legOne A N * ((rMat q N : Matrix _ _ B) * Y))) := fun Y => by
    have := congrArg (· * Y) hc
    simp only [crossR, Matrix.mul_assoc] at this
    exact this
  rw [reassoc e]
  simp only [Matrix.mul_assoc]
  rw [hz', hc', ← Matrix.mul_assoc (rMat q N), ← Matrix.mul_assoc (rMat q N * legTwo N A),
    hA.swap]
  simp only [Matrix.mul_assoc]

/-- A sum of `q²`-commuting elements to the power `ℓ`. -/
theorem sum_pow_of_qcomm (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) {u : Fin N → B}
    (hu : ∀ i n, i < n → u i * u n = ((q : k) ^ 2) • (u n * u i)) (s : Finset (Fin N)) :
    (∑ i ∈ s, u i) ^ ℓ = ∑ i ∈ s, u i ^ ℓ := by
  induction s using Finset.induction_on_min with
  | empty => simp [zero_pow hℓ.pos.ne']
  | insert a s has ih =>
    have ha : a ∉ s := fun h => (has a h).false
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, add_comm,
      QOscillator.add_pow_of_isPrimitiveRoot (p := (q : k) ^ 2) ?_
        (hq.pow_of_coprime 2 hℓ.coprime_two_left) hℓ.pos, add_comm]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n hn => hu a n (has n hn)

/-- `(z T')_j ^ ℓ = ∑ z_i ^ ℓ T'_ij ^ ℓ` for an exchanged matrix with commuting entries. -/
theorem IsPlane.mul_pow_of_exch (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hz : IsPlane q z)
    {T T' : Matrix (Fin N) (Fin N) B} (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T')
    (hzT : ∀ i j a b, Commute (z i j) (T' a b)) (j : Fin N) :
    (z * T') 0 j ^ ℓ = ∑ i, z 0 i ^ ℓ * T' i j ^ ℓ := by
  rw [Matrix.mul_apply, sum_pow_of_qcomm hq hℓ (fun i n hin => ?_)]
  · exact Finset.sum_congr rfl fun i _ => (hzT _ _ _ _).mul_pow _
  have e := congrFun (congrFun hT.inv (i, n)) (j, j)
  rw [mul_rMat_diagonal, legTwo_mul_legOne_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_prod_type] at e
  simp only [legOne_mul_legTwo_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
    smul_one_mul] at e
  rw [← Fintype.sum_prod_type' (f := fun a b => glRMatrix q N (i, n) (a, b) • (T' a j * T' b j)),
    sum_glRMatrix_mul q (i, n) fun y => T' y.1 j * T' y.2 j] at e
  simp only [glRDiag, glROff, if_neg hin.ne, if_neg hin.not_gt, one_smul, zero_smul, add_zero]
    at e
  calc z 0 i * T' i j * (z 0 n * T' n j) = z 0 i * z 0 n * (T' i j * T' n j) := by
        rw [mul_assoc, ← mul_assoc (T' i j), ← (hzT 0 n i j).eq]; simp only [mul_assoc]
    _ = ((q : k) ^ 2) • (z 0 n * z 0 i * (T' n j * T' i j)) := by
        rw [hz _ _ hin, e, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
    _ = ((q : k) ^ 2) • (z 0 n * T' n j * (z 0 i * T' i j)) := by
        rw [mul_assoc (z 0 n), ← mul_assoc (z 0 i), (hzT 0 i n j).eq]; simp only [mul_assoc]

end Universal

end QuantumGroup.QuiverFrobenius
