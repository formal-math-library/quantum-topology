/-
The matrix of `ℓ`-th powers of a braided product of reflection matrices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentre
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance

/-!
# `C` is multiplicative

Let `A` and `A'` be reflection matrices with `R A'₂ R⁻¹ A₁ = A₁ R A'₂ R⁻¹`, so that `A' A` is one.
Then the matrix `C` of `ℓ`-th powers of `A' A` is the product of those of `A'` and of `A`.

The proof is read in the model on `plane ⊗ B`: with `M'` the model of `A'` of sign `-` and `M` that
of `A` of sign `+`, the product `M' M` is the model of `A' A` of sign `-`, and the plane `z M'`
crosses `M` with sign `+`.

* `ShortProofs.QuiverMoment.map_reflectionCoeff_mul`: multiplicativity.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace ShortProofs.QuiverMoment

open QuantumGroup QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The plane operators commute with the entries of a matrix over the base. -/
theorem commute_map_opBase_opPlane {m n : ℕ} (A : Matrix (Fin N) (Fin N) B)
    (U : Matrix (Fin m) (Fin n) (Module.End k (PlaneAlgebra q N))) (i j : Fin N) (a : Fin m)
    (b : Fin n) :
    Commute ((A.map (opBase q N B)) i j) ((U.map (opPlane q N B)) a b) :=
  (commute_opPlane_opBase (U a b) (A i j)).symm

/-- The model of sign `-` times that of sign `+` is the model of sign `-` of the product. -/
theorem modelMat_mul_modelMat (σ : Bool) (A' A : Matrix (Fin N) (Fin N) B) :
    modelMat (q := q) σ A' * modelMat true A = modelMat σ (A' * A) := by
  have h : (planePsiInv q N true).map (opPlane q N B) * (planePsi q N true).map (opPlane q N B) =
      1 := by rw [← Matrix.map_mul, planePsiInv_mul, map_one_matrix]
  simp only [modelMat, Matrix.map_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((planePsiInv q N true).map _), h, Matrix.one_mul]

/-- The model of sign `+` of a reflection matrix is a reflection matrix. -/
theorem isReflection_modelMat_true {A : Matrix (Fin N) (Fin N) B} (h : IsReflection q A) :
    IsReflection q (modelMat (q := q) true A) := by
  have hT := (exch_planePsi (q := q) (N := N) true true (Or.inl rfl)).map (opPlane q N B)
  exact reflection_gauge (h.map q (opBase q N B)) hT hT hT.inv
    (commute_map_opBase_opPlane A _) (commute_map_opBase_opPlane A _)
    (commute_map_opBase_opPlane A _) (commute_map_opBase_opPlane A _)

/-- The inverse of the model of sign `+`. -/
theorem modelMat_true_mul {A A' : Matrix (Fin N) (Fin N) B} (h : A * A' = 1) :
    modelMat (q := q) true A * modelMat true A' = 1 := by
  rw [modelMat_mul_modelMat, h, modelMat, map_one_matrix, Matrix.mul_one, ← Matrix.map_mul,
    planePsi_mul_inv, map_one_matrix]

section Exchange

variable {A A' : Matrix (Fin N) (Fin N) B}
  (hx : rMat q N * legTwo N A' * rMat q⁻¹ N * legOne A N =
    legOne A N * (rMat q N * legTwo N A' * rMat q⁻¹ N))
include hx

/-- The model of sign `+` of `A` exchanges with that of sign `-` of `A'` as `A` does with `A'`. -/
theorem legOne_modelMat_exchange :
    legOne (modelMat (q := q) true A) N *
        (rMat q N * legTwo N (modelMat (q := q) false A')) =
      rMat q N * legTwo N (modelMat (q := q) false A') *
        (rMat q⁻¹ N * (legOne (modelMat (q := q) true A) N * rMat q N)) := by
  have hTP := (exch_planePsi (q := q) (N := N) true false (Or.inr rfl)).map (opPlane q N B)
  have hTT := (exch_planePsi (q := q) (N := N) true true (Or.inl rfl)).map (opPlane q N B)
  set T := (planePsi q N true).map (opPlane q N B)
  set T' := (planePsiInv q N true).map (opPlane q N B)
  set P := (planePsi q N false).map (opPlane q N B)
  set a := A.map (opBase q N B)
  set a' := A'.map (opBase q N B)
  set R : Matrix (Fin N × Fin N) (Fin N × Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
    rMat q N
  set R' : Matrix (Fin N × Fin N) (Fin N × Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
    rMat q⁻¹ N
  have hb : legOne a N * R * legTwo N a' = R * legTwo N a' * R' * legOne a N * R := by
    have e := congrArg (fun Z => Z.map (opBase q N B)) hx
    simp only [Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar] at e
    calc legOne a N * R * legTwo N a' = legOne a N * (R * legTwo N a' * R') * R := by
          simp only [Matrix.mul_assoc, R', R, rMat_inv_mul, Matrix.mul_one]
      _ = R * legTwo N a' * R' * legOne a N * R := by rw [← e]
  have e₁ : legOne T' N * R * legTwo N P = legTwo N P * R * legOne T' N := hTP.inv_left
  have e₂ : R * legTwo N P * legOne T N = legOne T N * legTwo N P * R := hTP.exch
  have e₃ : R' * legTwo N T' * legOne T' N = legOne T' N * legTwo N T' * R' := hTT.conj_inv.symm
  have e₄ : legOne T N * R' * legTwo N T' = legTwo N T' * R' * legOne T N := hTT.conj_left
  have e₅ : R * legOne T' N * legTwo N T' = legTwo N T' * legOne T' N * R := hTT.inv
  have c₁ : legTwo N P * legOne a N = legOne a N * legTwo N P :=
    leg_comm a P fun i j x y => commute_map_opBase_opPlane A _ i j x y
  have c₂ : legTwo N a' * legOne T' N = legOne T' N * legTwo N a' :=
    leg_comm T' a' fun i j x y => (commute_map_opBase_opPlane A' _ x y i j).symm
  have c₃ : legTwo N a' * legOne T N = legOne T N * legTwo N a' :=
    leg_comm T a' fun i j x y => (commute_map_opBase_opPlane A' _ x y i j).symm
  have c₄ : legTwo N T' * legOne a N = legOne a N * legTwo N T' :=
    leg_comm a T' fun i j x y => commute_map_opBase_opPlane A _ i j x y
  show legOne (T * a * T') N * (R * legTwo N (P * a' * T')) =
    R * legTwo N (P * a' * T') * (R' * (legOne (T * a * T') N * R))
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [reassoc₃ e₁, reassoc c₁.symm, reassoc c₂.symm]
  simp only [Matrix.mul_assoc] at hb e₅
  have hb' : ∀ Z : Matrix (Fin N × Fin N) (Fin N × Fin N)
      (Module.End k (PlaneAlgebra q N ⊗[k] B)),
      legOne a N * (R * (legTwo N a' * Z)) =
        R * (legTwo N a' * (R' * (legOne a N * (R * Z)))) := fun Z => by
    simpa only [Matrix.mul_assoc] using congrArg (fun Y => Y * Z) hb
  rw [hb', e₅, reassoc₃ e₂.symm, reassoc c₃.symm, reassoc c₄.symm, reassoc₃ e₄]

end Exchange

/-- The homomorphism into the operators on `plane ⊗ B` given by the model of a homomorphism of the
reflection algebra, and its values on `1 ⊗ x`. -/
theorem exists_model_hom (f : ReflectionAlgebra q N →ₐ[k] B) (σ : Bool) :
    ∃ G : ReflectionAlgebra q N →ₐ[k] Module.End k (PlaneAlgebra q N ⊗[k] B),
      (reflGen q N).map G = modelMat σ ((reflGen q N).map f) ∧
        ∀ r x, G r (1 ⊗ₜ x) = (1 : PlaneAlgebra q N) ⊗ₜ (f r * x) := by
  obtain ⟨hr, h₁, h₂⟩ := isReflection_reflGen (N := N) q
  have h₁' : (reflGen q N).map f * (reflInv q N).map f = 1 := by
    rw [← Matrix.map_mul, h₁, map_one_matrix]
  have h₂' : (reflInv q N).map f * (reflGen q N).map f = 1 := by
    rw [← Matrix.map_mul, h₂, map_one_matrix]
  obtain ⟨G, hG⟩ : ∃ G : ReflectionAlgebra q N →ₐ[k] Module.End k (PlaneAlgebra q N ⊗[k] B),
      (reflGen q N).map G = modelMat σ ((reflGen q N).map f) := by
    cases σ
    · exact ⟨reflectionLift _ _ (isReflection_modelMat (hr.map q f)) (modelMat_mul_inv h₁')
        (modelMat_inv_mul h₂'), Matrix.ext fun _ _ => reflectionLift_gen _ _ _ _ _⟩
    · exact ⟨reflectionLift _ _ (isReflection_modelMat_true (hr.map q f)) (modelMat_true_mul h₁')
        (modelMat_true_mul h₂'), Matrix.ext fun _ _ => reflectionLift_gen _ _ _ _ _⟩
  refine ⟨G, hG, fun r x => apply_one_tmul G f (fun a c y => ?_) r x⟩
  rw [← Matrix.map_apply (f := G), hG, modelMat_one_tmul, Matrix.map_apply]

/-- **The matrix of `ℓ`-th powers is multiplicative**: if the reflection matrices `A`, `A'` given by
`f`, `f'` exchange by `R A'₂ R⁻¹ A₁ = A₁ R A'₂ R⁻¹` and `g` gives `A' A`, then `C` of `g` is the
product of `C` of `f'` and `C` of `f`. -/
theorem map_reflectionCoeff_mul (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f f' g : ReflectionAlgebra q N →ₐ[k] B)
    (hx : rMat q N * legTwo N ((reflGen q N).map f') * rMat q⁻¹ N *
        legOne ((reflGen q N).map f) N =
      legOne ((reflGen q N).map f) N *
        (rMat q N * legTwo N ((reflGen q N).map f') * rMat q⁻¹ N))
    (hg : (reflGen q N).map g = (reflGen q N).map f' * (reflGen q N).map f) :
    (reflectionCoeff q N ℓ).map g =
      (reflectionCoeff q N ℓ).map f' * (reflectionCoeff q N ℓ).map f := by
  obtain ⟨G, hG, hGv⟩ := exists_model_hom f true
  obtain ⟨G', hG', hG'v⟩ := exists_model_hom f' false
  obtain ⟨H, hH, hHv⟩ := exists_model_hom g false
  set z := modelGen q N B
  set M := modelMat (q := q) true ((reflGen q N).map f)
  set M' := modelMat (q := q) false ((reflGen q N).map f') with hM'
  have hz : IsPlane q z := isPlane_modelGen
  have hc : IsCross q false z M' := isCross_model false _
  have hrefl : IsReflection q M' :=
    isReflection_modelMat ((isReflection_reflGen q).1.map q f')
  have hw : IsPlane q (z * M') := IsCross.isPlane_mul hz hrefl hc
  have hcw : IsCross q true (z * M') M := by
    have hc0 : legOne M 1 * legTwo N z =
        legTwo N z * (rMat q⁻¹ N : Matrix _ _ (Module.End k (PlaneAlgebra q N ⊗[k] B))) *
          legOne M N * rMat q N := by
      exact isCross_model (q := q) true ((reflGen q N).map f)
    have he := legOne_modelMat_exchange hx
    show legOne M 1 * legTwo N (z * M') =
      legTwo N (z * M') * (rMat q⁻¹ N : Matrix _ _ (Module.End k (PlaneAlgebra q N ⊗[k] B))) *
        legOne M N * rMat q N
    simp only [legTwo, ← one_kronecker_mul, Matrix.mul_assoc] at hc0 he ⊢
    rw [reassoc hc0]
    simp only [Matrix.mul_assoc]
    rw [he, ← Matrix.mul_assoc (rMat q⁻¹ N : Matrix _ _ (Module.End k (PlaneAlgebra q N ⊗[k] B)))
      (rMat q N), rMat_inv_mul, Matrix.one_mul]
  refine Matrix.ext fun m j => ?_
  have key : ∀ j, (∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] g (reflectionCoeff q N ℓ i j)) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k]
        ((reflectionCoeff q N ℓ).map f' * (reflectionCoeff q N ℓ).map f) i j := by
    intro j
    have e₁ := row_mul_pow hq hℓ hℓ1 hw G (σ := true) (hG ▸ hcw) j
    have e₂ := row_mul_pow hq hℓ hℓ1 hz H (σ := false) (hH ▸ isCross_model false _) j
    have e₃ := fun i => row_mul_pow hq hℓ hℓ1 hz G' (σ := false) (hG' ▸ hc) i
    have hzM : z * M' * M = z * (reflGen q N).map H := by
      rw [Matrix.mul_assoc, hH, hg, modelMat_mul_modelMat]
    simp only [hG'] at e₃
    rw [hG, hzM, e₂] at e₁
    have e := congrArg (fun F => F ((1 : PlaneAlgebra q N) ⊗ₜ[k] (1 : B))) e₁
    simp only [e₃, LinearMap.sum_apply, Module.End.mul_apply, hGv, hG'v, hHv, mul_one, z,
      modelGen_pow_apply] at e
    rw [e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, tmul_sum]
    rfl
  have := eq_zero_of_sum_pow_tmul (k := k) (q := q) (N := N) (ℓ := ℓ) (by omega)
    (c := fun i => g (reflectionCoeff q N ℓ i j) -
      ((reflectionCoeff q N ℓ).map f' * (reflectionCoeff q N ℓ).map f) i j)
    (by simp only [tmul_sub, Finset.sum_sub_distrib, key j, sub_self]) m
  exact sub_eq_zero.1 this

end ShortProofs.QuiverMoment

end
