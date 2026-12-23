/-
The `ℓ`-th powers of the transformed plane are combinations of `ℓ`-th powers.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PlaneCross

/-!
# The `ℓ`-th powers of `w = z A` in the model

For a reflection matrix `A` let `w = z A` in the model on `plane ⊗ B`.  Then
`δ_i (w_j ^ (n + 1) 1) = [n + 1] A_ij (w_j ^ n 1)`, so at a root of unity `w_j ^ ℓ 1` is killed by
all derivations and is a combination of the `z_i ^ ℓ ⊗ B`.  The two signs of the model give the
same vector.

* `QuantumGroup.QuiverFrobenius.modelRow`: the row `w`.
* `QuantumGroup.QuiverFrobenius.exists_modelRow_pow_eq`: the purity of `w_j ^ ℓ 1`.
* `QuantumGroup.QuiverFrobenius.modelRow_pow_sign`: the two signs agree.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The row `w = z A` of the model. -/
def modelRow (σ : Bool) (A : Matrix (Fin N) (Fin N) B) :
    Matrix (Fin 1) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
  modelGen q N B * modelMat σ A

variable (q N B) in
/-- The R-matrix over the operators on `plane ⊗ B`. -/
abbrev modelR : Matrix (Fin N × Fin N) (Fin N × Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
  rMat q N

variable (q N B) in
/-- The flipped R-matrix over the operators on `plane ⊗ B`. -/
abbrev modelR21 : Matrix (Fin N × Fin N) (Fin N × Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
  rMat21 q N

variable (q N B) in
/-- The column of derivations on `plane ⊗ B`. -/
def derCol : Matrix (Fin N) (Fin 1) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
  Matrix.of fun i _ => opPlane q N B (planeDer q i)

/-- `δ₁ z₂ = q z₂ R₂₁ δ₁ + Ω`. -/
theorem derCol_modelGen :
    legOne (derCol q N B) 1 * legTwo 1 (modelGen q N B) =
      flipMat _ N 1 + (q : k) •
        (legTwo N (modelGen q N B) * modelR21 q N B * legOne (derCol q N B) N) := by
  refine Matrix.ext fun ⟨i, u⟩ ⟨u', l⟩ => ?_
  obtain rfl := Fin.eq_zero u
  obtain rfl := Fin.eq_zero u'
  rw [legOne_mul_legTwo_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [kronecker_one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    IsCross.rightMul_apply, derCol, Matrix.of_apply]
  have key : planeDer q i * Algebra.lmul k _ (planeGen q N 0 l) =
      (if i = l then (1 : Module.End k (PlaneAlgebra q N)) else 0) + (q : k) • ∑ e, ∑ n,
        glRMatrix q N (n, i) (l, e) • (Algebra.lmul k _ (planeGen q N 0 n) * planeDer q e) := by
    refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', planeDer_gen_mul]
    rw [Finset.sum_comm]
    split_ifs <;> rfl
  have e := congrArg (opPlane q N B) key
  rw [map_mul] at e
  refine e.trans ?_
  rw [map_add, map_smul, apply_ite (opPlane q N B), map_one, map_zero, map_sum]
  congr 1
  · simp [flipMat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [modelGen, Algebra.algebraMap_eq_smul_one]

/-- `δ₂ Ψ₁ = K Ψ₁ δ₂` on `plane ⊗ B`. -/
theorem derCol_planePsi (σ : Bool) :
    legTwo N (derCol q N B) * legOne ((planePsi q N σ).map (opPlane q N B)) 1 =
      (crossR q N σ).map (algebraMap k _) *
        legOne ((planePsi q N σ).map (opPlane q N B)) N * legTwo N (derCol q N B) := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, u⟩ => ?_
  obtain rfl := Fin.eq_zero u
  rw [legTwo_mul_legOne_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [legOne_mul_legTwo_apply, Matrix.map_apply, derCol, Matrix.of_apply]
  have key : planeDer q i * planePsi q N σ a b =
      ∑ c, ∑ j, crossR q N σ (a, i) (c, j) • (planePsi q N σ c b * planeDer q j) :=
    LinearMap.ext fun f => by
      simpa only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
        using planeDer_planePsi σ i a b f
  rw [← map_mul, key]
  simp only [map_sum, map_mul, Algebra.smul_def, AlgHom.commutes]

/-- `δ₂ A₁ = R₂₁ A₁ R δ₂` in the model. -/
theorem derCol_modelMat (A : Matrix (Fin N) (Fin N) B) :
    legTwo N (derCol q N B) * legOne (modelMat (q := q) false A) 1 =
      modelR21 q N B * legOne (modelMat (q := q) false A) N * modelR q N B *
        legTwo N (derCol q N B) := by
  set D := legTwo N (derCol q N B)
  set P := (planePsi q N false).map (opPlane q N B)
  set T := (planePsi q N true).map (opPlane q N B)
  set T' := (planePsiInv q N true).map (opPlane q N B)
  set A' := A.map (opBase q N B)
  have hP : D * legOne P 1 = modelR21 q N B * legOne P N * D := derCol_planePsi false
  have hT : D * legOne T 1 =
      (rMat q⁻¹ N : Matrix _ _ (Module.End k (PlaneAlgebra q N ⊗[k] B))) * legOne T N * D :=
    derCol_planePsi true
  have i1 : legOne T 1 * legOne T' 1 = 1 := by
    rw [kronecker_one_mul, ← Matrix.map_mul, planePsi_mul_inv, map_one_matrix, one_kronecker_one]
  have i2 : legOne T' N * legOne T N = 1 := by
    rw [kronecker_one_mul, ← Matrix.map_mul, planePsiInv_mul, map_one_matrix, one_kronecker_one]
  have hT' : D * legOne T' 1 = legOne T' N * modelR q N B * D := by
    have hD : legOne T' N * modelR q N B * (D * legOne T 1) = D := by
      rw [hT]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (legOne T' N), rMat_mul_inv, Matrix.mul_one, i2, Matrix.one_mul]
    calc D * legOne T' 1
        = legOne T' N * modelR q N B * (D * legOne T 1) * legOne T' 1 := by rw [hD]
      _ = legOne T' N * modelR q N B * D := by
        simp only [Matrix.mul_assoc]
        rw [i1, Matrix.mul_one]
  have hA : D * legOne A' 1 = legOne A' N * D :=
    leg_comm A' (derCol q N B) fun a b i u => (commute_opPlane_opBase _ _).symm
  show D * legOne (P * A' * T') 1 = modelR21 q N B * legOne (P * A' * T') N * modelR q N B * D
  simp only [legOne, ← kronecker_one_mul, ← Matrix.mul_assoc]
  rw [hP, Matrix.mul_assoc _ D, hA, ← Matrix.mul_assoc, Matrix.mul_assoc _ D, hT']
  simp only [Matrix.mul_assoc]

/-- `δ₁ A₂ = R A₂ R₂₁ δ₁` in the model. -/
theorem derCol_modelMat_swap (A : Matrix (Fin N) (Fin N) B) :
    legOne (derCol q N B) N * legTwo 1 (modelMat (q := q) false A) =
      modelR q N B * legTwo N (modelMat (q := q) false A) * modelR21 q N B *
        legOne (derCol q N B) N := by
  have e := congrArg (fun X => X.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _))
    (derCol_modelMat A (q := q))
  simp only [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _, Equiv.coe_prodComm,
    kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] at e
  exact e

/-- The coefficient of the derivation after `w`. -/
theorem derCol_modelRow (A : Matrix (Fin N) (Fin N) B) :
    legOne (derCol q N B) 1 * legTwo 1 (modelRow false A) =
      flipMat _ N 1 * legTwo 1 (modelMat (q := q) false A) +
        (q : k) • (legTwo N (modelGen q N B) * modelR21 q N B * modelR q N B *
          legTwo N (modelMat (q := q) false A) * modelR21 q N B) * legOne (derCol q N B) N := by
  rw [modelRow, legTwo, ← one_kronecker_mul, ← Matrix.mul_assoc, derCol_modelGen, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc _ (legOne (derCol q N B) N),
    derCol_modelMat_swap]
  simp only [Matrix.mul_assoc]

/-- The coefficient, contracted with `A`, is `q A w R₂₁`. -/
theorem coeff_mul_legOne {A : Matrix (Fin N) (Fin N) B} (h : IsReflection q A) :
    legTwo N (modelGen q N B) * modelR21 q N B * modelR q N B *
        legTwo N (modelMat (q := q) false A) *
        modelR21 q N B * legOne (modelMat (q := q) false A) N =
      legOne (modelMat (q := q) false A) 1 * legTwo N (modelRow false A) * modelR21 q N B := by
  set M := modelMat (q := q) false A
  have hr : IsReflection q M := isReflection_modelMat h
  have hsw : modelR q N B * legTwo N M * modelR21 q N B * legOne M N =
      legOne M N * modelR q N B * legTwo N M * modelR21 q N B := by
    have e := congrArg (fun X => X.submatrix Prod.swap Prod.swap) hr
    simp only [← Equiv.coe_prodComm, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _]
      at e
    simpa only [Equiv.coe_prodComm, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      Matrix.submatrix_submatrix, Prod.swap_swap_eq, Matrix.submatrix_id_id] using e
  have hc : legOne M 1 * legTwo N (modelGen q N B) =
      legTwo N (modelGen q N B) * modelR21 q N B * legOne M N * modelR q N B :=
    isCross_model false A
  calc _ = legTwo N (modelGen q N B) * modelR21 q N B *
        (modelR q N B * legTwo N M * modelR21 q N B * legOne M N) := by simp only [Matrix.mul_assoc]
    _ = legOne M 1 * legTwo N (modelGen q N B) * legTwo N M * modelR21 q N B := by
        rw [hsw, hc]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [modelRow, Matrix.mul_assoc (legOne M 1), one_kronecker_mul]

/-- `R₂₁` on a diagonal column. -/
theorem mul_rMat21_diagonal {C : Type*} [Ring C] [Algebra k C]
    (X : Matrix (Fin N × Fin 1) (Fin N × Fin N) C) (x : Fin N × Fin 1) (j : Fin N) :
    (X * (rMat21 q N : Matrix (Fin N × Fin N) (Fin N × Fin N) C)) x (j, j) =
      (q : k) • X x (j, j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, j) (fun y _ hy => ?_) (by simp)]
  · simp [glRMatrix_apply_eq, glRDiag, glROff, Algebra.algebraMap_eq_smul_one]
  · have h : glRMatrix q N y.swap (j, j) = 0 := by
      obtain ⟨a, b⟩ := y
      simp [glRMatrix_apply_eq, Prod.swap]
      grind
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Prod.swap_prod_mk, h, map_zero, mul_zero]

/-- `R` on a diagonal column. -/
theorem mul_rMat_diagonal {C : Type*} [Ring C] [Algebra k C] {n : Type*}
    (X : Matrix n (Fin N × Fin N) C) (x : n) (j : Fin N) :
    (X * (rMat q N : Matrix (Fin N × Fin N) (Fin N × Fin N) C)) x (j, j) =
      (q : k) • X x (j, j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, j) (fun y _ hy => ?_) (by simp)]
  · simp [glRMatrix_apply_eq, glRDiag, glROff, Algebra.algebraMap_eq_smul_one]
  · have h : glRMatrix q N y (j, j) = 0 := by
      obtain ⟨a, b⟩ := y
      simp [glRMatrix_apply_eq, Prod.swap]
      grind
    simp only [Matrix.map_apply, h, map_zero, mul_zero]

/-- One step: `δ_i w_j f` for a vector whose derivatives are multiples of the column of `A`. -/
theorem derCol_modelRow_apply {A : Matrix (Fin N) (Fin N) B} (h : IsReflection q A) (i j : Fin N)
    (s : k) (f g : PlaneAlgebra q N ⊗[k] B)
    (hf : ∀ e, derCol q N B e 0 f = s • modelMat (q := q) false A e j g) :
    derCol q N B i 0 (modelRow false A 0 j f) = modelMat (q := q) false A i j f +
      ((q : k) ^ 2 * s) • modelMat (q := q) false A i j (modelRow false A 0 j g) := by
  set M := modelMat (q := q) false A
  set X := legTwo N (modelGen q N B) * modelR21 q N B * modelR q N B * legTwo N M * modelR21 q N B
  have e1 : derCol q N B i 0 * modelRow false A 0 j =
      M i j + ((q : k) • X * legOne (derCol q N B) N) (i, 0) (0, j) := by
    have e := congrFun (congrFun (derCol_modelRow A (q := q)) (i, (0 : Fin 1))) ((0 : Fin 1), j)
    rw [legOne_mul_legTwo_apply, Matrix.add_apply] at e
    refine e.trans (congrArg₂ (· + ·) ?_ rfl)
    simp [Matrix.mul_apply, Fintype.sum_prod_type, flipMat, ite_and, M]
  have e2 : ((q : k) • X * legOne M N) (i, 0) (j, j) =
      ((q : k) ^ 2) • (M i j * modelRow false A 0 j) := by
    rw [Matrix.smul_mul, coeff_mul_legOne h, Matrix.smul_apply, mul_rMat21_diagonal, smul_smul,
      legOne_mul_legTwo_apply, pow_two]
  have hcol : ∀ (C : Matrix (Fin N) (Fin 1) (Module.End k (PlaneAlgebra q N ⊗[k] B))),
      ((q : k) • X * legOne C N) (i, 0) (0, j) =
        ∑ e, ((q : k) • X) (i, 0) (e, j) * C e 0 := fun C => by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hsq : ((q : k) • X * legOne M N) (i, 0) (j, j) =
      ∑ e, ((q : k) • X) (i, 0) (e, j) * M e j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [← Module.End.mul_apply, e1, LinearMap.add_apply, hcol, LinearMap.sum_apply]
  simp only [Module.End.mul_apply, hf, map_smul, ← Finset.smul_sum]
  congr 1
  have e3 := congrArg (fun T : Module.End k (PlaneAlgebra q N ⊗[k] B) => T g) (hsq.symm.trans e2)
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply] at e3
  rw [e3, smul_smul, mul_comm]

/-- `δ_i (w_j ^ (n + 1) 1) = [n + 1] A_ij (w_j ^ n 1)`. -/
theorem derCol_pow {A : Matrix (Fin N) (Fin N) B} (h : IsReflection q A) (j : Fin N) (n : ℕ)
    (i : Fin N) :
    derCol q N B i 0 ((modelRow false A 0 j ^ (n + 1)) (1 ⊗ₜ 1)) =
      qSqInt q (n + 1) • modelMat (q := q) false A i j
        ((modelRow false A 0 j ^ n) (1 ⊗ₜ 1)) := by
  induction n generalizing i with
  | zero =>
    have h0 : ∀ e, derCol q N B e 0 (1 ⊗ₜ 1) =
        (0 : k) • modelMat (q := q) false A e j (1 ⊗ₜ 1) := fun e => by
      rw [derCol, Matrix.of_apply, opPlane_tmul, planeDer_one, zero_tmul, zero_smul]
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply,
      derCol_modelRow_apply h i j 0 _ _ h0]
    simp [qSqInt]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), Module.End.mul_apply,
      derCol_modelRow_apply h i j (qSqInt q (n + 1)) _ _ ih, qSqInt_succ q (n + 1), add_smul,
      one_smul, ← Module.End.mul_apply (f := modelRow false A 0 j), ← pow_succ']

variable (q N B) in
/-- The degree `n` part of `plane ⊗ B`. -/
def tensorDeg (n : ℕ) : Submodule k (PlaneAlgebra q N ⊗[k] B) :=
  LinearMap.range (LinearMap.rTensor B (planeDeg q n).subtype)

/-- An elementary tensor has the degree of its plane factor. -/
theorem tmul_mem_tensorDeg {n : ℕ} {p : PlaneAlgebra q N} (hp : p ∈ planeDeg q n) (x : B) :
    p ⊗ₜ[k] x ∈ tensorDeg q N B n :=
  ⟨⟨p, hp⟩ ⊗ₜ x, rfl⟩

/-- The inverse twisting operators preserve the degree. -/
theorem planePsiInv_mem_planeDeg {n : ℕ} {p : PlaneAlgebra q N} (hp : p ∈ planeDeg q n)
    (a b : Fin N) : planePsiInv q N true a b p ∈ planeDeg q n := by
  have key := planeDeg_induction q (P := fun n => ⨅ a : Fin N, ⨅ b : Fin N,
    (planeDeg q n).comap (planePsiInv q N true a b)) ?_ (fun n l f hf => ?_) n hp
  · exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 key a) b
  · simp only [Submodule.mem_iInf, Submodule.mem_comap, planePsiInv_one]
    intro a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab, one_mem_planeDeg]
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hf ⊢
  intro a b
  have e := LinearMap.congr_fun
    (entryOpT_mul_mulLeft (planeLambdaDual q N true) a b (planeGen q N 0 l)) f
  simp only [Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    LinearMap.sum_apply] at e
  rw [planePsiInv, e]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [planeLambdaDual, planeBlockHom_gen_apply, Finset.sum_mul]
  refine Submodule.sum_mem _ fun u _ => ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (gen_mul_mem_planeDeg q u (hf a c))

/-- The closed form of `w` on a degree. -/
theorem modelRow_tmul (σ : Bool) (A : Matrix (Fin N) (Fin N) B) (j : Fin N) {n : ℕ}
    {p : PlaneAlgebra q N} (hp : p ∈ planeDeg q n) (x : B) :
    modelRow σ A 0 j (p ⊗ₜ x) = (if σ then (↑q⁻¹ : k) else (q : k)) ^ n •
      ∑ e, ∑ b, (planePsiInv q N true e j p * planeGen q N 0 b) ⊗ₜ[k] (A b e * x) := by
  simp only [modelRow, Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply, modelMat_tmul,
    map_sum, modelGen_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← TensorProduct.sum_tmul,
    sum_gen_mul_planePsi σ (planePsiInv_mem_planeDeg hp e j) b, TensorProduct.smul_tmul']

/-- An entry of the row of the model raises the degree by one. -/
theorem modelRow_mem_tensorDeg (σ : Bool) (A : Matrix (Fin N) (Fin N) B) (j : Fin N) {n : ℕ}
    {y : PlaneAlgebra q N ⊗[k] B} (hy : y ∈ tensorDeg q N B n) :
    modelRow σ A 0 j y ∈ tensorDeg q N B (n + 1) := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | tmul p x =>
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, modelRow_tmul σ A j p.2 x]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun b _ =>
      tmul_mem_tensorDeg ?_ _)
    rw [planeDeg, pow_succ]
    exact Submodule.mul_mem_mul (planePsiInv_mem_planeDeg p.2 e j)
      (Submodule.subset_span ⟨b, rfl⟩)

/-- A power of a row entry applied to one has that degree. -/
theorem pow_mem_tensorDeg (σ : Bool) (A : Matrix (Fin N) (Fin N) B) (j : Fin N) (n : ℕ) :
    (modelRow σ A 0 j ^ n) (1 ⊗ₜ[k] 1) ∈ tensorDeg q N B n := by
  induction n with
  | zero => exact tmul_mem_tensorDeg (one_mem_planeDeg q) 1
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact modelRow_mem_tensorDeg σ A j ih

/-- On the degree `n` the signs differ by `q ^ (2 n)`. -/
theorem modelRow_sign (A : Matrix (Fin N) (Fin N) B) (j : Fin N) {n : ℕ}
    {y : PlaneAlgebra q N ⊗[k] B} (hy : y ∈ tensorDeg q N B n) :
    modelRow false A 0 j y = (q : k) ^ (2 * n) • modelRow true A 0 j y := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul p x =>
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, modelRow_tmul false A j p.2 x,
      modelRow_tmul true A j p.2 x, smul_smul]
    congr 1
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]

/-- The two signs give the same `w_j ^ ℓ 1`. -/
theorem modelRow_pow_sign {ℓ : ℕ} (hq : IsPrimitiveRoot (q : k) ℓ) (A : Matrix (Fin N) (Fin N) B)
    (j : Fin N) :
    (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) = (modelRow true A 0 j ^ ℓ) (1 ⊗ₜ 1) := by
  have key : ∀ n, (modelRow (q := q) false A 0 j ^ n) (1 ⊗ₜ 1) =
      (q : k) ^ ((∑ i ∈ Finset.range n, i) * 2) • (modelRow true A 0 j ^ n) (1 ⊗ₜ 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        modelRow_sign A j (pow_mem_tensorDeg true A j n), smul_smul, ← pow_add, pow_succ',
        Module.End.mul_apply, Finset.sum_range_succ]
      ring_nf
  rw [key, Finset.sum_range_id_mul_two, pow_mul, hq.pow_eq_one, one_pow, one_smul]

/-- **Purity**: `w_j ^ ℓ 1` is a combination of the `z_i ^ ℓ ⊗ B`. -/
theorem exists_modelRow_pow_eq {ℓ : ℕ} (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {A : Matrix (Fin N) (Fin N) B} (h : IsReflection q A) (j : Fin N) :
    ∃ c : Fin N → B, (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] c i := by
  refine exists_eq_sum_pow_tmul hq hℓ hℓ1 (pow_mem_tensorDeg false A j ℓ) fun i => ?_
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  have hz : qSqInt q (n + 1) = 0 := by
    have h1 := sub_one_mul_qSqInt q (n + 1)
    rw [← pow_mul, mul_comm 2, pow_mul, hq.pow_eq_one, one_pow, sub_self, mul_eq_zero] at h1
    exact h1.resolve_left (sub_ne_zero.2 ((hq.pow_of_coprime 2 hℓ.coprime_two_left).ne_one hℓ1))
  have e := derCol_pow h j n i
  rw [hz, zero_smul] at e
  exact e

end QuantumGroup.QuiverFrobenius
