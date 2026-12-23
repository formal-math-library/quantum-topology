/-
The cross relations of a plane with a matrix, and the model of a plane crossed with a matrix.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PlaneOperators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A plane crossed with a matrix

A plane `z` is crossed with a matrix `A` by the sign `σ` if `A₁ z₂ = z₂ K A₁ R`, with `K = R₂₁` for
`σ = false` and `K = R⁻¹` for `σ = true`.  For every matrix `A` over `B` the operators `z` and
`Ψ^σ A Ψ⁺⁻¹` on `plane ⊗ B` are crossed; for `σ = false` they form a reflection matrix if `A`
does.

* `QuantumGroup.QuiverFrobenius.IsCross`: the cross relation, entrywise in `IsCross.apply`.
* `QuantumGroup.QuiverFrobenius.modelGen`, `modelMat`: the model on `plane ⊗ B`.
* `QuantumGroup.QuiverFrobenius.planeDer_planePsi`: `δ₂ Ψ₁ = K Ψ₁ δ₂`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {N : ℕ} {B C : Type*} [Ring B] [Algebra k B] [Ring C]
  [Algebra k C]

/-- Exchanged pairs are kept by homomorphisms. -/
theorem Exch.map {n m : ℕ} {M : Matrix (Fin n × Fin m) (Fin n × Fin m) k}
    {M' : Matrix (Fin n × Fin m) (Fin n × Fin m) k} {T T' : Matrix (Fin n) (Fin n) B}
    {S S' : Matrix (Fin m) (Fin m) B}
    (h : Exch (M.map (algebraMap k B)) (M'.map (algebraMap k B)) T T' S S') (f : B →ₐ[k] C) :
    Exch (M.map (algebraMap k C)) (M'.map (algebraMap k C)) (T.map f) (T'.map f) (S.map f)
      (S'.map f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar]
      using congrArg (fun X => X.map f) h.exch
  · simpa only [Matrix.map_mul, map_one_matrix, map_scalar] 
      using congrArg (fun X => X.map f) h.r_mul
  · simpa only [Matrix.map_mul, map_one_matrix, map_scalar]
      using congrArg (fun X => X.map f) h.r'_mul
  · simpa only [Matrix.map_mul, map_one_matrix] using congrArg (fun X => X.map f) h.t_mul
  · simpa only [Matrix.map_mul, map_one_matrix] using congrArg (fun X => X.map f) h.t'_mul
  · simpa only [Matrix.map_mul, map_one_matrix] using congrArg (fun X => X.map f) h.s_mul
  · simpa only [Matrix.map_mul, map_one_matrix] using congrArg (fun X => X.map f) h.s'_mul

variable (q) in
/-- `A₁ z₂ = z₂ K A₁ R`, with `K = R₂₁` for the sign `false` and `K = R⁻¹` for `true`. -/
def IsCross (σ : Bool) (z : Matrix (Fin 1) (Fin N) B) (A : Matrix (Fin N) (Fin N) B) : Prop :=
  legOne A 1 * legTwo N z =
    legTwo N z * (crossR q N σ).map (algebraMap k B) * legOne A N * rMat q N

/-- An algebra homomorphism preserves the cross relations. -/
theorem IsCross.map {σ : Bool} {z : Matrix (Fin 1) (Fin N) B} {A : Matrix (Fin N) (Fin N) B}
    (h : IsCross q σ z A) (f : B →ₐ[k] C) : IsCross q σ (z.map f) (A.map f) := by
  have e := congrArg (fun X => X.map f) h
  simpa only [IsCross, Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar] using e

/-- The entries of the row in two legs times a matrix on the two legs. -/
theorem IsCross.rightMul_apply {z : Matrix (Fin 1) (Fin N) B}
    (K : Matrix (Fin N × Fin N) (Fin N × Fin N) B) (a : Fin N) (y : Fin N × Fin N) :
    (legTwo N z * K) (a, (0 : Fin 1)) y = ∑ n, z 0 n * K (a, n) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-- The cross relation on entries. -/
theorem IsCross.apply {σ : Bool} {z : Matrix (Fin 1) (Fin N) B} {A : Matrix (Fin N) (Fin N) B}
    (h : IsCross q σ z A) (a c l : Fin N) :
    A a c * z 0 l = ∑ e, ∑ p, ∑ b, ∑ n,
      (crossR q N σ (a, n) (b, p) * glRMatrix q N (e, p) (c, l)) • (z 0 n * A b e) := by
  have e := congrFun (congrFun h (a, (0 : Fin 1))) (c, l)
  rw [legOne_mul_legTwo_apply] at e
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [kronecker_one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    IsCross.rightMul_apply, Finset.sum_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, smul_smul, mul_one]
  rw [mul_comm]

section Psi

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ}

/-- `Ψ₁ z₂ = z₂ K Ψ₁`. -/
theorem planePsi_cross (σ : Bool) :
    legOne (planePsi q N σ) 1 * legTwo N ((planeGen q N).map (Algebra.lmul k _)) =
      legTwo N ((planeGen q N).map (Algebra.lmul k _)) *
        (crossR q N σ).map (algebraMap k (Module.End k (PlaneAlgebra q N))) *
          legOne (planePsi q N σ) N := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, l⟩ => ?_
  obtain rfl := Fin.eq_zero i
  rw [legOne_mul_legTwo_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    IsCross.rightMul_apply, Matrix.map_apply, planePsi]
  rw [entryOp_mul_mulLeft]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [planeLambda_gen, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, Algebra.smul_def, Algebra.commutes]

/-- `Ψ'₁ z₂ = z₂ Ψ'₁ R` for the inverse of `Ψ⁺`. -/
theorem planePsiInv_cross :
    legOne (planePsiInv q N true) 1 * legTwo N ((planeGen q N).map (Algebra.lmul k _)) =
      legTwo N ((planeGen q N).map (Algebra.lmul k _)) *
        legOne (planePsiInv q N true) N * rMat q N := by
  set Z := legTwo N ((planeGen q N).map (Algebra.lmul k _))
  have h : legOne (planePsi q N true) 1 * Z =
      Z * (rMat q⁻¹ N : Matrix _ _ (Module.End k (PlaneAlgebra q N))) *
        legOne (planePsi q N true) N := planePsi_cross true
  have i1 : legOne (planePsiInv q N true) 1 * legOne (planePsi q N true) 1 = 1 := by
    rw [kronecker_one_mul, planePsiInv_mul, one_kronecker_one]
  have i2 : legOne (planePsi q N true) N * legOne (planePsiInv q N true) N = 1 := by
    rw [kronecker_one_mul, planePsi_mul_inv, one_kronecker_one]
  calc legOne (planePsiInv q N true) 1 * Z
      = legOne (planePsiInv q N true) 1 *
          (Z * (rMat q⁻¹ N : Matrix _ _ (Module.End k (PlaneAlgebra q N))) *
          legOne (planePsi q N true) N) * legOne (planePsiInv q N true) N * rMat q N := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (legOne (planePsi q N true) N), i2, Matrix.one_mul, rMat_inv_mul,
          Matrix.mul_one]
    _ = Z * legOne (planePsiInv q N true) N * rMat q N := by
        rw [← h, ← Matrix.mul_assoc, i1, Matrix.one_mul]

/-- A reordering of nested sums. -/
theorem sum_reorder_left {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module k M]
    (K₁ : ι → ι → k) (R : ι → ι → ι → k) (K₂ : ι → ι → ι → ι → k) (Y : ι → ι → ι → M) :
    ∑ c, ∑ n, K₁ c n • ∑ e, ∑ m, R e n m • ∑ d, ∑ j, K₂ c m d j • Y e d j =
      ∑ d, ∑ j, ∑ e, (∑ n, ∑ m, ∑ c, R e n m * (K₁ c n * K₂ c m d j)) • Y e d j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun x => (x.2.2.2.2.1, x.2.2.2.2.2, x.2.2.1, x.2.1, x.2.2.2.1, x.1),
      fun x => (x.2.2.2.2.2, x.2.2.2.1, x.2.2.1, x.2.2.2.2.1, x.1, x.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun x => congrArg (· • _)
      (by simp only [Equiv.coe_fn_mk]; ring)

/-- A reordering of nested sums. -/
theorem sum_reorder_right {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module k M]
    (K₁ : ι → ι → k) (R : ι → ι → ι → k) (K₂ : ι → ι → ι → ι → k) (Y : ι → ι → ι → M) :
    ∑ c, ∑ p', K₁ c p' • ∑ p, ∑ j, R p p' j • ∑ d, ∑ e, K₂ c e d p • Y e d j =
      ∑ d, ∑ j, ∑ e, (∑ p, ∑ p', ∑ c, K₁ c p' * K₂ c e d p * R p p' j) • Y e d j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun x => (x.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.2, x.2.2.1, x.2.1, x.1),
      fun x => (x.2.2.2.2.2, x.2.2.2.2.1, x.2.2.2.1, x.2.1, x.1, x.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun x => congrArg (· • _)
      (by simp only [Equiv.coe_fn_mk]; ring)

/-- The exchange of the cross R-matrices on entries. -/
theorem crossR_exchange (σ : Bool) (e i l j : Fin N) (a d : Fin N) :
    ∑ n, ∑ m, ∑ c, glRMatrix q N (e, i) (n, m) *
        (crossR q N σ (a, n) (c, l) * crossR q N σ (c, m) (d, j)) =
      ∑ p, ∑ p', ∑ c, crossR q N σ (a, i) (c, p') * crossR q N σ (c, e) (d, p) *
        glRMatrix q N (p, p') (l, j) := by
  have h := (exch_glBlock q σ σ (Or.inl rfl) (N := N)).inv
  rw [glBlock_inv_eq_toBlock] at h
  have h' := congrFun (congrFun (congrFun (congrFun h (e, i)) (l, j)) a) d
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.sum_apply] at h'
  simp only [legOne_mul_legTwo_apply, legTwo_mul_legOne_apply, Fintype.sum_prod_type,
    Matrix.map_apply, Algebra.algebraMap_eq_smul_one, smul_one_mul, mul_smul_one,
    Matrix.smul_apply, toBlock, Matrix.of_apply, smul_eq_mul] at h'
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum] at h'
  rw [h']
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
    Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- `δ₂ Ψ₁ = K Ψ₁ δ₂`. -/
theorem planeDer_planePsi (σ : Bool) (i a b : Fin N) (f : PlaneAlgebra q N) :
    planeDer q i (planePsi q N σ a b f) =
      ∑ c, ∑ j, crossR q N σ (a, i) (c, j) • planePsi q N σ c b (planeDer q j f) := by
  have key := plane_induction (p := ⨅ i : Fin N, ⨅ a : Fin N, ⨅ b : Fin N, LinearMap.eqLocus
      (planeDer q i ∘ₗ planePsi q N σ a b)
      (∑ c, ∑ j, crossR q N σ (a, i) (c, j) • (planePsi q N σ c b ∘ₗ planeDer q j)))
    ?_ (fun l g hg => ?_) f
  · simpa using (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 key i) a) b
  · simp only [Submodule.mem_iInf, LinearMap.mem_eqLocus]
    intro i a b
    simp [planePsi_one, Matrix.one_apply, apply_ite, planeDer_one]
  · simp only [Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.comp_apply,
      LinearMap.sum_apply, LinearMap.smul_apply] at hg ⊢
    intro i a b
    have hΨ : ∀ a b g', planePsi q N σ a b (planeGen q N 0 l * g') =
        ∑ c, ∑ n, crossR q N σ (a, n) (c, l) • (planeGen q N 0 n * planePsi q N σ c b g') :=
      fun a b g' => by
        simp only [planePsi, entryOp_apply, map_mul, Matrix.mul_apply, planeLambda_gen,
          Finset.sum_mul, smul_mul_assoc]
    have hΨn : ∀ a b n g', planePsi q N σ a b (planeGen q N 0 n * g') =
        ∑ c, ∑ e, crossR q N σ (a, e) (c, n) • (planeGen q N 0 e * planePsi q N σ c b g') :=
      fun a b n g' => by
        simp only [planePsi, entryOp_apply, map_mul, Matrix.mul_apply, planeLambda_gen,
          Finset.sum_mul, smul_mul_assoc]
    let Y : Fin N → Fin N → Fin N → PlaneAlgebra q N := fun e d j =>
      planeGen q N 0 e * planePsi q N σ d b (planeDer q j g)
    have hL : planeDer q i (planePsi q N σ a b (planeGen q N 0 l * g)) =
        (∑ c, crossR q N σ (a, i) (c, l) • planePsi q N σ c b g) +
          (q : k) • ∑ c, ∑ n, crossR q N σ (a, n) (c, l) •
            ∑ e, ∑ m, glRMatrix q N (e, i) (n, m) • ∑ d, ∑ j, crossR q N σ (c, m) (d, j) •
              Y e d j := by
      simp only [hΨ, map_sum, map_smul, planeDer_gen_mul, smul_add, Finset.sum_add_distrib,
        Finset.smul_sum, smul_comm (q : k), hg, Finset.mul_sum, mul_smul_comm, Y]
      simp [smul_ite]
    have hR : ∑ c, ∑ j, crossR q N σ (a, i) (c, j) •
          planePsi q N σ c b (planeDer q j (planeGen q N 0 l * g)) =
        (∑ c, crossR q N σ (a, i) (c, l) • planePsi q N σ c b g) +
          (q : k) • ∑ c, ∑ p', crossR q N σ (a, i) (c, p') •
            ∑ p, ∑ j, glRMatrix q N (p, p') (l, j) • ∑ d, ∑ e, crossR q N σ (c, e) (d, p) •
              Y e d j := by
      simp only [planeDer_gen_mul, map_sum, map_smul, map_add, hΨn, smul_add,
        Finset.sum_add_distrib, Finset.smul_sum, smul_comm (q : k), Y]
      simp [Finset.sum_ite_eq', apply_ite]
    rw [hL, hR, sum_reorder_left, sum_reorder_right]
    simp only [crossR_exchange]

end Psi

section Model

variable {k : Type*} [Field k] (q : kˣ) (N : ℕ) (B : Type*) [Ring B] [Algebra k B]

/-- Operators on the plane, acting on `plane ⊗ B`. -/
def opPlane : Module.End k (PlaneAlgebra q N) →ₐ[k] Module.End k (PlaneAlgebra q N ⊗[k] B) :=
  Module.End.rTensorAlgHom k (PlaneAlgebra q N) B

/-- Left multiplications of `B`, acting on `plane ⊗ B`. -/
def opBase : B →ₐ[k] Module.End k (PlaneAlgebra q N ⊗[k] B) :=
  (Module.End.lTensorAlgHom k B (PlaneAlgebra q N)).comp (Algebra.lmul k B)

/-- The plane, acting on `plane ⊗ B`. -/
def modelGen : Matrix (Fin 1) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
  (planeGen q N).map ((opPlane q N B).comp (Algebra.lmul k _))

variable {q N B}

/-- The matrix `Ψ^σ A Ψ⁺⁻¹` on `plane ⊗ B`. -/
def modelMat (σ : Bool) (A : Matrix (Fin N) (Fin N) B) :
    Matrix (Fin N) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
  (planePsi q N σ).map (opPlane q N B) * A.map (opBase q N B) *
    (planePsiInv q N true).map (opPlane q N B)

/-- An operator on the plane acts on elementary tensors through the plane factor. -/
theorem opPlane_tmul (f : Module.End k (PlaneAlgebra q N)) (p : PlaneAlgebra q N) (x : B) :
    opPlane q N B f (p ⊗ₜ x) = f p ⊗ₜ x := rfl

/-- An element of the base multiplies elementary tensors on the base factor. -/
theorem opBase_tmul (y : B) (p : PlaneAlgebra q N) (x : B) :
    opBase q N B y (p ⊗ₜ x) = p ⊗ₜ (y * x) := rfl

/-- Operators on the two tensor factors commute. -/
theorem commute_opPlane_opBase (f : Module.End k (PlaneAlgebra q N)) (y : B) :
    Commute (opPlane q N B f) (opBase q N B y) :=
  TensorProduct.ext' fun _ _ => rfl

/-- A generator of the model multiplies the plane factor. -/
theorem modelGen_tmul (l : Fin N) (p : PlaneAlgebra q N) (x : B) :
    modelGen q N B 0 l (p ⊗ₜ x) = (planeGen q N 0 l * p) ⊗ₜ x := rfl

/-- The generators of the model satisfy the plane relations. -/
theorem isPlane_modelGen : IsPlane q (modelGen q N B) :=
  (isPlane_planeGen q).map q _

/-- The value of the model matrix. -/
theorem modelMat_tmul (σ : Bool) (A : Matrix (Fin N) (Fin N) B) (a c : Fin N)
    (p : PlaneAlgebra q N) (x : B) :
    modelMat σ A a c (p ⊗ₜ x) =
      ∑ e, ∑ b, planePsi q N σ a b (planePsiInv q N true e c p) ⊗ₜ (A b e * x) := by
  simp only [modelMat, Matrix.mul_apply, Finset.sum_mul, LinearMap.sum_apply,
    Module.End.mul_apply, Matrix.map_apply, opPlane_tmul, opBase_tmul]

/-- The matrix of the model on tensors with plane factor one is the given matrix. -/
theorem modelMat_one_tmul (σ : Bool) (A : Matrix (Fin N) (Fin N) B) (a c : Fin N) (x : B) :
    modelMat σ A a c (1 ⊗ₜ x) = (1 : PlaneAlgebra q N) ⊗ₜ (A a c * x) := by
  have h1 : ∀ e b, planePsi q N σ a b (planePsiInv q N true e c 1) =
      if a = b ∧ e = c then 1 else 0 := fun e b => by
    rw [planePsiInv_one, Matrix.one_apply, apply_ite (planePsi q N σ a b), map_zero, planePsi_one,
      Matrix.one_apply]
    split_ifs <;> simp_all
  simp only [modelMat_tmul, h1]
  rw [Finset.sum_eq_single c (fun e _ he => Finset.sum_eq_zero fun b _ => by simp [he])
    (by simp), Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The model is crossed. -/
theorem isCross_model (σ : Bool) (A : Matrix (Fin N) (Fin N) B) :
    IsCross q σ (modelGen q N B) (modelMat (q := q) σ A) := by
  set Z := legTwo N (modelGen q N B)
  set P := (planePsi q N σ).map (opPlane q N B)
  set P' := (planePsiInv q N true).map (opPlane q N B)
  set A' := A.map (opBase q N B)
  set K := (crossR q N σ).map (algebraMap k (Module.End k (PlaneAlgebra q N ⊗[k] B)))
  have hP : legOne P 1 * Z = Z * K * legOne P N := by
    have e := congrArg (fun X => X.map (opPlane q N B)) (planePsi_cross (q := q) (N := N) σ)
    simp only [Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar] at e
    exact e
  have hP' : legOne P' 1 * Z = Z * legOne P' N * rMat q N := by
    have e := congrArg (fun X => X.map (opPlane q N B)) (planePsiInv_cross (q := q) (N := N))
    simp only [Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar] at e
    exact e
  have hA : legOne A' 1 * Z = Z * legOne A' N :=
    (kronecker_one_comm A' _ fun i j a b => (commute_opPlane_opBase _ (A i j)).symm).trans rfl
  show legOne (P * A' * P') 1 * Z = Z * K * legOne (P * A' * P') N * rMat q N
  simp only [legOne, ← kronecker_one_mul, Matrix.mul_assoc]
  rw [hP', Matrix.mul_assoc, reassoc hA, reassoc hP, Matrix.mul_assoc]

/-- The model matrix of an inverse. -/
theorem modelMat_mul_inv {A A' : Matrix (Fin N) (Fin N) B} (h : A * A' = 1) :
    modelMat (q := q) false A *
      ((planePsi q N true).map (opPlane q N B) * A'.map (opBase q N B) *
        (planePsiInv q N false).map (opPlane q N B)) = 1 := by
  simp only [modelMat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((planePsiInv q N true).map _), ← Matrix.map_mul, planePsiInv_mul,
    map_one_matrix, Matrix.one_mul, ← Matrix.mul_assoc (A.map _), ← Matrix.map_mul, h,
    map_one_matrix, Matrix.one_mul, ← Matrix.map_mul, planePsi_mul_inv, map_one_matrix]

/-- An inverse of the given matrix yields an inverse of the matrix of the model. -/
theorem modelMat_inv_mul {A A' : Matrix (Fin N) (Fin N) B} (h : A' * A = 1) :
    ((planePsi q N true).map (opPlane q N B) * A'.map (opBase q N B) *
      (planePsiInv q N false).map (opPlane q N B)) * modelMat (q := q) false A = 1 := by
  simp only [modelMat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((planePsiInv q N false).map _), ← Matrix.map_mul, planePsiInv_mul,
    map_one_matrix, Matrix.one_mul, ← Matrix.mul_assoc (A'.map _), ← Matrix.map_mul, h,
    map_one_matrix, Matrix.one_mul, ← Matrix.map_mul, planePsi_mul_inv, map_one_matrix]

/-- The model of a reflection matrix is a reflection matrix. -/
theorem isReflection_modelMat {A : Matrix (Fin N) (Fin N) B} (h : IsReflection q A) :
    IsReflection q (modelMat (q := q) false A) := by
  have hS := (exch_planePsi (q := q) (N := N) false false (Or.inl rfl)).map (opPlane q N B)
  have hm := (exch_planePsi (q := q) (N := N) true false (Or.inr rfl)).map (opPlane q N B)
  have hT := (exch_planePsi (q := q) (N := N) true true (Or.inl rfl)).map (opPlane q N B)
  have hc : ∀ (σ : Bool) (i j a b : Fin N), Commute ((A.map (opBase q N B)) i j)
      ((planePsi q N σ).map (opPlane q N B) a b) :=
    fun σ i j a b => (commute_opPlane_opBase _ _).symm
  exact reflection_gauge (h.map q (opBase q N B)) hS hm hT.inv (hc false) (hc false) (hc true)
    (hc true)

end Model

end QuantumGroup.QuiverFrobenius
