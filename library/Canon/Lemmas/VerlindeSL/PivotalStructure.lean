/-
The pivot of quantum `SL_n` implements the square of the antipode.
-/
import Canon.Lemmas.Comodule.FunctionalCoaction
import Canon.Lemmas.Comodule.RForm
import Canon.Lemmas.QuantumMatrix.Transpose
import Canon.VerlindeSL.Category
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The pivot is a pivotal structure

* `QuantumGroup.OqSL.antipode_antipode_x`: the square of the antipode of `O_q(SL_n)` multiplies
  the generator `x i j` by `d i / d j`, with `d i = q ^ (n - 1 - 2 i)` the entries of the pivot.
* `VerlindeSL.pivot_conj_antipode_sq`: `∑ S²(a₁) π(a₂) = ∑ π(a₁) a₂` for the pivot `π`.
* `VerlindeSL.lTensor_antipodeSq_coact_pivotMap`: on every comodule the action `K` of the pivot
  intertwines the coaction twisted by the square of the antipode, which is that of the double
  dual, with the coaction itself; `VerlindeSL.pivotMap_bijective`: `K` is invertible. So the
  inverse of `K`, natural by `VerlindeSL.pivotMap_comp` and monoidal by
  `VerlindeSL.pivotMap_tensor`, is a pivotal structure.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The entries of the pivot do not vanish. -/
theorem pivotWeight_ne_zero (i : Fin n) : pivotWeight q n i ≠ 0 :=
  div_ne_zero (pow_ne_zero _ q.ne_zero) (pow_ne_zero _ q.ne_zero)

end VerlindeSL

namespace QuantumGroup.OqSL

/-- The matrix of generators of `O_q(SL_n)` has a right inverse up to the weights `q ^ (-2 m)`,
in two ways: there is a matrix `Z` with `∑ m, x m l * Z p m = δ_lp q ^ (-2 p)` and
`∑ k, x j k * Z k m = δ_jm q ^ (-2 m)`. Its entries are quantum cofactors. -/
theorem exists_twisted_inverse {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    ∃ Z : Fin n → Fin n → (OqSL R q n).1,
      (∀ l p, ∑ m, x m l * Z p m =
        if l = p then ((↑q⁻¹ : R) ^ (2 * (p : ℕ))) • (1 : (OqSL R q n).1) else 0) ∧
      (∀ j m, ∑ k, x j k * Z k m =
        if j = m then ((↑q⁻¹ : R) ^ (2 * (m : ℕ))) • (1 : (OqSL R q n).1) else 0) := by
  cases n with
  | zero => exact ⟨fun i => i.elim0, fun l => l.elim0, fun j => j.elim0⟩
  | succ n =>
    have hκ : ∀ p : ℕ, (-(↑q⁻¹ : R)) ^ p * (-(↑q⁻¹ : R)) ^ p = (↑q⁻¹ : R) ^ (2 * p) := by
      intro p
      rw [← pow_add, ← two_mul, pow_mul, neg_sq, ← pow_mul]
    refine ⟨fun p m => ((-(↑q⁻¹ : R)) ^ (p : ℕ) * (-(↑q⁻¹ : R)) ^ (m : ℕ)) •
      qdet q fun a b => x (m.succAbove a) (p.succAbove b), fun l p => ?_, fun j m => ?_⟩
    · have h := (isQMatrix_x (R := R) (q := q) (n := n + 1)).sum_mul_cofactor_col l p
      rw [qdet_x] at h
      calc ∑ m : Fin (n + 1), x m l * (((-(↑q⁻¹ : R)) ^ (p : ℕ) * (-(↑q⁻¹ : R)) ^ (m : ℕ)) •
            qdet q fun a b => (x (m.succAbove a) (p.succAbove b) : (OqSL R q (n + 1)).1))
          = (-(↑q⁻¹ : R)) ^ (p : ℕ) • ∑ m : Fin (n + 1), (-(↑q⁻¹ : R)) ^ (m : ℕ) •
              (x m l * qdet q fun a b => (x (m.succAbove a) (p.succAbove b) :
                (OqSL R q (n + 1)).1)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [mul_smul_comm, mul_smul]
        _ = _ := by
            rw [h]
            split_ifs
            · rw [smul_smul, hκ]
            · rw [smul_zero]
    · have h := (isQMatrix_x (R := R) (q := q) (n := n + 1)).sum_mul_cofactor_row j m
      rw [qdet_x] at h
      calc ∑ k : Fin (n + 1), x j k * (((-(↑q⁻¹ : R)) ^ (k : ℕ) * (-(↑q⁻¹ : R)) ^ (m : ℕ)) •
            qdet q fun a b => (x (m.succAbove a) (k.succAbove b) : (OqSL R q (n + 1)).1))
          = (-(↑q⁻¹ : R)) ^ (m : ℕ) • ∑ k : Fin (n + 1), (-(↑q⁻¹ : R)) ^ (k : ℕ) •
              (x j k * qdet q fun a b => (x (m.succAbove a) (k.succAbove b) :
                (OqSL R q (n + 1)).1)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_smul_comm, mul_comm ((-(↑q⁻¹ : R)) ^ (k : ℕ)), mul_smul]
        _ = _ := by
            rw [h]
            split_ifs
            · rw [smul_smul, hκ]
            · rw [smul_zero]

variable {q : ℂˣ} {n : ℕ}

open VerlindeSL

/-- The square of the antipode of `O_q(SL_n)` multiplies the generator `x i j` by the quotient
of the `i`-th and the `j`-th entry of the pivot. -/
theorem antipode_antipode_x (i j : Fin n) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (x i j : (OqSL ℂ q n).1)) =
      (pivotWeight q n i / pivotWeight q n j) • (x i j : (OqSL ℂ q n).1) := by
  classical
  let A := (OqSL ℂ q n).1
  let X : Matrix (Fin n) (Fin n) A := Matrix.of fun a b => x a b
  let S : Matrix (Fin n) (Fin n) A := Matrix.of fun a b => HopfAlgebra.antipode ℂ (x a b : A)
  let Y : Matrix (Fin n) (Fin n) A := Matrix.of fun a b =>
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (x b a : A))
  let T : Matrix (Fin n) (Fin n) A := Matrix.of fun a b =>
    (pivotWeight q n b / pivotWeight q n a) • (x b a : A)
  obtain ⟨Z, hZ1, hZ2⟩ := exists_twisted_inverse q n
  have hκ : ∀ p : Fin n, ((↑q⁻¹ : ℂ)) ^ (2 * (p : ℕ)) =
      pivotWeight q n p / (q : ℂ) ^ (n - 1) := by
    intro p
    have hq : (q : ℂ) ≠ 0 := q.ne_zero
    have hsum : (n - 1 - (p : ℕ)) + (p : ℕ) = n - 1 := by have := p.isLt; omega
    rw [pivotWeight, Units.val_inv_eq_inv_val, inv_pow, ← hsum, pow_add, two_mul, pow_add,
      Nat.add_sub_cancel]
    field_simp
  have hmul : ∀ a b, ∑ k, (x a k : A) * HopfAlgebra.antipode ℂ (x k b : A) =
      if a = b then 1 else 0 := by
    intro a b
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℂ) (x a b : A)
    rw [coalgebra_comul_x, coalgebra_counit_x] at h
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at h
    rw [h]
    split_ifs <;> simp
  have hmul' : ∀ a b, ∑ k, HopfAlgebra.antipode ℂ (x a k : A) * (x k b : A) =
      if a = b then 1 else 0 := by
    intro a b
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℂ) (x a b : A)
    rw [coalgebra_comul_x, coalgebra_counit_x] at h
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h
    rw [h]
    split_ifs <;> simp
  have hXS : X * S = 1 := by
    ext a b
    simp only [X, S, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, hmul]
  have hSX : S * X = 1 := by
    ext a b
    simp only [X, S, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, hmul']
  have hZ : ∀ k m, Z k m = ((↑q⁻¹ : ℂ) ^ (2 * (m : ℕ))) • HopfAlgebra.antipode ℂ (x k m : A) := by
    have h : X * Matrix.of Z =
        X * Matrix.of (fun a b : Fin n => ((↑q⁻¹ : ℂ) ^ (2 * (b : ℕ))) • HopfAlgebra.antipode ℂ (x a b : A)) := by
      ext a b
      simp only [X, Matrix.mul_apply, Matrix.of_apply]
      rw [hZ2 a b]
      simp_rw [mul_smul_comm, ← Finset.smul_sum, hmul, smul_ite, smul_zero]
    have h2 := congrArg (fun M => S * M) h
    simp only [← Matrix.mul_assoc, hSX, Matrix.one_mul] at h2
    exact fun k m => congrFun (congrFun h2 k) m
  have hTS : T * S.transpose = 1 := by
    ext l p
    simp only [T, S, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply,
      smul_mul_assoc]
    have h1 := hZ1 l p
    simp only [hZ, mul_smul_comm, hκ] at h1
    have hq : (q : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ q.ne_zero
    have h2 := congrArg ((((q : ℂ) ^ (n - 1)) / pivotWeight q n l) • ·) h1
    simp only [Finset.smul_sum, smul_smul] at h2
    refine (Finset.sum_congr rfl fun m _ => ?_).trans (h2.trans ?_)
    · congr 1
      field_simp
    · split_ifs with hlp
      · subst hlp
        rw [smul_smul]
        convert one_smul ℂ (1 : A) using 2
        field_simp [pivotWeight_ne_zero l]
      · exact smul_zero _
  have hSY : S.transpose * Y = 1 := by
    ext a b
    simp only [S, Y, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    have h := congrArg (HopfAlgebra.antipode ℂ) (hmul' b a)
    simp only [map_sum, HopfAlgebra.antipode_mul_antidistrib] at h
    rw [h]
    split_ifs with h1 h2 h2
    · exact HopfAlgebra.antipode_one
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact map_zero _
  have hTY : T = Y := left_inv_eq_right_inv hTS hSY
  exact (congrFun (congrFun hTY.symm j) i)

end QuantumGroup.OqSL

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The square of the antipode of `O_q(SL_n)` as a linear map. -/
noncomputable def antipodeSq (q : ℂˣ) (n : ℕ) : (OqSL ℂ q n).1 →ₗ[ℂ] (OqSL ℂ q n).1 :=
  HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ

/-- Conjugation by the pivot is the square of the antipode: `∑ S²(a₁) π(a₂) = ∑ π(a₁) a₂`. -/
theorem pivot_conj_antipode_sq :
    antipodeSq q n ∘ₗ (TensorProduct.rid ℂ (OqSL ℂ q n).1).toLinearMap ∘ₗ
        (pivot q n).toLinearMap.lTensor _ ∘ₗ Coalgebra.comul =
      (TensorProduct.lid ℂ (OqSL ℂ q n).1).toLinearMap ∘ₗ
        (pivot q n).toLinearMap.rTensor _ ∘ₗ Coalgebra.comul := by
  let A := (OqSL ℂ q n).1
  let S2 : A →ₐ[ℂ] A := AlgHom.ofLinearMap (antipodeSq q n)
    (by simp [antipodeSq, HopfAlgebra.antipode_one])
    (fun a b => by simp [antipodeSq, HopfAlgebra.antipode_mul_antidistrib])
  let L : A →ₐ[ℂ] A := S2.comp ((Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ A) (pivot q n)).comp (Bialgebra.comulAlgHom ℂ A)))
  let R : A →ₐ[ℂ] A := (Algebra.TensorProduct.lid ℂ A).toAlgHom.comp
    ((Algebra.TensorProduct.map (pivot q n) (AlgHom.id ℂ A)).comp (Bialgebra.comulAlgHom ℂ A))
  have h : L = R := by
    apply OqSL.hom_ext
    intro i j
    change antipodeSq q n (Algebra.TensorProduct.rid ℂ ℂ A
        (Algebra.TensorProduct.map (AlgHom.id ℂ A) (pivot q n) (Coalgebra.comul (OqSL.x i j)))) =
      Algebra.TensorProduct.lid ℂ A
        (Algebra.TensorProduct.map (pivot q n) (AlgHom.id ℂ A) (Coalgebra.comul (OqSL.x i j)))
    rw [OqSL.coalgebra_comul_x]
    simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.lid_tmul, map_smul, pivot_x,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [antipodeSq, LinearMap.comp_apply, OqSL.antipode_antipode_x, smul_smul]
    congr 1
    field_simp [pivotWeight_ne_zero (q := q) j]
  exact congrArg AlgHom.toLinearMap h

/-- The action `K` of the pivot intertwines the coaction followed by the square of the antipode,
which is the coaction of the double dual, with the coaction:
`(id ⊗ S²) (coact (K v)) = (K ⊗ id) (coact v)`. -/
theorem lTensor_antipodeSq_coact_pivotMap (X : FDComod ℂ (OqSL ℂ q n).1) :
    (antipodeSq q n).lTensor X ∘ₗ X.coact ∘ₗ pivotMap X =
      (pivotMap X).rTensor (OqSL ℂ q n).1 ∘ₗ X.coact := by
  change (antipodeSq q n).lTensor X ∘ₗ X.coact ∘ₗ FDComod.act (pivot q n).toLinearMap X =
    (FDComod.act (pivot q n).toLinearMap X).rTensor _ ∘ₗ X.coact
  rw [FDComod.coact_comp_act, FDComod.rTensor_act_comp_coact, ← LinearMap.comp_assoc,
    ← LinearMap.lTensor_comp, pivot_conj_antipode_sq]

/-- The action of the pivot on every comodule is bijective. -/
theorem pivotMap_bijective (X : FDComod ℂ (OqSL ℂ q n).1) :
    Function.Bijective (pivotMap X) := by
  have hp : (List.ofFn fun i => (pivotWeight q n i)⁻¹).prod = 1 := by
    rw [List.prod_ofFn, Finset.prod_inv_distrib, ← List.prod_ofFn, prod_pivotWeight, inv_one]
  let π' : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ :=
    OqSL.lift (fun i j => if i = j then (pivotWeight q n i)⁻¹ else 0)
      (rel_diagonal q _ (fun _ _ => mul_comm _ _) hp)
  have h1 : (Algebra.TensorProduct.lift π' (pivot q n) (fun _ _ => Commute.all _ _)).comp
      (Bialgebra.comulAlgHom ℂ (OqSL ℂ q n).1) = Bialgebra.counitAlgHom ℂ (OqSL ℂ q n).1 := by
    apply OqSL.hom_ext
    intro i j
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, OqSL.coalgebra_comul_x, map_sum,
      Algebra.TensorProduct.lift_tmul, Bialgebra.counitAlgHom_apply, OqSL.coalgebra_counit_x,
      pivot_x, π', OqSL.lift_x, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h
    · exact inv_mul_cancel₀ (pivotWeight_ne_zero i)
    · exact mul_zero _
  have h2 : LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map π'.toLinearMap (pivot q n).toLinearMap ∘ₗ
      Coalgebra.comul = (Coalgebra.counit : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ) := by
    refine Eq.trans ?_ (congrArg AlgHom.toLinearMap h1)
    ext a
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply]
    generalize (Coalgebra.comul a : (OqSL ℂ q n).1 ⊗[ℂ] (OqSL ℂ q n).1) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h := FDComod.act_comp_act π'.toLinearMap (pivot q n).toLinearMap X
  rw [h2, FDComod.act_counit] at h
  have hinj : Function.Injective (pivotMap X) := fun v w hvw => by
    have hv := LinearMap.congr_fun h v
    have hw := LinearMap.congr_fun h w
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hv hw
    rw [← hv, ← hw]
    exact congrArg _ hvw
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

end VerlindeSL
