import Canon.Models.QuantumSl2.Defs
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

theorem q2_mul_qm2 : ((q ^ 2 : kˣ) : k) * ((q ^ (-2 : ℤ) : kˣ) : k) = 1 := by
  rw [← Units.val_mul, ← zpow_natCast, ← zpow_add]; simp

theorem qm2_mul_q2 : ((q ^ (-2 : ℤ) : kˣ) : k) * ((q ^ 2 : kˣ) : k) = 1 := by
  rw [mul_comm, q2_mul_qm2]

theorem E_mul_Kinv : (gen .E * gen .Kinv : U q) = ((q ^ 2 : kˣ) : k) • (gen .Kinv * gen .E) := by
  calc (gen .E * gen .Kinv : U q) = gen .Kinv * (gen .K * gen .E) * gen .Kinv := by
        rw [← mul_assoc, Kinv_mul_K, one_mul]
    _ = ((q ^ 2 : kˣ) : k) • (gen .Kinv * gen .E) := by
        rw [K_mul_E, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

theorem Kinv_mul_K_assoc (x : U q) : gen .Kinv * (gen .K * x) = x := by
  rw [← mul_assoc, Kinv_mul_K, one_mul]

theorem neg_mul_U (x y : U q) : -x * y = -(x * y) := neg_mul x y

theorem mul_neg_U (x y : U q) : x * -y = -(x * y) := mul_neg x y

theorem smul_neg_U (c : k) (x : U q) : c • -x = -(c • x) := smul_neg c x

theorem neg_inj_U (x y : U q) : -x = -y ↔ x = y := neg_inj

theorem neg_mul_neg_U (x y : U q) : -x * -y = x * y := neg_mul_neg x y

variable (q) in
/-- The coproduct `Δ` of `U_q(sl₂)`. -/
def comulAlgHom : U q →ₐ[k] U q ⊗[k] U q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (comulGen q), by
    rintro _ _ ⟨⟩
    · simp [comulGen, Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv,
        Algebra.TensorProduct.one_def]
    · simp [comulGen, Algebra.TensorProduct.tmul_mul_tmul, Kinv_mul_K,
        Algebra.TensorProduct.one_def]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_E, tmul_smul, ← smul_tmul',
        smul_add]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_F, K_mul_Kinv, Kinv_mul_K,
        tmul_smul, ← smul_tmul', smul_add]
    · simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, comulGen]
      have key : ((gen .E : U q) ⊗ₜ[k] (gen .K : U q) + (1 : U q) ⊗ₜ[k] (gen .E : U q)) *
          ((gen .F : U q) ⊗ₜ[k] (1 : U q) + (gen .Kinv : U q) ⊗ₜ[k] (gen .F : U q)) -
          ((gen .F : U q) ⊗ₜ[k] (1 : U q) + (gen .Kinv : U q) ⊗ₜ[k] (gen .F : U q)) *
            ((gen .E : U q) ⊗ₜ[k] (gen .K : U q) + (1 : U q) ⊗ₜ[k] (gen .E : U q)) =
          (gen .E * gen .F - gen .F * gen .E : U q) ⊗ₜ[k] (gen .K : U q) +
            (gen .Kinv : U q) ⊗ₜ[k] (gen .E * gen .F - gen .F * gen .E : U q) := by
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          E_mul_Kinv, K_mul_F, smul_tmul', tmul_smul, smul_smul, qm2_mul_q2, one_smul,
          tmul_sub, sub_tmul]
        abel
      rw [key, smul_add, smul_tmul', ← tmul_smul, E_F_comm, tmul_sub, sub_tmul]
      abel⟩

/-- The counit `ε` of `U_q(sl₂)`. -/
def counitAlgHom : U q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k counitGen, by
    rintro _ _ ⟨⟩ <;> simp [counitGen]⟩

variable (q) in
/-- The antipode `S : U → Uᵐᵒᵖ` of `U_q(sl₂)`. -/
def antipodeAlgHom : U q →ₐ[k] (U q)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (antipodeGen q), by
    rintro _ _ ⟨⟩ <;> apply MulOpposite.unop_injective
    · simp [antipodeGen, K_mul_Kinv]
    · simp [antipodeGen, Kinv_mul_K]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen, MulOpposite.unop_smul,
        MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [neg_mul_U, mul_neg_U, smul_neg_U, neg_inj_U]
      conv_lhs => rw [E_mul_Kinv]
      rw [smul_mul_assoc, mul_assoc]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen, MulOpposite.unop_smul,
        MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [neg_mul_U, mul_neg_U, smul_neg_U, neg_inj_U, Kinv_mul_K_assoc, K_mul_F, smul_mul_assoc,
        mul_assoc, K_mul_Kinv, mul_one]
    · simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, antipodeGen,
        MulOpposite.unop_smul, MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [neg_mul_neg_U, neg_mul_neg_U]
      have h1 : (gen .K * gen .F * (gen .E * gen .Kinv) : U q) = gen .F * gen .E := by
        rw [K_mul_F, E_mul_Kinv, smul_mul_smul_comm, qm2_mul_q2, one_smul, mul_assoc,
          ← mul_assoc (gen .K), K_mul_Kinv, one_mul]
      have h2 : (gen .E * gen .Kinv * (gen .K * gen .F) : U q) = gen .E * gen .F := by
        rw [mul_assoc, Kinv_mul_K_assoc]
      rw [h1, h2, ← neg_sub (gen .E * gen .F : U q), smul_neg, E_F_comm, neg_sub]⟩

theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : U q →ₐ[k] A}
    (h : ∀ g', f (gen g') = g (gen g')) : f = g :=
  RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext h))

/-- `U_q(sl₂)` is a bialgebra: coassociativity and counitality hold on generators. -/
instance bialgebra : Bialgebra k (U q) :=
  Bialgebra.ofAlgHom (comulAlgHom q) counitAlgHom
    (algHom_ext fun g => by
      cases g <;> simp [comulAlgHom, comulGen, Algebra.TensorProduct.one_def, tmul_add, add_tmul,
        add_assoc])
    (algHom_ext fun g => by cases g <;> simp [comulAlgHom, comulGen, counitAlgHom, counitGen])
    (algHom_ext fun g => by cases g <;> simp [comulAlgHom, comulGen, counitAlgHom, counitGen])

variable (q) in
/-- The natural representation on generators. -/
def natGen : Gen → Matrix (Fin 2) (Fin 2) k
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; 1, 0]
  | .K => !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]
  | .Kinv => !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)]

variable (q) in
/-- The natural two-dimensional representation of `U_q(sl₂)`. -/
def natRep : U q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (natGen q), by
    have h0 : (q : k) ≠ 0 := q.ne_zero
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_sub, map_one, FreeAlgebra.lift_ι_apply, natGen] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h0] <;> field_simp⟩

theorem natRep_gen (g : Gen) : natRep q (gen g) = natGen q g := by
  simp [natRep]

/-- `U_q(sl₂)` is not commutative, at every unit `q`. -/
theorem E_mul_F_ne : (gen .E * gen .F : U q) ≠ gen .F * gen .E := by
  intro h
  have := congrArg (fun x => natRep q x 0 0) h
  simp [natRep_gen, natGen, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- `U_q(sl₂)` is not cocommutative when `q² ≠ 1`: `Δ E` differs from its flip. -/
theorem comm_comul_E_ne (hq : (q : k) ^ 2 ≠ 1) :
    TensorProduct.comm k (U q) (U q) (Coalgebra.comul (gen .E)) ≠ Coalgebra.comul (gen .E) := by
  intro h
  let m : U q ⊗[k] U q →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map (natRep q).toLinearMap (natRep q).toLinearMap
  have := congrArg (fun x => m x 0 1) h
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  simp [m, Coalgebra.comul, comulAlgHom, comulGen, natRep_gen, natGen] at this
  apply hq
  field_simp at this
  exact this

end UqSl2
