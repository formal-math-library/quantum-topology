/-
The dual of the vector representation of `SL₃` in `Rep_q(G)`.
-/
import Canon.QuantumGroup.LusztigRepDual
import Canon.Lemmas.QuantumGroup.LusztigRep.Sl3Vector
import Canon.Lemmas.QuantumGroup.Nat3DualRMatrix
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The dual of the vector representation of `SL₃`

Let `ε_0, ε_1, ε_2` be the coordinate forms on `k³`, the dual object of the vector representation
of `SL₃`.  In the basis `y₀ = q² ε_2`, `y₁ = -q ε_1`, `y₂ = ε_0` the contragredient action is
the natural one with the two indices exchanged: the divided powers and the projections onto the
graded pieces are the matrices `WeightData.dual3E`, `WeightData.dual3F`, `WeightData.dual3W`
(`LusztigRep.sl3VectorDual_rho_E`, `LusztigRep.sl3VectorDual_rho_F`,
`LusztigRep.sl3VectorDual_proj`).

* `WeightData.finsum_smul_braidConj_F_tmul_E_nat3_dual3`: a factor `∑_n c n • T_w(F_i^(n)) ⊗
  T_w(E_i^(n))` on the natural module and its dual is `c 0 • 1 + c 1 • T_w(F_i) ⊗ T_w(E_i)`.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace WeightData

variable {R : Type*} [CommRing R]

/-- A sum `∑_n c n • T_w(F_i^(n)) ⊗ T_w(E_i^(n))` of root vectors on the natural module of
quantum `sl₃` and its dual: the terms `n ≥ 2` vanish. -/
theorem finsum_smul_braidConj_F_tmul_E_nat3_dual3 (c : ℕ → R) (u : Rˣ) (w : List (Fin 2))
    (i : Fin 2) :
    ∑ᶠ n : ℕ, c n •
        (braidConj (fun _ => u) (nat3E R) (nat3F R) (nat3W R) w (nat3F R i n) ⊗ₜ[R]
          braidConj (fun _ => u) (dual3E R) (dual3F R) (dual3W R) w (dual3E R i n)) =
      c 0 • 1 + c 1 •
        (braidConj (fun _ => u) (nat3E R) (nat3F R) (nat3W R) w (nat3F R i 1) ⊗ₜ[R]
          braidConj (fun _ => u) (dual3E R) (dual3F R) (dual3W R) w (dual3E R i 1)) := by
  rw [finsum_nat_eq_sum_range _ 2 fun n hn => by
    rw [nat3F_of_two_le R i hn, braidConj_nat3_zero, TensorProduct.zero_tmul, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one, show nat3F R i 0 = 1 from rfl,
    show dual3E R i 0 = 1 from rfl, braidConj_nat3_one, braidConj_dual3, braidConj_nat3_one,
    ← Algebra.TensorProduct.one_def]

end WeightData

namespace LusztigRep

open ReductiveDatum WeightData

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The basis `y₀ = q² ε_2`, `y₁ = -q ε_1`, `y₂ = ε_0` of the linear forms on `k³`, as an
equivalence `x ↦ ∑ x_b y_b`. -/
noncomputable def sl3DualEquiv : (Fin 3 → k) ≃ₗ[k] Module.Dual k (Fin 3 → k) :=
  (LinearEquiv.piCongrRight fun b => LinearEquiv.smulOfUnit (![q ^ 2, -q, 1] b)) ≪≫ₗ
    LinearEquiv.funCongrLeft k k Fin.revPerm ≪≫ₗ dotProductEquiv k (Fin 3)

/-- The values of the linear form `∑ x_b y_b`. -/
theorem sl3DualEquiv_apply (x v : Fin 3 → k) :
    sl3DualEquiv k q x v =
      x 2 * v 0 - (q : k) * x 1 * v 1 + (q : k) ^ 2 * x 0 * v 2 := by
  simp [sl3DualEquiv, dotProduct, Fin.sum_univ_three, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Fin.revPerm_apply, LinearEquiv.smulOfUnit, Units.smul_def]
  ring

/-- The identification of the endomorphisms of the dual with matrices in the basis
`y₀, y₁, y₂`. -/
noncomputable def sl3DualAlgEquiv :
    Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Module.Dual k (Fin 3 → k)) :=
  Matrix.toLinAlgEquiv'.trans ((sl3DualEquiv k q).conjAlgEquiv k)

/-- The endomorphism of a matrix `M` sends `∑ x_b y_b` to `∑ (M x)_b y_b`. -/
theorem sl3DualAlgEquiv_apply (M : Matrix (Fin 3) (Fin 3) k) (x : Fin 3 → k) :
    sl3DualAlgEquiv k q M (sl3DualEquiv k q x) = sl3DualEquiv k q (M.mulVec x) := by
  simp [sl3DualAlgEquiv, LinearEquiv.conjAlgEquiv_apply]

/-- The action of `K_μ` on the vector representation of `SL₃` is its diagonal matrix. -/
theorem sl3Vector_rho_K (μ : (Fin 2 → ℤ) →+ ℤ) :
    (sl3Vector k q).ρ (RestrictedUq.K sl3.latticeDatum k q μ) =
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (sl3Torus q μ) :=
  congrArg (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
    (sl3VectorMatrixRep_K k q μ)

/-- The divided powers `E_i^(n)` on the dual of the vector representation of `SL₃`. -/
theorem sl3VectorDual_rho_E (i : Fin 2) (n : ℕ) :
    (sl3Vector k q).dual.ρ (RestrictedUq.E sl3.latticeDatum k q i n) =
      sl3DualAlgEquiv k q (dual3E k i n) := by
  change (RestrictedUq.contragredient (sl3Vector k q).ρ
    (RestrictedUq.E sl3.latticeDatum k q i n) : Module.End k (Module.Dual k (Fin 3 → k))) =
      sl3DualAlgEquiv k q (dual3E k i n)
  match n with
  | 0 =>
    rw [RestrictedUq.E_zero, map_one, show dual3E k i 0 = 1 from rfl, map_one]
  | n + 2 =>
    refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
    rw [show dual3E k i (n + 2) = 0 from rfl, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
    rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_E, MulOpposite.unop_op,
      map_smul, LinearMap.smul_apply, map_mul, sl3Vector_rho_E,
      show nat3E k i (n + 2) = 0 from rfl, map_zero, zero_mul, LinearMap.zero_apply, smul_zero,
      map_zero]
  | 1 =>
    refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := (sl3DualEquiv k q).surjective f
    rw [sl3DualAlgEquiv_apply]
    rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_E, MulOpposite.unop_op,
      map_smul, LinearMap.smul_apply, map_mul, map_pow, pow_one, pow_one, sl3Vector_rho_E, sl3Vector_rho_K,
      sl3Torus_neg_root, ← map_mul, Matrix.toLinAlgEquiv'_apply]
    fin_cases i <;>
      simp [sl3DualEquiv_apply, dual3E, nat3E, Sl3Vector.Kinv, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_three, Matrix.single] <;>
      ring

/-- The divided powers `F_i^(n)` on the dual of the vector representation of `SL₃`. -/
theorem sl3VectorDual_rho_F (i : Fin 2) (n : ℕ) :
    (sl3Vector k q).dual.ρ (RestrictedUq.F sl3.latticeDatum k q i n) =
      sl3DualAlgEquiv k q (dual3F k i n) := by
  change (RestrictedUq.contragredient (sl3Vector k q).ρ
    (RestrictedUq.F sl3.latticeDatum k q i n) : Module.End k (Module.Dual k (Fin 3 → k))) =
      sl3DualAlgEquiv k q (dual3F k i n)
  match n with
  | 0 =>
    rw [RestrictedUq.F_zero, map_one, show dual3F k i 0 = 1 from rfl, map_one]
  | n + 2 =>
    refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
    rw [show dual3F k i (n + 2) = 0 from rfl, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
    rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op,
      map_smul, LinearMap.smul_apply, map_mul, sl3Vector_rho_F,
      show nat3F k i (n + 2) = 0 from rfl, map_zero, mul_zero, LinearMap.zero_apply, smul_zero,
      map_zero]
  | 1 =>
    refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := (sl3DualEquiv k q).surjective f
    rw [sl3DualAlgEquiv_apply]
    rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op,
      map_smul, LinearMap.smul_apply, map_mul, map_pow, pow_one, pow_one, sl3Vector_rho_F, sl3Vector_rho_K,
      sl3Torus_root, ← map_mul, Matrix.toLinAlgEquiv'_apply]
    fin_cases i <;>
      simp [sl3DualEquiv_apply, dual3F, nat3F, Sl3Vector.K, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.single] <;>
      simp [Matrix.vecHead, Matrix.vecTail]
    · linear_combination x 1 * v 0 * q.mul_inv
    · linear_combination (q : k) * x 0 * v 1 * q.mul_inv

/-- The basis form `y_b` has the degree of the natural vector `x_b` with the two coordinates
exchanged. -/
theorem sl3DualEquiv_single_mem (b : Fin 3) :
    sl3DualEquiv k q (Pi.single b 1) ∈
      (sl3Vector k q).dual.weight (Sl3Vector.weightCoord b ∘ Fin.rev) := by
  intro y hy v hv
  have h : ∀ j : Fin 3, Sl3Vector.weightCoord j = -(Sl3Vector.weightCoord b ∘ Fin.rev) →
      v j = 0 := fun j hj => hv j fun h => hy (h.symm.trans hj)
  rw [sl3DualEquiv_apply]
  fin_cases b
  · simp [h 2 (by decide)]
  · simp [h 1 (by decide)]
  · simp [h 0 (by decide)]

/-- The projections of the dual of the vector representation of `SL₃` onto its graded
pieces. -/
theorem sl3VectorDual_proj (x : Fin 2 → ℤ) :
    (sl3Vector k q).dual.proj x = sl3DualAlgEquiv k q (dual3W k x) := by
  refine ((Pi.basisFun k (Fin 3)).map (sl3DualEquiv k q)).ext fun b => ?_
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  refine Eq.trans ?_ (sl3DualAlgEquiv_apply k q (dual3W k x) (Pi.single b 1)).symm
  rw [dual3W, Sl3Vector.nat3W_eq_diagonal, Matrix.mulVec_single_one]
  have hrev : Sl3Vector.weightCoord b = x ∘ Fin.rev ↔
      Sl3Vector.weightCoord b ∘ Fin.rev = x := by
    constructor
    · intro h
      funext j
      simp [h]
    · intro h
      funext j
      simp [← h]
  by_cases h : Sl3Vector.weightCoord b ∘ Fin.rev = x
  · rw [← h]
    refine ((sl3Vector k q).dual.proj_of_mem (sl3DualEquiv_single_mem k q b)).trans
      (congrArg (sl3DualEquiv k q) ?_)
    funext a
    rw [Matrix.col_apply, Matrix.diagonal_apply, Pi.single_apply]
    split_ifs with h1 h2
    · rfl
    · exact absurd (by rw [h1]; funext j; simp) h2
    · rfl
  · refine ((sl3Vector k q).dual.proj_of_mem_of_ne (sl3DualEquiv_single_mem k q b) h).trans
      ((map_zero (sl3DualEquiv k q)).symm.trans (congrArg (sl3DualEquiv k q) ?_))
    funext a
    rw [Matrix.col_apply, Matrix.diagonal_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (hrev.mp (h1 ▸ h2)) h
    · rfl
    · rfl

/-- The projections of the dual of the vector representation of `SL₃` onto the pieces of given
coroot coordinates. -/
theorem sl3VectorDual_finsum_proj_eq :
    (fun μ : Fin 2 → ℤ =>
        ∑ᶠ x ∈ {x : Fin 2 → ℤ | ∀ i, sl3.coroot i x = μ i}, (sl3Vector k q).dual.proj x) =
      fun μ => sl3DualAlgEquiv k q (dual3W k μ) := by
  funext μ
  have h : {x : Fin 2 → ℤ | ∀ i, sl3.coroot i x = μ i} = {μ} := by
    ext x
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  exact ((congrArg (fun s : Set (Fin 2 → ℤ) => ∑ᶠ x ∈ s, (sl3Vector k q).dual.proj x) h).trans
    finsum_mem_singleton).trans (sl3VectorDual_proj k q μ)

/-- The action of a tensor of matrices on `e ⊗ y`, for the bases of the vector representation
and of its dual. -/
theorem endTensorEnd_congr_sl3DualAlgEquiv_tmul (M N : Matrix (Fin 3) (Fin 3) k)
    (x y : Fin 3 → k) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := Fin 3 → k)
        (N := Module.Dual k (Fin 3 → k))
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (sl3DualAlgEquiv k q) (M ⊗ₜ[k] N))
        (x ⊗ₜ[k] sl3DualEquiv k q y) =
      M.mulVec x ⊗ₜ[k] sl3DualEquiv k q (N.mulVec y) := by
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]
  congr 1
  exact sl3DualAlgEquiv_apply k q N y

/-- The values of `1 - c (E₁₀ ⊗ E₁₂ + E₂₁ ⊗ E₀₁ - d E₂₀ ⊗ E₀₂)` on the tensor product of the
vector representation of `SL₃` and its dual. -/
theorem endTensorEnd_congr_sl3DualAlgEquiv_one_sub (c d : k) (x y : Fin 3 → k) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := Fin 3 → k)
        (N := Module.Dual k (Fin 3 → k))
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (sl3DualAlgEquiv k q)
          (1 - c • (Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 1 2 1 +
            Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 0 1 1 -
            d • (Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1))))
        (x ⊗ₜ[k] sl3DualEquiv k q y) =
      x ⊗ₜ[k] sl3DualEquiv k q y - c •
        ((Matrix.single 1 0 (1 : k)).mulVec x ⊗ₜ[k]
            sl3DualEquiv k q ((Matrix.single 1 2 (1 : k)).mulVec y) +
          (Matrix.single 2 1 (1 : k)).mulVec x ⊗ₜ[k]
            sl3DualEquiv k q ((Matrix.single 0 1 (1 : k)).mulVec y) -
          d • ((Matrix.single 2 0 (1 : k)).mulVec x ⊗ₜ[k]
            sl3DualEquiv k q ((Matrix.single 0 2 (1 : k)).mulVec y))) := by
  simp only [map_sub, map_smul, map_add, map_one, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, endTensorEnd_congr_sl3DualAlgEquiv_tmul]

end LusztigRep

end QuantumGroup
