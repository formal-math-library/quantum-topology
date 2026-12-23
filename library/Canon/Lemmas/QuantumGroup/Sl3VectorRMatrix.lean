/-
The R-matrix, the braiding and the twist of the vector module of the restricted quantum group of
type `A₂`, along both reduced words of the longest element.
-/
import Canon.Lemmas.QuantumGroup.Sl3VectorRestricted
import Canon.Lemmas.QuantumGroup.WeightBraidingMap
import Canon.Lemmas.QuantumGroup.Nat3RMatrix
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumInvariant.Sl3Module

/-!
# The vector module of quantum `𝔰𝔩₃` at any parameter: R-matrix, braiding, twist

Let `s` be a unit of a commutative ring `B` and `q = s ^ 3`.  On the vector module
`Sl3Vector.restrictedAction B (s ^ 3)` of the restricted quantum group of type `A₂`, with basis
`e_0, e_1, e_2`, the product formula `RestrictedUq.rMatrixAlong` is computed along every reduced
word `w` of the longest element of the Weyl group, that is, along `0, 1, 0` and along `1, 0, 1`
(`CartanDatum.isLongestWord_typeA_two_iff`):

* `rMatrixAlong_restrictedAction`: it is the image of the matrix
  `D (1 + (q - q⁻¹) (E₀₁ ⊗ E₁₀ + E₀₂ ⊗ E₂₀ + E₁₂ ⊗ E₂₁))`, the same for both words, which is the
  standard R-matrix `s⁻¹ (q ∑ E_aa ⊗ E_aa + ∑_{a ≠ b} E_aa ⊗ E_bb + (q - q⁻¹) ∑_{a < b} E_ab ⊗ E_ba)`
  (`cartan_nat3_mul_eq`);
* `endTensorEnd_rMatrixAlong_restrictedAction_single`, `braiding_restrictedAction_single`: the
  values on the basis of the tensor square;
* `twist_restrictedAction`: the twist is the scalar `s ^ 8 = q^(8/3)`;
* `braidConjugate_restrictedAction_one`, `braidConjugate_restrictedAction_E_single_zero`:
  conjugation by the braid elements fixes the identity, and `e_0` is killed by the root vectors
  of both words.
* `weightProj_restrictedAction`, `finite_support_weightProj_restrictedAction`: the weight
  projections are the coordinate projections `WeightData.nat3W`, finitely many of them non-zero.
-/

namespace QuantumGroup

namespace CartanDatum

/-- In type `A₂` the scaled form is `2 x₀ y₀ + x₀ y₁ + x₁ y₀ + 2 x₁ y₁`: three times the form
with `(ϖ₁, ϖ₁) = 2 / 3` and `(ϖ₁, ϖ₂) = 1 / 3`. -/
theorem scaledWeightForm_typeA_two (x y : Fin 2 → ℤ) :
    (typeA 2).scaledWeightForm x y = 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have hd : ∀ i, (typeA 2).d i = 1 := fun _ => rfl
  simp [scaledWeightForm, dotProduct, Matrix.mulVec, hc, hd, Matrix.adjugate_fin_two,
    Fin.sum_univ_two]
  ring

end CartanDatum

namespace Sl3Vector

open TensorProduct WeightData CartanDatum

variable (B : Type*) [CommRing B] (s : Bˣ)

section WeightProj

variable (ζ : Bˣ)

/-- The weight projections of the vector module are the coordinate projections `nat3W`. -/
theorem weightProj_restrictedAction (y : Fin 2 → ℤ) :
    RestrictedUq.weightProj (restrictedAction B ζ) y = Matrix.toLin' (nat3W B y) := by
  rw [RestrictedUq.weightProj, dif_pos (isCompl_weightSpace B ζ y)]
  exact projection_eq_of_projections
    (fun y => RestrictedUq.weightSpace (restrictedAction B ζ) y)
    (fun y => Matrix.toLin' (nat3W B y)) nat3Weights (toLin'_nat3W_mem_weightSpace B ζ)
    (toLin'_nat3W_of_mem_weightSpace B ζ) (toLin'_nat3W_toLin'_nat3W_of_ne B) (sum_toLin'_nat3W B)
    y _

/-- The vector module of quantum `sl₃` has finitely many weights. -/
theorem finite_support_weightProj_restrictedAction :
    (Function.support (RestrictedUq.weightProj (restrictedAction B ζ))).Finite := by
  refine nat3Weights.finite_toSet.subset fun y hy => ?_
  by_contra h
  exact hy (by rw [weightProj_restrictedAction, nat3W_of_notMem B h, map_zero])

end WeightProj

/-- The scaled form on the weights of the basis vectors of the vector module of quantum `sl₃`:
`2` on equal weights and `-1` on different ones, three times `(ε_a, ε_b) = δ_ab - 1 / 3`. -/
theorem scaledWeightForm_weightCoord (a b : Fin 3) :
    (typeA 2).scaledWeightForm (weightCoord a) (weightCoord b) = if a = b then 2 else -1 := by
  rw [scaledWeightForm_typeA_two]
  fin_cases a <;> fin_cases b <;> simp [weightCoord]

/-- The parameters `q_i = q ^ d i` of type `A₂` at `q = s ^ 3`. -/
theorem qRoot_typeA_two (i : Fin 2) :
    (s ^ (typeA 2).index) ^ (typeA 2).d i = s ^ 3 := by
  have hd : (typeA 2).d i = 1 := rfl
  rw [QuantumInvariant.index_typeA_two, hd, pow_one]
  rfl

/-- The product formula on the tensor square of the vector module of the restricted quantum group
of type `A₂` at `q = s ^ 3`, along either reduced word of the longest element: the image of the
matrix `D (1 + (q - q⁻¹) (E₀₁ ⊗ E₁₀ + E₀₂ ⊗ E₂₀ + E₁₂ ⊗ E₂₁))`, with the diagonal factor
`D`. -/
theorem rMatrixAlong_restrictedAction {w : List (Fin 2)} (hw : (typeA 2).IsLongestWord w) :
    RestrictedUq.rMatrixAlong (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedAction B (s ^ (typeA 2).index)) w =
      Algebra.TensorProduct.congr
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        ((∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ),
            ((s ^ (typeA 2).scaledWeightForm x.1 x.2 : Bˣ) : B) •
              (nat3W B x.1 ⊗ₜ[B] nat3W B x.2)) *
          (1 + (((s ^ 3 : Bˣ) : B) - (((s ^ 3)⁻¹ : Bˣ) : B)) •
            (Matrix.single 0 1 1 ⊗ₜ[B] Matrix.single 1 0 1 +
              Matrix.single 0 2 1 ⊗ₜ[B] Matrix.single 2 0 1 +
              Matrix.single 1 2 1 ⊗ₜ[B] Matrix.single 2 1 1))) := by
  have hE : (fun (i : Fin 2) (n : ℕ) => restrictedAction B (s ^ (typeA 2).index)
      (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i n)) =
      fun i n => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (nat3E B i n) := by
    funext i n
    rw [restrictedAction_apply, restrictedRep_E]
    rfl
  have hF : (fun (i : Fin 2) (n : ℕ) => restrictedAction B (s ^ (typeA 2).index)
      (RestrictedUq.F (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i n)) =
      fun i n => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (nat3F B i n) := by
    funext i n
    rw [restrictedAction_apply, restrictedRep_F]
    rfl
  have hP : RestrictedUq.weightProj (restrictedAction B (s ^ (typeA 2).index)) =
      fun μ => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (nat3W B μ) := by
    funext μ
    rw [weightProj_restrictedAction]
    rfl
  have hv : (fun i : Fin 2 => (s ^ (typeA 2).index) ^ (typeA 2).d i) = fun _ => s ^ 3 :=
    funext (qRoot_typeA_two B s)
  rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hE, hF, hP, hv, ← map_rMatrix,
    rMatrix_nat3_eq _ _ ((isLongestWord_typeA_two_iff w).mp hw)]

/-- On the tensor square of the vector module of quantum `sl₃` the R-matrix along either reduced
word of the longest element is the product formula along that word. -/
theorem rMatrix_restrictedAction {w : List (Fin 2)} (hw : (typeA 2).IsLongestWord w) :
    RestrictedUq.rMatrix (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedAction B (s ^ (typeA 2).index)) w =
      RestrictedUq.rMatrixAlong (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedAction B (s ^ (typeA 2).index)) w :=
  RestrictedUq.rMatrix_eq_rMatrixAlong s _ _ hw

/-- The image of a pure tensor of matrices acts on a pure tensor of vectors factor by factor. -/
theorem endTensorEnd_congr_toLinAlgEquiv'_tmul (X Y : Matrix (Fin 3) (Fin 3) B) (u v : Fin 3 → B) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := Fin 3 → B) (N := Fin 3 → B)
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (X ⊗ₜ[B] Y)) (u ⊗ₜ[B] v) = (X.mulVec u) ⊗ₜ[B] (Y.mulVec v) := by
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  rfl

/-- The diagonal factor `∑ χ(x, y) P_x ⊗ P_y` of the vector module of quantum `sl₃` multiplies
the tensor of two basis vectors by the value of `χ` at their weights. -/
theorem endTensorEnd_cartan_nat3_single (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → B) (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := Fin 3 → B) (N := Fin 3 → B)
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ), χ x.1 x.2 • (nat3W B x.1 ⊗ₜ[B] nat3W B x.2)))
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      χ (weightCoord a) (weightCoord b) •
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) := by
  rw [cartan_nat3]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    endTensorEnd_congr_toLinAlgEquiv'_tmul, Matrix.single_mulVec_eq]
  fin_cases a <;> fin_cases b <;> simp [weightCoord]

/-- The factor `1 + c (E₀₁ ⊗ E₁₀ + E₀₂ ⊗ E₂₀ + E₁₂ ⊗ E₂₁)` on the tensor of two basis vectors of
the vector module of quantum `sl₃`: `e_a ⊗ e_b ↦ e_a ⊗ e_b + c e_b ⊗ e_a` for `b < a`, and
`e_a ⊗ e_b ↦ e_a ⊗ e_b` otherwise. -/
theorem endTensorEnd_one_add_smul_nat3_single (c : B) (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := Fin 3 → B) (N := Fin 3 → B)
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (1 + c •
            (Matrix.single 0 1 1 ⊗ₜ[B] Matrix.single 1 0 1 +
              Matrix.single 0 2 1 ⊗ₜ[B] Matrix.single 2 0 1 +
              Matrix.single 1 2 1 ⊗ₜ[B] Matrix.single 2 1 1)))
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      (Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B) +
        (if b < a then c else 0) •
          ((Pi.single b 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single a 1 : Fin 3 → B)) := by
  simp only [map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, endTensorEnd_congr_toLinAlgEquiv'_tmul, Matrix.single_mulVec_eq]
  fin_cases a <;> fin_cases b <;> simp

/-- **The R-matrix of the vector module of quantum `sl₃`.**  On the tensor square of the vector
module of the restricted quantum group of type `A₂` at `q = s ^ 3`, the product formula along
either reduced word of the longest element is
`e_a ⊗ e_b ↦ s⁻¹ (q^δ_ab e_a ⊗ e_b + [b < a] (q - q⁻¹) e_b ⊗ e_a)`. -/
theorem endTensorEnd_rMatrixAlong_restrictedAction_single {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := Fin 3 → B) (N := Fin 3 → B)
        (RestrictedUq.rMatrixAlong (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedAction B (s ^ (typeA 2).index)) w)
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      ((s⁻¹ : Bˣ) : B) •
        ((if a = b then (s : B) ^ 3 else 1) •
            ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) +
          (if b < a then (s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3 else 0) •
            ((Pi.single b 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single a 1 : Fin 3 → B))) := by
  have hD := fun a b : Fin 3 => endTensorEnd_cartan_nat3_single B
    (fun x y => ((s ^ (typeA 2).scaledWeightForm x y : Bˣ) : B)) a b
  beta_reduce at hD
  rw [rMatrixAlong_restrictedAction B s hw, map_mul, map_mul, Module.End.mul_apply,
    endTensorEnd_one_add_smul_nat3_single, map_add, map_smul, hD, hD,
    scaledWeightForm_weightCoord, scaledWeightForm_weightCoord]
  have h := s.inv_mul
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp only [if_neg hab.ne, if_neg hab.ne', if_neg hab.not_gt, zero_smul, add_zero, one_smul,
      zpow_neg, zpow_one]
  · simp only [if_true, lt_irrefl, if_false, zero_smul, add_zero, smul_smul, zero_mul]
    congr 1
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
    linear_combination (-(s : B) ^ 2) * h
  · simp only [if_neg hab.ne, if_neg hab.ne', if_pos hab, one_smul, zpow_neg, zpow_one, smul_add,
      smul_smul, Units.val_pow_eq_pow_val, ← inv_pow]
    congr 2
    ring

/-- The pivot `K_{2ρ}` acts on the vector module of quantum `sl₃` at `q = s ^ 3` by the diagonal
matrix with entries `q²`, `1`, `q⁻²`. -/
theorem restrictedRep_K_twoRho :
    restrictedRep B (s ^ (typeA 2).index)
        (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index)
          (typeA 2).twoRho) =
      (s : B) ^ 6 • Matrix.single 0 0 1 + Matrix.single 1 1 1 +
        ((s⁻¹ : Bˣ) : B) ^ 6 • Matrix.single 2 2 1 := by
  rw [restrictedRep_K, QuantumInvariant.twoRho_typeA_two, QuantumInvariant.index_typeA_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [torus, torusExp, Matrix.single, Matrix.diagonal] <;>
    ring

/-- The standard R-matrix of the vector representation of quantum `sl₃` at `q = s ^ 3`:
`s⁻¹ (q ∑ E_aa ⊗ E_aa + ∑_{a ≠ b} E_aa ⊗ E_bb + (q - q⁻¹) ∑_{a < b} E_ab ⊗ E_ba)` is the
diagonal factor times `1 + (q - q⁻¹) ∑_{a < b} E_ab ⊗ E_ba`. -/
theorem cartan_nat3_mul_eq :
    (∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ),
        ((s ^ (typeA 2).scaledWeightForm x.1 x.2 : Bˣ) : B) •
          (nat3W B x.1 ⊗ₜ[B] nat3W B x.2)) *
      (1 + (((s ^ 3 : Bˣ) : B) - (((s ^ 3)⁻¹ : Bˣ) : B)) •
        (Matrix.single 0 1 1 ⊗ₜ[B] Matrix.single 1 0 1 +
          Matrix.single 0 2 1 ⊗ₜ[B] Matrix.single 2 0 1 +
          Matrix.single 1 2 1 ⊗ₜ[B] Matrix.single 2 1 1)) =
    ((s⁻¹ : Bˣ) : B) • ((s : B) ^ 3 • (Matrix.single 0 0 1 ⊗ₜ[B] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[B] Matrix.single 1 1 1 +
        Matrix.single 2 2 1 ⊗ₜ[B] Matrix.single 2 2 1) +
      (Matrix.single 0 0 1 ⊗ₜ[B] Matrix.single 1 1 1 +
        Matrix.single 0 0 1 ⊗ₜ[B] Matrix.single 2 2 1 +
        Matrix.single 1 1 1 ⊗ₜ[B] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[B] Matrix.single 2 2 1 +
        Matrix.single 2 2 1 ⊗ₜ[B] Matrix.single 0 0 1 +
        Matrix.single 2 2 1 ⊗ₜ[B] Matrix.single 1 1 1) +
      ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) • (Matrix.single 0 1 1 ⊗ₜ[B] Matrix.single 1 0 1 +
        Matrix.single 0 2 1 ⊗ₜ[B] Matrix.single 2 0 1 +
        Matrix.single 1 2 1 ⊗ₜ[B] Matrix.single 2 1 1)) := by
  have hC := cartan_nat3 B (fun x y => ((s ^ (typeA 2).scaledWeightForm x y : Bˣ) : B))
  beta_reduce at hC
  have hw0 : (![1, 0] : Fin 2 → ℤ) = weightCoord 0 := rfl
  have hw1 : (![-1, 1] : Fin 2 → ℤ) = weightCoord 1 := rfl
  have hw2 : (![0, -1] : Fin 2 → ℤ) = weightCoord 2 := rfl
  rw [hC, hw0, hw1, hw2]
  simp only [scaledWeightForm_weightCoord]
  have h := s.inv_mul
  simp only [mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add]
  simp [-Matrix.smul_single]
  clear hC
  match_scalars <;> first | ring1 | linear_combination (-(s : B) ^ 2) * h

/-- **The twist of the vector module of quantum `sl₃`.**  On the vector module of the restricted
quantum group of type `A₂` at `q = s ^ 3`, the twist along either reduced word of the longest
element is the scalar `s ^ 8 = q^(8/3)`, the value `q^(x, x + 2ρ)` at the highest weight `x`. -/
theorem twist_restrictedAction {w : List (Fin 2)} (hw : (typeA 2).IsLongestWord w) :
    RestrictedUq.twist (typeA 2) s (restrictedAction B (s ^ (typeA 2).index)) w =
      (s : B) ^ 8 • (1 : Module.End B (Fin 3 → B)) := by
  have hK : restrictedAction B (s ^ (typeA 2).index)
      (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index)
        (typeA 2).twoRho) ⊗ₜ[B] (1 : Module.End B (Fin 3 → B)) =
      Algebra.TensorProduct.congr
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (((s : B) ^ 6 • Matrix.single 0 0 1 + Matrix.single 1 1 1 +
          ((s⁻¹ : Bˣ) : B) ^ 6 • Matrix.single 2 2 1) ⊗ₜ[B] 1) := by
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one,
      restrictedAction_apply, restrictedRep_K_twoRho]
    rfl
  have h8 : (s : B) ^ 8 • (1 : Module.End B (Fin 3 → B)) =
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        ((s : B) ^ 8 • 1) := by
    rw [map_smul, map_one]
  rw [RestrictedUq.twist, rMatrix_restrictedAction B s hw, rMatrixAlong_restrictedAction B s hw,
    hK, ← map_mul, map_mul'_comm, h8, cartan_nat3_mul_eq]
  congr 1
  have h := s.inv_mul
  rw [one_eq_single_three]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add, map_add, map_smul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply]
  simp [-Matrix.smul_single]
  clear hK h8
  match_scalars
  · linear_combination (s : B) ^ 8 * h
  · linear_combination ((s : B) ^ 2 + (s : B) ^ 8 - (s : B) ^ 2 *
      (((s⁻¹ : Bˣ) : B) ^ 3 * (s : B) ^ 3 + ((s⁻¹ : Bˣ) : B) ^ 2 * (s : B) ^ 2 +
        ((s⁻¹ : Bˣ) : B) * (s : B) + 1)) * h
  · linear_combination (((s⁻¹ : Bˣ) : B) ^ 4 *
        (((s⁻¹ : Bˣ) : B) ^ 2 * (s : B) ^ 2 + ((s⁻¹ : Bˣ) : B) * (s : B) + 1) + (s : B) ^ 8 -
      (s : B) ^ 2 * (((s⁻¹ : Bˣ) : B) ^ 3 * (s : B) ^ 3 + ((s⁻¹ : Bˣ) : B) ^ 2 * (s : B) ^ 2 +
        ((s⁻¹ : Bˣ) : B) * (s : B) + 1) + (s : B) ^ 2) * h

/-- **The braiding of the vector module of quantum `sl₃`.**  On the tensor square of the vector
module of the restricted quantum group of type `A₂` at `q = s ^ 3`, the braiding along either
reduced word of the longest element is
`e_a ⊗ e_b ↦ s⁻¹ (q^δ_ab e_b ⊗ e_a + [b < a] (q - q⁻¹) e_a ⊗ e_b)`. -/
theorem braiding_restrictedAction_single {w : List (Fin 2)} (hw : (typeA 2).IsLongestWord w)
    (a b : Fin 3) :
    RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedAction B (s ^ (typeA 2).index)) w
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      ((s⁻¹ : Bˣ) : B) •
        ((if a = b then (s : B) ^ 3 else 1) •
            ((Pi.single b 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single a 1 : Fin 3 → B)) +
          (if b < a then (s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3 else 0) •
            ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B))) := by
  rw [RestrictedUq.braiding, rMatrix_restrictedAction B s hw, LinearMap.comp_apply,
    endTensorEnd_rMatrixAlong_restrictedAction_single B s hw, map_smul, map_add, map_smul,
    map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.comm_tmul]

/-- Conjugation by the braid elements along a word, on the vector module of quantum `sl₃`, is
the conjugation by the braid elements of the matrix data `nat3E`, `nat3F`, `nat3W`. -/
theorem braidConjugate_restrictedAction (w : List (Fin 2)) (X : Matrix (Fin 3) (Fin 3) B) :
    RestrictedUq.braidConjugate (typeA 2) s (restrictedAction B (s ^ (typeA 2).index)) w
        (Matrix.toLin' X) =
      Matrix.toLin' (braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) w X) := by
  have hE : (fun (i : Fin 2) (n : ℕ) => restrictedAction B (s ^ (typeA 2).index)
      (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i n)) =
      fun i n => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (nat3E B i n) := by
    funext i n
    rw [restrictedAction_apply, restrictedRep_E]
    rfl
  have hF : (fun (i : Fin 2) (n : ℕ) => restrictedAction B (s ^ (typeA 2).index)
      (RestrictedUq.F (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i n)) =
      fun i n => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (nat3F B i n) := by
    funext i n
    rw [restrictedAction_apply, restrictedRep_F]
    rfl
  have hP : RestrictedUq.weightProj (restrictedAction B (s ^ (typeA 2).index)) =
      fun μ => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (nat3W B μ) := by
    funext μ
    rw [weightProj_restrictedAction]
    rfl
  have hv : RestrictedUq.qRoot (typeA 2) s = fun _ => s ^ 3 :=
    funext (qRoot_typeA_two B s)
  rw [RestrictedUq.braidConjugate, hE, hF, hP, hv]
  exact (map_braidConj
    (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
    (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) w X).symm

/-- Conjugation by the braid elements along any word fixes the identity of the vector module of
quantum `sl₃`. -/
theorem braidConjugate_restrictedAction_one (w : List (Fin 2)) :
    RestrictedUq.braidConjugate (typeA 2) s (restrictedAction B (s ^ (typeA 2).index)) w 1 =
      1 := by
  have h := braidConjugate_restrictedAction B s w 1
  rwa [braidConj_nat3_one, Matrix.toLin'_one] at h

/-- The divided powers of the root vectors of either reduced word of the longest element kill the
basis vector `e_0` of the vector module of quantum `sl₃`: it is a highest weight vector along
both words. -/
theorem braidConjugate_restrictedAction_E_single_zero {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) (r : Fin w.length) {t : ℕ} (ht : t ≠ 0) :
    RestrictedUq.braidConjugate (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (w.take r)
        (restrictedAction B (s ^ (typeA 2).index)
          (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) (w.get r) t))
        (Pi.single 0 1) = 0 := by
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · have h1 : t = 1 := by omega
    subst h1
    rw [restrictedAction_apply, restrictedRep_E, braidConjugate_restrictedAction,
      Matrix.toLin'_apply]
    rcases (isLongestWord_typeA_two_iff w).mp hw with rfl | rfl
    · match r with
      | ⟨0, _⟩ =>
        show (braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) []
          (nat3E B 0 1)).mulVec (Pi.single 0 1) = 0
        rw [show braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) []
          (nat3E B 0 1) = Matrix.single 0 1 1 from rfl, Matrix.single_mulVec_eq]
        simp
      | ⟨1, _⟩ =>
        show (braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) [0]
          (nat3E B 1 1)).mulVec (Pi.single 0 1) = 0
        rw [braidConj_nat3_zero_E, Matrix.single_mulVec_eq]
        simp
      | ⟨2, _⟩ =>
        show (braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) [0, 1]
          (nat3E B 0 1)).mulVec (Pi.single 0 1) = 0
        rw [braidConj_nat3_zero_one_E, Matrix.single_mulVec_eq]
        simp
    · match r with
      | ⟨0, _⟩ =>
        show (braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) []
          (nat3E B 1 1)).mulVec (Pi.single 0 1) = 0
        rw [show braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) []
          (nat3E B 1 1) = Matrix.single 1 2 1 from rfl, Matrix.single_mulVec_eq]
        simp
      | ⟨1, _⟩ =>
        show (braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) [1]
          (nat3E B 0 1)).mulVec (Pi.single 0 1) = 0
        rw [braidConj_nat3_one_E, Matrix.neg_mulVec, Matrix.smul_mulVec,
          Matrix.single_mulVec_eq]
        simp
      | ⟨2, _⟩ =>
        show (braidConj (fun _ : Fin 2 => s ^ 3) (nat3E B) (nat3F B) (nat3W B) [1, 0]
          (nat3E B 1 1)).mulVec (Pi.single 0 1) = 0
        rw [braidConj_nat3_one_zero_E, Matrix.single_mulVec_eq]
        simp
  · rw [restrictedAction_E_of_two_le B _ _ h2, RestrictedUq.braidConjugate_zero,
      LinearMap.zero_apply]

end Sl3Vector

end QuantumGroup
