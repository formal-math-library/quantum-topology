/-
The R-matrix of the vector module of the restricted quantum group of type `A₂` and its dual,
along both reduced words of the longest element.
-/
import Canon.Lemmas.QuantumGroup.Sl3VectorRMatrix
import Canon.Lemmas.QuantumGroup.Sl3DualRestricted
import Canon.Lemmas.QuantumGroup.Nat3DualRMatrix

/-!
# The vector module of quantum `𝔰𝔩₃` and its dual at any parameter: the R-matrix

Let `s` be a unit of a commutative ring `B` and `q = s ^ 3`.  For the vector module of the
restricted quantum group of type `A₂` and its dual (`Sl3Vector.restrictedAction`,
`Sl3Vector.restrictedDualAction`), two different modules in rank two, the product formula
`RestrictedUq.rMatrixAlong` is computed along both reduced words of the longest element:

* `rMatrixAlong_restrictedAction_dual`: it is the image of the matrix
  `D (1 + (q - q⁻¹) (E₀₁ ⊗ E₂₁ + E₁₂ ⊗ E₁₀ - q⁻¹ E₀₂ ⊗ E₂₀))`, the same for both words;
* `endTensorEnd_rMatrixAlong_restrictedAction_dual_single`: its values on the basis of the
  tensor product;
* `braiding_restrictedAction_dual_single`: the braiding `RestrictedUq.braiding` on the basis;
* `braiding_restrictedAction_dual_comp_comul_E`, `braiding_restrictedAction_dual_comp_comul_F`,
  `braiding_restrictedAction_dual_comp_comul_K`: the braiding commutes with the generators
  `E_i`, `F_i` and `K_μ` acting through the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
  `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ`.

On this pair of modules the factors of the three positive roots do not commute, and the
coefficient `-q⁻¹` depends on their order; on the tensor square of the vector module it does not.
-/

namespace QuantumGroup

namespace Sl3Vector

open TensorProduct WeightData CartanDatum

variable (B : Type*) [CommRing B] (s : Bˣ)

/-- The scaled form on the weights of the basis vectors of the vector module of quantum `sl₃` and
of its dual: `-2` on opposite weights and `1` on the others, three times
`(ε_a, -ε_{2 - b}) = 1 / 3 - δ_{a, 2 - b}`. -/
theorem scaledWeightForm_weightCoord_dual (a b : Fin 3) :
    (typeA 2).scaledWeightForm (weightCoord a) (weightCoord b ∘ Fin.rev) =
      if a = b.rev then -2 else 1 := by
  rw [scaledWeightForm_typeA_two]
  fin_cases a <;> fin_cases b <;> simp [weightCoord]

/-- The product formula on the tensor product of the vector module of the restricted quantum
group of type `A₂` at `q = s ^ 3` and its dual, along either reduced word of the longest element:
the image of the matrix `D (1 + (q - q⁻¹) (E₀₁ ⊗ E₂₁ + E₁₂ ⊗ E₁₀ - q⁻¹ E₀₂ ⊗ E₂₀))`, with the
diagonal factor `D`. -/
theorem rMatrixAlong_restrictedAction_dual {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) :
    RestrictedUq.rMatrixAlong (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedDualAction B (s ^ (typeA 2).index)) w =
      Algebra.TensorProduct.congr
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        ((∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ),
            ((s ^ (typeA 2).scaledWeightForm x.1 x.2 : Bˣ) : B) •
              (nat3W B x.1 ⊗ₜ[B] dual3W B x.2)) *
          (1 + (((s ^ 3 : Bˣ) : B) - (((s ^ 3)⁻¹ : Bˣ) : B)) •
            (Matrix.single 0 1 1 ⊗ₜ[B] Matrix.single 2 1 1 +
              Matrix.single 1 2 1 ⊗ₜ[B] Matrix.single 1 0 1 -
              (((s ^ 3)⁻¹ : Bˣ) : B) • (Matrix.single 0 2 1 ⊗ₜ[B] Matrix.single 2 0 1)))) := by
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
  have hE' : (fun (i : Fin 2) (n : ℕ) => restrictedDualAction B (s ^ (typeA 2).index)
      (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i n)) =
      fun i n => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (dual3E B i n) := by
    funext i n
    rw [restrictedDualAction_apply, restrictedDualRep_E]
    rfl
  have hF' : (fun (i : Fin 2) (n : ℕ) => restrictedDualAction B (s ^ (typeA 2).index)
      (RestrictedUq.F (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i n)) =
      fun i n => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (dual3F B i n) := by
    funext i n
    rw [restrictedDualAction_apply, restrictedDualRep_F]
    rfl
  have hP' : RestrictedUq.weightProj (restrictedDualAction B (s ^ (typeA 2).index)) =
      fun μ => (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
        (dual3W B μ) := by
    funext μ
    rw [weightProj_restrictedDualAction]
    rfl
  have hv : (fun i : Fin 2 => (s ^ (typeA 2).index) ^ (typeA 2).d i) = fun _ => s ^ 3 :=
    funext (qRoot_typeA_two B s)
  rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hE, hF, hP, hE', hF', hP', hv, ← map_rMatrix,
    rMatrix_nat3_dual3_eq _ _ ((isLongestWord_typeA_two_iff w).mp hw)]

/-- On the tensor product of the vector module of quantum `sl₃` and its dual the R-matrix along
either reduced word of the longest element is the product formula along that word. -/
theorem rMatrix_restrictedAction_dual {w : List (Fin 2)} (hw : (typeA 2).IsLongestWord w) :
    RestrictedUq.rMatrix (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedDualAction B (s ^ (typeA 2).index)) w =
      RestrictedUq.rMatrixAlong (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedDualAction B (s ^ (typeA 2).index)) w :=
  RestrictedUq.rMatrix_eq_rMatrixAlong s _ _ hw

/-- The diagonal factor `∑ χ(x, y) P_x ⊗ P_y` of the vector module of quantum `sl₃` and its dual
multiplies the tensor of two basis vectors by the value of `χ` at their weights. -/
theorem endTensorEnd_cartan_nat3_dual3_single (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → B)
    (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := Fin 3 → B) (N := Fin 3 → B)
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ), χ x.1 x.2 • (nat3W B x.1 ⊗ₜ[B] dual3W B x.2)))
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      χ (weightCoord a) (weightCoord b ∘ Fin.rev) •
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) := by
  have r0 : ((![1, 0] : Fin 2 → ℤ) ∘ Fin.rev : Fin 2 → ℤ) = ![0, 1] := by
    funext j
    fin_cases j <;> rfl
  have r1 : ((![-1, 1] : Fin 2 → ℤ) ∘ Fin.rev : Fin 2 → ℤ) = ![1, -1] := by
    funext j
    fin_cases j <;> rfl
  have r2 : ((![0, -1] : Fin 2 → ℤ) ∘ Fin.rev : Fin 2 → ℤ) = ![-1, 0] := by
    funext j
    fin_cases j <;> rfl
  rw [cartan_nat3_dual3]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    endTensorEnd_congr_toLinAlgEquiv'_tmul, Matrix.single_mulVec_eq]
  fin_cases a <;> fin_cases b <;> simp [weightCoord, r0, r1, r2]

/-- The factor `1 + c (E₀₁ ⊗ E₂₁ + E₁₂ ⊗ E₁₀ - t E₀₂ ⊗ E₂₀)` on the tensor of a basis vector of
the vector module of quantum `sl₃` and a basis vector of its dual: `e_1 ⊗ f_1` gains
`c e_0 ⊗ f_2`, `e_2 ⊗ f_0` gains `c (e_1 ⊗ f_1 - t e_0 ⊗ f_2)`, and the other tensors are
fixed. -/
theorem endTensorEnd_one_add_smul_nat3_dual3_single (c t : B) (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := Fin 3 → B) (N := Fin 3 → B)
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B))
          (1 + c •
            (Matrix.single 0 1 1 ⊗ₜ[B] Matrix.single 2 1 1 +
              Matrix.single 1 2 1 ⊗ₜ[B] Matrix.single 1 0 1 -
              t • (Matrix.single 0 2 1 ⊗ₜ[B] Matrix.single 2 0 1))))
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      (Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B) +
        (if a = 1 ∧ b = 1 then c else 0) •
          ((Pi.single 0 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 2 1 : Fin 3 → B)) +
        (if a = 2 ∧ b = 0 then c else 0) •
          ((Pi.single 1 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 1 1 : Fin 3 → B) -
            t • ((Pi.single 0 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 2 1 : Fin 3 → B))) := by
  simp only [map_add, map_sub, map_smul, map_one, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, endTensorEnd_congr_toLinAlgEquiv'_tmul,
    Matrix.single_mulVec_eq]
  fin_cases a <;> fin_cases b <;> simp

/-- **The R-matrix of the vector module of quantum `sl₃` and its dual.**  On the tensor product
of the vector module of the restricted quantum group of type `A₂` at `q = s ^ 3` and its dual, the
product formula along either reduced word of the longest element multiplies `e_a ⊗ f_b` by `s⁻²`
for `a + b = 2` and by `s` otherwise, and adds `s⁻² (q - q⁻¹) e_0 ⊗ f_2` to the image of
`e_1 ⊗ f_1` and `s⁻² (q - q⁻¹) (e_1 ⊗ f_1 - q⁻¹ e_0 ⊗ f_2)` to the image of `e_2 ⊗ f_0`.  The
coefficient `-q⁻¹` records the order of the factors of the three positive roots: in the opposite
order it would be `-q`. -/
theorem endTensorEnd_rMatrixAlong_restrictedAction_dual_single {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := Fin 3 → B) (N := Fin 3 → B)
        (RestrictedUq.rMatrixAlong (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedDualAction B (s ^ (typeA 2).index)) w)
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      ((s ^ (if a = b.rev then -2 else 1 : ℤ) : Bˣ) : B) •
          ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) +
        (if a = 1 ∧ b = 1 then
            ((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) else 0) •
          ((Pi.single 0 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 2 1 : Fin 3 → B)) +
        (if a = 2 ∧ b = 0 then
            ((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) else 0) •
          ((Pi.single 1 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 1 1 : Fin 3 → B) -
            ((s⁻¹ : Bˣ) : B) ^ 3 •
              ((Pi.single 0 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 2 1 : Fin 3 → B))) := by
  have hD := fun a b : Fin 3 => endTensorEnd_cartan_nat3_dual3_single B
    (fun x y => ((s ^ (typeA 2).scaledWeightForm x y : Bˣ) : B)) a b
  beta_reduce at hD
  rw [rMatrixAlong_restrictedAction_dual B s hw, map_mul, map_mul, Module.End.mul_apply,
    endTensorEnd_one_add_smul_nat3_dual3_single, map_add, map_add, map_smul, map_smul, map_sub,
    map_smul, hD, hD, hD]
  simp only [scaledWeightForm_weightCoord_dual]
  fin_cases a <;> fin_cases b <;> simp <;> module

/-- Linear maps on the tensor square of the space of columns of length three are equal when they
agree on the tensors of basis vectors. -/
theorem tmul_single_ext {M : Type*} [AddCommMonoid M] [Module B M]
    {f g : (Fin 3 → B) ⊗[B] (Fin 3 → B) →ₗ[B] M}
    (h : ∀ a b : Fin 3, f ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      g ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B))) : f = g := by
  refine (Module.Basis.tensorProduct (Pi.basisFun B (Fin 3)) (Pi.basisFun B (Fin 3))).ext ?_
  rintro ⟨a, b⟩
  simpa using h a b

/-- The braiding of the vector module of quantum `sl₃` with its dual on the basis of the tensor
product, along either reduced word of the longest element. -/
theorem braiding_restrictedAction_dual_single {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) (a b : Fin 3) :
    RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
        (restrictedDualAction B (s ^ (typeA 2).index)) w
        ((Pi.single a 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single b 1 : Fin 3 → B)) =
      ((s ^ (if a = b.rev then -2 else 1 : ℤ) : Bˣ) : B) •
          ((Pi.single b 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single a 1 : Fin 3 → B)) +
        (if a = 1 ∧ b = 1 then
            ((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) else 0) •
          ((Pi.single 2 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 0 1 : Fin 3 → B)) +
        (if a = 2 ∧ b = 0 then
            ((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) else 0) •
          ((Pi.single 1 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 1 1 : Fin 3 → B) -
            ((s⁻¹ : Bˣ) : B) ^ 3 •
              ((Pi.single 2 1 : Fin 3 → B) ⊗ₜ[B] (Pi.single 0 1 : Fin 3 → B))) := by
  rw [RestrictedUq.braiding, rMatrix_restrictedAction_dual B s hw, LinearMap.comp_apply,
    endTensorEnd_rMatrixAlong_restrictedAction_dual_single B s hw]
  simp only [map_add, map_sub, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The braiding of the vector module of quantum `sl₃` with its dual commutes with the action of
`E_i` through the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, for both indices and along either
reduced word of the longest element. -/
theorem braiding_restrictedAction_dual_comp_comul_E {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) (i : Fin 2) :
    RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedDualAction B (s ^ (typeA 2).index)) w ∘ₗ
        (TensorProduct.map
            (restrictedAction B (s ^ (typeA 2).index)
              (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))
            (restrictedDualAction B (s ^ (typeA 2).index)
              (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index)
                ((RootDatum.rootLattice (typeA 2)).root i))) +
          TensorProduct.map LinearMap.id
            (restrictedDualAction B (s ^ (typeA 2).index)
              (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))) =
      (TensorProduct.map
            (restrictedDualAction B (s ^ (typeA 2).index)
              (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))
            (restrictedAction B (s ^ (typeA 2).index)
              (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index)
                ((RootDatum.rootLattice (typeA 2)).root i))) +
          TensorProduct.map LinearMap.id
            (restrictedAction B (s ^ (typeA 2).index)
              (RestrictedUq.E (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))) ∘ₗ
        RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedDualAction B (s ^ (typeA 2).index)) w := by
  refine tmul_single_ext B fun a b => ?_
  have h := s.inv_mul
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, restrictedDualAction_E, restrictedDualAction_K_root,
    restrictedAction_E_one_single, restrictedAction_K_root_single,
    braiding_restrictedAction_dual_single B s hw, map_add, map_sub, map_smul,
    TensorProduct.map_tmul, LinearMap.add_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [weightCoord, braiding_restrictedAction_dual_single B s hw,
      QuantumInvariant.index_typeA_two]
  all_goals (match_scalars <;> grind)

/-- The braiding of the vector module of quantum `sl₃` with its dual commutes with the action of
`F_i` through the coproduct `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, for both indices and along either
reduced word of the longest element. -/
theorem braiding_restrictedAction_dual_comp_comul_F {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) (i : Fin 2) :
    RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedDualAction B (s ^ (typeA 2).index)) w ∘ₗ
        (TensorProduct.map
            (restrictedAction B (s ^ (typeA 2).index)
              (RestrictedUq.F (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))
            LinearMap.id +
          TensorProduct.map
            (restrictedAction B (s ^ (typeA 2).index)
              (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index)
                (-(RootDatum.rootLattice (typeA 2)).root i)))
            (restrictedDualAction B (s ^ (typeA 2).index)
              (RestrictedUq.F (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))) =
      (TensorProduct.map
            (restrictedDualAction B (s ^ (typeA 2).index)
              (RestrictedUq.F (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))
            LinearMap.id +
          TensorProduct.map
            (restrictedDualAction B (s ^ (typeA 2).index)
              (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index)
                (-(RootDatum.rootLattice (typeA 2)).root i)))
            (restrictedAction B (s ^ (typeA 2).index)
              (RestrictedUq.F (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) i 1))) ∘ₗ
        RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedDualAction B (s ^ (typeA 2).index)) w := by
  refine tmul_single_ext B fun a b => ?_
  have h := s.inv_mul
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, restrictedDualAction_F, restrictedDualAction_K_neg_root,
    restrictedAction_F_one_single, restrictedAction_K_neg_root_single,
    braiding_restrictedAction_dual_single B s hw, map_add, map_sub, map_smul,
    TensorProduct.map_tmul, LinearMap.add_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [weightCoord, braiding_restrictedAction_dual_single B s hw,
      QuantumInvariant.index_typeA_two, ← TensorProduct.smul_tmul']
  all_goals (match_scalars <;> grind)

/-- The braiding of the vector module of quantum `sl₃` with its dual commutes with the action of
`K_μ` through the coproduct `Δ K_μ = K_μ ⊗ K_μ`, along either reduced word of the longest
element. -/
theorem braiding_restrictedAction_dual_comp_comul_K {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) (μ : Fin 2 →₀ ℤ) :
    RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedDualAction B (s ^ (typeA 2).index)) w ∘ₗ
        TensorProduct.map
          (restrictedAction B (s ^ (typeA 2).index)
            (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) μ))
          (restrictedDualAction B (s ^ (typeA 2).index)
            (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) μ)) =
      TensorProduct.map
          (restrictedDualAction B (s ^ (typeA 2).index)
            (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) μ))
          (restrictedAction B (s ^ (typeA 2).index)
            (RestrictedUq.K (RootDatum.rootLattice (typeA 2)) B (s ^ (typeA 2).index) μ)) ∘ₗ
        RestrictedUq.braiding (typeA 2) s (restrictedAction B (s ^ (typeA 2).index))
          (restrictedDualAction B (s ^ (typeA 2).index)) w := by
  refine tmul_single_ext B fun a b => ?_
  have h := s.inv_mul
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → Bˣ, ∀ a, (s ^ (typeA 2).index) ^ torusExp μ a = x a :=
    ⟨_, fun _ => rfl⟩
  have h0 := (x 0).inv_mul
  have h1 := (x 1).inv_mul
  have h2 := (x 2).inv_mul
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, restrictedDualAction_K_single,
    restrictedAction_K_single, braiding_restrictedAction_dual_single B s hw, map_add, map_sub,
    map_smul, TensorProduct.map_tmul, hx]
  fin_cases a <;> fin_cases b <;>
    simp [braiding_restrictedAction_dual_single B s hw, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]
  all_goals (match_scalars; grind)

end Sl3Vector

end QuantumGroup
