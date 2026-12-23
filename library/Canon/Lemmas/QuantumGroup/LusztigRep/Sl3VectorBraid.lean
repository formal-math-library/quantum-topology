/-
Root vectors on the vector representation of `SL₃` in `Rep_q(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Sl3Vector
import Canon.Lemmas.QuantumGroup.Nat3RMatrix
import Canon.Lemmas.QuantumGroup.WeightBraidingMap
import Canon.Lemmas.QuantumGroup.Sl3VectorRMatrix

/-!
# Root vectors on the vector representation of `SL₃`

The data of the vector representation of `SL₃` in `Rep_q(G)` that the braid operators use, the
divided powers and the projections onto the pieces of given coroot coordinates, are the
matrices `WeightData.nat3E`, `WeightData.nat3F`, `WeightData.nat3W`
(`LusztigRep.sl3Vector_rho_E_eq`, `LusztigRep.sl3Vector_rho_F_eq`,
`LusztigRep.sl3Vector_finsum_proj_eq`), and the parameters `q ^ d i` are `q`
(`LusztigRep.sl3_pow_d_eq`).  So a sum `∑_n c n • T_w(F_i^(n)) ⊗ T_w'(E_i^(n))` of root vectors
along two words is `c 0 • 1 ⊗ 1 + c 1 • T_w(F_i) ⊗ T_w'(E_i)`, in matrices
(`LusztigRep.finsum_smul_braidConj_tmul_braidConj_nat3`).  The product of three such factors
whose root vectors multiply to zero is `1 + c (x + y + z)` (`LusztigRep.one_add_smul_mul_three`,
`LusztigRep.single_tmul_single_mul_of_ne`),
and `LusztigRep.endTensorEnd_congr_one_add_smul_nat3_single` gives the values of
`1 + c (E₁₀ ⊗ E₀₁ + E₂₀ ⊗ E₀₂ + E₂₁ ⊗ E₁₂)` on the tensors of basis vectors.
-/

universe u

namespace QuantumGroup

namespace LusztigRep

open ReductiveDatum WeightData TensorProduct

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The divided powers `E_i^(n)` of the vector representation of `SL₃`, as a family. -/
theorem sl3Vector_rho_E_eq :
    (fun (i : Fin 2) (n : ℕ) => (sl3Vector k q).ρ (RestrictedUq.E sl3.latticeDatum k q i n)) =
      fun i n =>
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (nat3E k i n) :=
  funext fun i => funext fun n => sl3Vector_rho_E k q i n

/-- The divided powers `F_i^(n)` of the vector representation of `SL₃`, as a family. -/
theorem sl3Vector_rho_F_eq :
    (fun (i : Fin 2) (n : ℕ) => (sl3Vector k q).ρ (RestrictedUq.F sl3.latticeDatum k q i n)) =
      fun i n =>
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (nat3F k i n) :=
  funext fun i => funext fun n => sl3Vector_rho_F k q i n

/-- The projections of the vector representation of `SL₃` onto the pieces of given coroot
coordinates: for `SL₃` the coroot coordinates of a weight are its coordinates, and the
projection is the coordinate projection `nat3W`. -/
theorem sl3Vector_finsum_proj_eq :
    (fun μ : Fin 2 → ℤ =>
        ∑ᶠ x ∈ {x : Fin 2 → ℤ | ∀ i, sl3.coroot i x = μ i}, (sl3Vector k q).proj x) =
      fun μ =>
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (nat3W k μ) := by
  funext μ
  have h : {x : Fin 2 → ℤ | ∀ i, sl3.coroot i x = μ i} = {μ} := by
    ext x
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  exact ((congrArg (fun s : Set (Fin 2 → ℤ) => ∑ᶠ x ∈ s, (sl3Vector k q).proj x) h).trans
    finsum_mem_singleton).trans (sl3Vector_proj k q μ)

/-- The parameters `q ^ d i` of `SL₃` are `q`. -/
theorem sl3_pow_d_eq : (fun i : Fin 2 => q ^ sl3.cartan.d i) = fun _ => q :=
  funext fun _ => pow_one q

/-- A sum `∑_n c n • T_w(F_i^(n)) ⊗ T_w'(E_i^(n))` of root vectors along two words on the
tensor square of the vector representation of `SL₃`, written with the matrices of the divided
powers: the terms `n ≥ 2` vanish, and the sum is the image of
`c 0 • 1 ⊗ 1 + c 1 • T_w(F_i) ⊗ T_w'(E_i)`. -/
theorem finsum_smul_braidConj_tmul_braidConj_nat3 (c : ℕ → k) (v : kˣ) (w w' : List (Fin 2))
    (i : Fin 2) :
    ∑ᶠ n : ℕ, c n •
        (braidConj (fun _ => v)
            (fun i n => (Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3E k i n))
            (fun i n => (Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3F k i n))
            (fun μ => (Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3W k μ)) w
            ((Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3F k i n)) ⊗ₜ[k]
          braidConj (fun _ => v)
            (fun i n => (Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3E k i n))
            (fun i n => (Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3F k i n))
            (fun μ => (Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3W k μ)) w'
            ((Matrix.toLinAlgEquiv' :
              Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)) (nat3E k i n))) =
      Algebra.TensorProduct.congr
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (c 0 • ((1 : Matrix (Fin 3) (Fin 3) k) ⊗ₜ[k] (1 : Matrix (Fin 3) (Fin 3) k)) +
          c 1 • (braidConj (fun _ => v) (nat3E k) (nat3F k) (nat3W k) w (nat3F k i 1) ⊗ₜ[k]
            braidConj (fun _ => v) (nat3E k) (nat3F k) (nat3W k) w' (nat3E k i 1))) := by
  simp only [← map_braidConj]
  rw [finsum_nat_eq_sum_range _ 2 fun n hn => by
    rw [nat3F_of_two_le k i hn, braidConj_nat3_zero, map_zero, TensorProduct.zero_tmul,
      smul_zero]]
  rw [Finset.sum_range_succ, Finset.sum_range_one, show nat3E k i 0 = 1 from rfl,
    show nat3F k i 0 = 1 from rfl, braidConj_nat3_one, braidConj_nat3_one, map_add, map_smul,
    map_smul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

/-- `(1 + c x) (1 + c y) (1 + c z) = 1 + c (z + y + x)` when `x y = x z = y z = 0`. -/
theorem one_add_smul_mul_three {A : Type*} [Ring A] [Algebra k A] (c : k) (x y z : A)
    (hxy : x * y = 0) (hxz : x * z = 0) (hyz : y * z = 0) :
    (1 + c • x) * ((1 + c • y) * (1 + c • z)) = 1 + c • (z + y + x) := by
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hxy, hxz, hyz,
    smul_zero, add_zero, smul_add]
  abel

/-- A product of two tensors of matrix units vanishes when one of the two products of matrix
units does. -/
theorem single_tmul_single_mul_of_ne {a b c d a' b' c' d' : Fin 3} (h : b ≠ a' ∨ d ≠ c') :
    (Matrix.single a b 1 ⊗ₜ[k] Matrix.single c d 1 :
        Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) *
      (Matrix.single a' b' 1 ⊗ₜ[k] Matrix.single c' d' 1) = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  rcases h with h | h
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, TensorProduct.zero_tmul]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, TensorProduct.tmul_zero]

/-- The element `1 + c (E₁₀ ⊗ E₀₁ + E₂₀ ⊗ E₀₂ + E₂₁ ⊗ E₁₂)` on the tensor of two basis vectors
of `k³`: `e_a ⊗ e_b ↦ e_a ⊗ e_b + c e_b ⊗ e_a` for `a < b`, and `e_a ⊗ e_b ↦ e_a ⊗ e_b`
otherwise. -/
theorem endTensorEnd_congr_one_add_smul_nat3_single (c : k) (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := Fin 3 → k) (N := Fin 3 → k)
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (1 + c •
            (Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 0 1 1 +
              Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1 +
              Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 1 2 1)))
        ((Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k)) =
      (Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k) +
        (if a < b then c else 0) •
          ((Pi.single b 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single a 1 : Fin 3 → k)) := by
  simp only [map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Sl3Vector.endTensorEnd_congr_toLinAlgEquiv'_tmul,
    Matrix.single_mulVec_eq]
  fin_cases a <;> fin_cases b <;> simp

end LusztigRep

end QuantumGroup
