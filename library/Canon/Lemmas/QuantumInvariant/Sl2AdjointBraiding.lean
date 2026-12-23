/-
The braiding of the module of dimension three of quantum `sl₂` with itself.
-/
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.TensorSquareBasis
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The braiding of the module of dimension three of quantum `sl₂`

The module `QuantumInvariant.weylRep s 2 hs` of the quantum group of the Cartan datum `A₁` is
given by matrices in a basis `e_0, e_1, e_2` of weight vectors, of weights `2`, `0`, `-2`.  It is
the smallest module on which a second divided power does not vanish: `E^(2) e_2 = e_0` and
`F^(2) e_0 = e_2`.  When `v = s ^ 2` is not a root of unity,

* the divided powers of its generators are the matrices `adj2E`, `adj2F` at `c = v + v⁻¹`
  (`QuantumGroup.weylRep_two_dividedPower_E`, `QuantumGroup.weylRep_two_dividedPower_F`);
* its braiding along the longest word `[0]` is the diagonal matrix of the values `s ^ (μ ν)` on
  the weights times `1 + (v - v⁻¹) E ⊗ F + v (v - v⁻¹) (v² - v⁻²) E^(2) ⊗ F^(2)`, after the
  exchange of the two factors (`QuantumGroup.braiding_weylRep_two`);
* on the basis `e_a ⊗ e_b` of the tensor square it has the values of
  `QuantumGroup.braiding_weylRep_two_mulVec_single`; it satisfies a cubic relation
  (`braiding_weylRep_two_cubic`) and commutes with the action of `E` and `F` on the tensor square
  (`braiding_weylRep_two_comm_tensorE`, `braiding_weylRep_two_comm_tensorF`).
-/

namespace QuantumGroup

open QuantumInvariant CartanDatum WeightData

open scoped Kronecker TensorProduct

section Sl2Three

variable {K : Type*} [Field K] (s : Kˣ)

/-- The basis vector `e_a` of the module of dimension `n + 1` of quantum `sl₂` is a weight
vector of weight `n - 2 a`. -/
theorem isWeightVector_single_weylRep (n : ℕ) (hs : (s : K) ^ 4 ≠ 1) (a : Fin (n + 1)) :
    IsWeightVector (typeA 1) s (weylRep s n hs) (fun _ => (n : ℤ) - 2 * ((a : ℕ) : ℤ))
      (Pi.single a 1) := by
  intro i
  have hd : (typeA 1).d i = 1 := rfl
  have hi : (Finsupp.single i (1 : ℤ)) 0 = 1 := by
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [weylRep_K, index_typeA_one, hd, hi, Matrix.diagonal_mulVec_single, mul_one, mul_one,
    Nat.cast_one, one_mul, ← zpow_mul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- When `v = s ^ 2` is not a root of unity, the quantum integer `[2] = v + v⁻¹` is not zero. -/
theorem sq_add_inv_sq_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (s : K) ^ 2 + ((s : K) ^ 2)⁻¹ ≠ 0 := by
  intro h
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have h8 : (s : K) ^ 8 = 1 := by
    have h4 : (s : K) ^ 4 = -1 := by
      field_simp at h
      linear_combination h
    calc (s : K) ^ 8 = ((s : K) ^ 4) ^ 2 := by ring
      _ = 1 := by rw [h4]; norm_num
  refine hq 4 (by norm_num) (Units.ext ?_)
  rw [index_typeA_one]
  push_cast
  rw [← h8]
  norm_num
  ring

/-- The divided powers of `E` act on the module of dimension `3` of quantum `sl₂` by the
matrices `adj2E` at `c = v + v⁻¹`: `E e_1 = [2] e_0`, `E e_2 = e_1`, `E^(2) e_2 = e_0`, and
`E^(t) = 0` from the third on.  Here `v = s ^ 2` is not a root of unity. -/
theorem weylRep_two_dividedPower_E (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) (i : Fin 1) (t : ℕ) :
    weylRep s 2 hs (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d i)
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) t) =
        adj2E K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) t := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d i = s ^ 2 := by
    rw [Subsingleton.elim i default]
    exact typeA_one_param s
  have hc := sq_add_inv_sq_ne_zero s hq
  rw [hv]
  rcases t with _ | _ | _ | t
  · rw [dividedPower_zero, map_one]
    rfl
  · rw [dividedPower_one, weylRep_E]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Sl2Weyl.E, Sl2Weyl.up_apply, adj2E, qInt_one, qInt_two]
  · unfold dividedPowerB
    rw [map_smul, map_pow, weylRep_E, Sl2Weyl.E_pow, smul_smul, qFactorial_two]
    have hc' : ((s ^ 2 : Kˣ) : K) + (((s ^ 2)⁻¹ : Kˣ) : K) ≠ 0 := by
      simpa using hc
    rw [Ring.inverse_eq_inv', inv_mul_cancel₀ hc', one_smul]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Sl2Weyl.EDiv, Sl2Weyl.up_apply, adj2E, qBinomial_self]
  · unfold dividedPowerB
    rw [map_smul, map_pow, weylRep_E, pow_eq_zero_of_le (by omega) (Sl2Weyl.E_pow_succ _ 2),
      smul_zero]
    rfl

/-- The divided powers of `F` act on the module of dimension `3` of quantum `sl₂` by the
matrices `adj2F` at `c = v + v⁻¹`: `F e_0 = e_1`, `F e_1 = [2] e_2`, `F^(2) e_0 = e_2`, and
`F^(t) = 0` from the third on.  Here `v = s ^ 2` is not a root of unity. -/
theorem weylRep_two_dividedPower_F (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) (i : Fin 1) (t : ℕ) :
    weylRep s 2 hs (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d i)
      (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) t) =
        adj2F K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) t := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d i = s ^ 2 := by
    rw [Subsingleton.elim i default]
    exact typeA_one_param s
  have hc := sq_add_inv_sq_ne_zero s hq
  rw [hv]
  rcases t with _ | _ | _ | t
  · rw [dividedPower_zero, map_one]
    rfl
  · rw [dividedPower_one, weylRep_F]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Sl2Weyl.F, Sl2Weyl.down_apply, adj2F, qInt_one, qInt_two]
  · unfold dividedPowerB
    rw [map_smul, map_pow, weylRep_F, Sl2Weyl.F_pow, smul_smul, qFactorial_two]
    have hc' : ((s ^ 2 : Kˣ) : K) + (((s ^ 2)⁻¹ : Kˣ) : K) ≠ 0 := by
      simpa using hc
    rw [Ring.inverse_eq_inv', inv_mul_cancel₀ hc', one_smul]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Sl2Weyl.FDiv, Sl2Weyl.down_apply, adj2F, qBinomial_self]
  · unfold dividedPowerB
    rw [map_smul, map_pow, weylRep_F, pow_eq_zero_of_le (by omega) (Sl2Weyl.F_pow_succ _ 2),
      smul_zero]
    rfl

/-- The numerator of the form on the weights of type `A₁` is the product of the coordinates:
`D (μ, ν) = μ ν` with `D = 2`. -/
theorem scaledWeightForm_typeA_one_eq (μ ν : Fin 1 → ℤ) :
    (typeA 1).scaledWeightForm μ ν = μ 0 * ν 0 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
  simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]

/-- The braiding of the module of dimension `3` of quantum `sl₂` along the longest word `[0]`,
as a product of matrices on the tensor square, when `v = s ^ 2` is not a root of unity: the
diagonal matrix with the entry `s ^ ((2 - 2 a) (2 - 2 b))` at `e_a ⊗ e_b`, times
`1 + (v - v⁻¹) E ⊗ F + v (v - v⁻¹) (v² - v⁻²) E^(2) ⊗ F^(2)`, after the exchange of the two
factors.  The coefficient of the second divided powers is `v³ (1 - v⁻²)² [2]`. -/
theorem braiding_weylRep_two (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] =
      (Matrix.diagonal (fun p : Fin 3 × Fin 3 =>
          ((s ^ ((2 - 2 * ((p.1 : ℕ) : ℤ)) * (2 - 2 * ((p.2 : ℕ) : ℤ))) : Kˣ) : K)) *
        (1 + ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) •
            ((((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • Matrix.single 0 1 1 + Matrix.single 1 2 1) ⊗ₖ
              (Matrix.single 1 0 1 + ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • Matrix.single 2 1 1)) +
          ((s : K) ^ 2 * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) •
            (Matrix.single 0 2 1 ⊗ₖ Matrix.single 2 0 1))).submatrix id Prod.swap := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d 0 = s ^ 2 := typeA_one_param s
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_nat_eq_sum_range _ 3 (fun t ht => by
      rw [weylRep_two_dividedPower_E s hs hq 0 t, adj2E_of_three_le K _ ht,
        TensorProduct.zero_tmul, smul_zero]),
    map_mul, kroneckerAlgEquiv_finsum_smul_tmul_diagonal_pair
      (fun μ ν => ((s ^ (typeA 1).scaledWeightForm μ ν : Kˣ) : K)) _ _ _ _
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s 2 hs))
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s 2 hs))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    weylRep_two_dividedPower_E s hs hq, weylRep_two_dividedPower_F s hs hq]
  rw [hv]
  simp only [qFactorial_zero, qFactorial_one, qFactorial_two,
    scaledWeightForm_typeA_one_eq, map_add, map_smul, Matrix.kroneckerAlgEquiv_apply,
    kroneckerLinearEquiv_tmul]
  have e2 : (((s ^ 2) ^ (-2 : ℤ) : Kˣ) : K) = ((s : K) ^ 4)⁻¹ := by
    rw [← zpow_natCast s 2, ← zpow_mul]
    norm_num [zpow_neg]
  have c1 : (((s ^ 2) ^ (1 * (1 + 1) / 2) : Kˣ) : K) * (1 - ((s : K) ^ 4)⁻¹) ^ 1 * 1 =
      (s : K) ^ 2 - ((s : K) ^ 2)⁻¹ := by
    norm_num
    field_simp
  have c2 : (((s ^ 2) ^ (2 * (2 + 1) / 2) : Kˣ) : K) * (1 - ((s : K) ^ 4)⁻¹) ^ 2 *
      ((((s ^ 2 : Kˣ)) : K) + (((s ^ 2)⁻¹ : Kˣ) : K)) =
      (s : K) ^ 2 * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) := by
    norm_num
    field_simp
    ring
  rw [e2, c1, c2]
  simp only [adj2E, adj2F, Matrix.one_kronecker_one]
  norm_num

/-- The braiding of the module of dimension `3` of quantum `sl₂` along the longest word `[0]`,
on the basis `e_a ⊗ e_b` of the tensor square, when `v = s ^ 2` is not a root of unity.  The
second divided powers enter the image of `e_0 ⊗ e_2`, through the term
`v³ (1 - v⁻²)² [2] E^(2) ⊗ F^(2)` of the product formula. -/
theorem braiding_weylRep_two_mulVec_single (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 0) 1) =
        (s : K) ^ 4 • Pi.single (0, 0) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 0) 1) =
        Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 1) 1) =
        Pi.single (1, 0) 1 + ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (2, 0) 1) =
        ((s : K) ^ 4)⁻¹ • Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 1) 1) =
        Pi.single (1, 1) 1 +
          (((s : K) ^ 4)⁻¹ * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) * ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹)) •
            Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 2) 1) =
        ((s : K) ^ 4)⁻¹ • Pi.single (2, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (1, 1) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) •
            Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (2, 1) 1) =
        Pi.single (1, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 2) 1) =
        Pi.single (2, 1) 1 + ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) • Pi.single (1, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (2, 2) 1) =
        (s : K) ^ 4 • Pi.single (2, 2) 1 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_weylRep_two s hs hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [submatrix_swap_mulVec_single]
    simp [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, kronecker_mulVec_single, diagonal_mulVec_single_one,
      Matrix.single_apply, -Matrix.mulVec_single]
  all_goals (match_scalars; first | ring1 | field_simp)

/-- The cubic relation of the braiding `c` of the module of dimension `3` of quantum `sl₂`:
`(c - s⁴) (c + s⁻⁴) (c - s⁻⁸) = 0`.  With `v = s ^ 2` the eigenvalues are `v²`, `-v⁻²`, `v⁻⁴`, on
the summands of dimensions `5`, `3`, `1` of the tensor square. -/
theorem braiding_weylRep_two_cubic (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] - (s : K) ^ 4 • 1) *
      (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] + ((s : K) ^ 4)⁻¹ • 1) *
        (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] - ((s : K) ^ 8)⁻¹ • 1) = 0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h10, h01, h20, h11, h02, h21, h12, h22⟩ :=
    braiding_weylRep_two_mulVec_single s hs hq
  generalize braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] = c at *
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.zero_mulVec, h00, h10, h01, h20, h11, h02, h21, h12, h22, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    match_scalars <;> field_simp <;> ring

/-- On the module of dimension `3` of quantum `sl₂`, `E e_1 = [2] e_0` and `E e_2 = e_1`, with
`[2] = v + v⁻¹` and `v = s ^ 2`. -/
theorem weylRep_two_E_eq_single (hs : (s : K) ^ 4 ≠ 1) (i : Fin 1) :
    weylRep s 2 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • Matrix.single 0 1 1 + Matrix.single 1 2 1 := by
  rw [weylRep_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.E, Sl2Weyl.up_apply, qInt_one, qInt_two]

/-- On the module of dimension `3` of quantum `sl₂`, `F e_0 = e_1` and `F e_1 = [2] e_2`, with
`[2] = v + v⁻¹` and `v = s ^ 2`. -/
theorem weylRep_two_F_eq_single (hs : (s : K) ^ 4 ≠ 1) (i : Fin 1) :
    weylRep s 2 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      Matrix.single 1 0 1 + ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • Matrix.single 2 1 1 := by
  rw [weylRep_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.F, Sl2Weyl.down_apply, qInt_one, qInt_two]

/-- On the module of dimension `3` of quantum `sl₂`, `K` is the diagonal matrix with the entries
`s⁴, 1, s⁻⁴`. -/
theorem weylRep_two_K_single_eq_diagonal (hs : (s : K) ^ 4 ≠ 1) :
    weylRep s 2 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      (Finsupp.single 0 1)) = Matrix.diagonal ![(s : K) ^ 4, 1, ((s : K) ^ 4)⁻¹] := by
  rw [weylRep_K]
  congr 1
  funext j
  fin_cases j <;> simp [zpow_neg]

/-- On the module of dimension `3` of quantum `sl₂`, `K⁻¹` is the diagonal matrix with the
entries `s⁻⁴, 1, s⁴`. -/
theorem weylRep_two_K_neg_single_eq_diagonal (hs : (s : K) ^ 4 ≠ 1) :
    weylRep s 2 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      (-Finsupp.single 0 1)) = Matrix.diagonal ![((s : K) ^ 4)⁻¹, 1, (s : K) ^ 4] := by
  rw [weylRep_K]
  congr 1
  funext j
  fin_cases j <;> simp [zpow_neg]

/-- The braiding of the module of dimension `3` of quantum `sl₂` along the longest word commutes
with the action of `E` on the tensor square, through the coproduct `Δ E = E ⊗ 1 + K ⊗ E`. -/
theorem braiding_weylRep_two_comm_tensorE (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] *
        tensorE (typeA 1) s (weylRep s 2 hs) 0 =
      tensorE (typeA 1) s (weylRep s 2 hs) 0 *
        braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h10, h01, h20, h11, h02, h21, h12, h22⟩ :=
    braiding_weylRep_two_mulVec_single s hs hq
  have hE : weylRep s 2 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) =
      adj2E K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) 1 := by
    rw [← weylRep_two_dividedPower_E s hs hq 0 1, dividedPower_one]
  rw [tensorE, hE, weylRep_two_K_single_eq_diagonal]
  generalize braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] = c at *
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, kronecker_mulVec_single,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.mulVec_add, Matrix.mulVec_smul,
      h00, h10, h01, h20, h11, h02, h21, h12, h22] <;>
    simp [adj2E, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.one_apply] <;>
    match_scalars <;> field_simp <;> ring

/-- The braiding of the module of dimension `3` of quantum `sl₂` along the longest word commutes
with the action of `F` on the tensor square, through the coproduct `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem braiding_weylRep_two_comm_tensorF (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] *
        tensorF (typeA 1) s (weylRep s 2 hs) 0 =
      tensorF (typeA 1) s (weylRep s 2 hs) 0 *
        braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h10, h01, h20, h11, h02, h21, h12, h22⟩ :=
    braiding_weylRep_two_mulVec_single s hs hq
  have hF : weylRep s 2 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) =
      adj2F K ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) 1 := by
    rw [← weylRep_two_dividedPower_F s hs hq 0 1, dividedPower_one]
  rw [tensorF, hF, weylRep_two_K_neg_single_eq_diagonal]
  generalize braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] = c at *
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, kronecker_mulVec_single,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.mulVec_add, Matrix.mulVec_smul,
      h00, h10, h01, h20, h11, h02, h21, h12, h22] <;>
    simp [adj2F, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.one_apply] <;>
    match_scalars <;> field_simp <;> ring

end Sl2Three

end QuantumGroup
