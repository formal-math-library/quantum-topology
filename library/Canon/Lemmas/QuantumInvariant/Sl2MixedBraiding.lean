/-
The braiding of the modules of dimensions two and three of quantum `sl₂` with each other.
-/
import Canon.Lemmas.QuantumInvariant.Sl2AdjointBraiding

/-!
# The braiding of two different modules of quantum `sl₂`

Let `V` be the module `QuantumInvariant.weylRep s 1 hs` of dimension `2` of the quantum group of
the Cartan datum `A₁`, with basis `e_0, e_1` of weights `1, -1`, and `W` the module
`QuantumInvariant.weylRep s 2 hs` of dimension `3`, with basis `e_0, e_1, e_2` of weights
`2, 0, -2`.  When `v = s ^ 2` is not a root of unity,

* the braiding `V ⊗ W → W ⊗ V` along the longest word `[0]` is the diagonal matrix of the values
  `s ^ (μ ν)` on the weights times `1 + (v - v⁻¹) E ⊗ F`, with `E` acting on `W` and `F` on `V`,
  after the exchange of the factors (`QuantumGroup.braiding_weylRep_one_weylRep_two`), and
  likewise for `W ⊗ V → V ⊗ W` (`QuantumGroup.braiding_weylRep_two_weylRep_one`);
* their values on the bases are `QuantumGroup.braiding_weylRep_one_weylRep_two_mulVec_single`
  and `QuantumGroup.braiding_weylRep_two_weylRep_one_mulVec_single`;
* the braiding `V ⊗ W → W ⊗ V` intertwines the actions of `E` and of `F` on the two tensor
  products (`QuantumGroup.braiding_weylRep_one_weylRep_two_comm_E`,
  `QuantumGroup.braiding_weylRep_one_weylRep_two_comm_F`);
* the double braiding `V ⊗ W → W ⊗ V → V ⊗ W` has the eigenvalues `s⁴` and `s⁻⁸`
  (`QuantumGroup.braiding_weylRep_two_weylRep_one_mul`).
-/

namespace QuantumGroup

open QuantumInvariant CartanDatum WeightData

open scoped Kronecker TensorProduct

section Mixed

variable {K : Type*} [Field K] (s : Kˣ)

/-! ### The module of dimension `2` in matrix units -/

/-- On the module of dimension `2` of quantum `sl₂`, `E e_1 = e_0`. -/
theorem weylRep_one_E_eq_single (hs : (s : K) ^ 4 ≠ 1) (i : Fin 1) :
    weylRep s 1 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      Matrix.single 0 1 1 := by
  rw [weylRep_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.E, Sl2Weyl.up_apply, qInt_one]

/-- On the module of dimension `2` of quantum `sl₂`, `F e_0 = e_1`. -/
theorem weylRep_one_F_eq_single (hs : (s : K) ^ 4 ≠ 1) (i : Fin 1) :
    weylRep s 1 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      Matrix.single 1 0 1 := by
  rw [weylRep_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.F, Sl2Weyl.down_apply, qInt_one]

/-- On the module of dimension `2` of quantum `sl₂`, `K` is the diagonal matrix with the entries
`s², s⁻²`. -/
theorem weylRep_one_K_single_eq_diagonal (hs : (s : K) ^ 4 ≠ 1) :
    weylRep s 1 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      (Finsupp.single 0 1)) = Matrix.diagonal ![(s : K) ^ 2, ((s : K) ^ 2)⁻¹] := by
  rw [weylRep_K]
  congr 1
  funext j
  fin_cases j <;> simp [zpow_neg]

/-- On the module of dimension `2` of quantum `sl₂`, `K⁻¹` is the diagonal matrix with the
entries `s⁻², s²`. -/
theorem weylRep_one_K_neg_single_eq_diagonal (hs : (s : K) ^ 4 ≠ 1) :
    weylRep s 1 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      (-Finsupp.single 0 1)) = Matrix.diagonal ![((s : K) ^ 2)⁻¹, (s : K) ^ 2] := by
  rw [weylRep_K]
  congr 1
  funext j
  fin_cases j <;> simp [zpow_neg]

/-- The divided powers of `E` vanish on the module of dimension `2` of quantum `sl₂` from the
second on, whatever the parameter. -/
theorem weylRep_one_dividedPower_E_of_two_le (hs : (s : K) ^ 4 ≠ 1) (v : Kˣ) (i : Fin 1) {t : ℕ}
    (ht : 2 ≤ t) :
    weylRep s 1 hs (dividedPowerB v
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) t) = 0 := by
  unfold dividedPowerB
  rw [map_smul, map_pow, weylRep_E, pow_eq_zero_of_le ht (Sl2Weyl.E_pow_succ _ 1), smul_zero]

/-- The divided powers of `F` vanish on the module of dimension `2` of quantum `sl₂` from the
second on, whatever the parameter. -/
theorem weylRep_one_dividedPower_F_of_two_le (hs : (s : K) ^ 4 ≠ 1) (v : Kˣ) (i : Fin 1) {t : ℕ}
    (ht : 2 ≤ t) :
    weylRep s 1 hs (dividedPowerB v
      (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) t) = 0 := by
  unfold dividedPowerB
  rw [map_smul, map_pow, weylRep_F, pow_eq_zero_of_le ht (Sl2Weyl.F_pow_succ _ 1), smul_zero]

/-! ### The factor of one letter -/

/-- The sum over `t` of the factor of one letter of the product formula, when the divided
powers vanish from the second on in one of the two modules: it is `1 + (v - v⁻¹) E ⊗ F`. -/
theorem finsum_smul_tmul_of_two_le {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (v : Kˣ) (e : ℕ → A) (f : ℕ → B) (he : e 0 = 1) (hf : f 0 = 1)
    (h2 : ∀ t, 2 ≤ t → e t = 0 ∨ f t = 0) :
    ∑ᶠ t : ℕ, (((v ^ (t * (t + 1) / 2) : Kˣ) : K) * (1 - ((v ^ (-2 : ℤ) : Kˣ) : K)) ^ t *
        qFactorial v t) • (e t ⊗ₜ[K] f t) =
      1 + ((v : K) - (v : K)⁻¹) • (e 1 ⊗ₜ[K] f 1) := by
  rw [finsum_nat_eq_sum_range _ 2]
  · simp [Finset.sum_range_succ, he, hf, qFactorial, qInt, Algebra.TensorProduct.one_def]
    congr 1
    have hv0 : (v : K) ≠ 0 := v.ne_zero
    field_simp
  · intro t ht
    rcases h2 t ht with h | h <;> simp [h]

/-! ### The two braidings -/

/-- The braiding `V ⊗ W → W ⊗ V` of the module `V` of dimension `2` of quantum `sl₂` with the
module `W` of dimension `3`, along the longest word `[0]`, when `v = s ^ 2` is not a root of
unity: on `W ⊗ V`, the diagonal matrix with the entry `s ^ ((2 - 2 b) (1 - 2 a))` at
`e_b ⊗ e_a`, times `1 + (v - v⁻¹) E ⊗ F` with `E` acting on `W` and `F` on `V`, after the
exchange of the two factors.  Only the first divided powers enter, because `F^(2)` vanishes
on `V`. -/
theorem braiding_weylRep_one_weylRep_two (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] =
      (Matrix.diagonal (fun p : Fin 3 × Fin 2 =>
          ((s ^ ((2 - 2 * ((p.1 : ℕ) : ℤ)) * (1 - 2 * ((p.2 : ℕ) : ℤ))) : Kˣ) : K)) *
        (1 + ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) •
          ((((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • Matrix.single 0 1 1 + Matrix.single 1 2 1) ⊗ₖ
            Matrix.single 1 0 1))).submatrix id Prod.swap := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d 0 = s ^ 2 := typeA_one_param s
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_smul_tmul_of_two_le _ _ _ (by rw [dividedPower_zero, map_one])
      (by rw [dividedPower_zero, map_one])
      (fun t ht => Or.inr (weylRep_one_dividedPower_F_of_two_le s hs _ 0 ht)),
    map_mul, kroneckerAlgEquiv_finsum_smul_tmul_diagonal_pair
      (fun μ ν => ((s ^ (typeA 1).scaledWeightForm μ ν : Kˣ) : K)) _ _ _ _
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s 2 hs))
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s 1 hs)),
    dividedPower_one, dividedPower_one, weylRep_two_E_eq_single, weylRep_one_F_eq_single, hv]
  simp only [map_add, map_one, map_smul, Matrix.kroneckerAlgEquiv_apply,
    kroneckerLinearEquiv_tmul, scaledWeightForm_typeA_one_eq]
  congr 3

/-- The braiding `W ⊗ V → V ⊗ W` of the module `W` of dimension `3` of quantum `sl₂` with the
module `V` of dimension `2`, along the longest word `[0]`, when `v = s ^ 2` is not a root of
unity: on `V ⊗ W`, the diagonal matrix with the entry `s ^ ((1 - 2 a) (2 - 2 b))` at
`e_a ⊗ e_b`, times `1 + (v - v⁻¹) E ⊗ F` with `E` acting on `V` and `F` on `W`, after the
exchange of the two factors. -/
theorem braiding_weylRep_two_weylRep_one (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0] =
      (Matrix.diagonal (fun p : Fin 2 × Fin 3 =>
          ((s ^ ((1 - 2 * ((p.1 : ℕ) : ℤ)) * (2 - 2 * ((p.2 : ℕ) : ℤ))) : Kˣ) : K)) *
        (1 + ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) •
          (Matrix.single 0 1 1 ⊗ₖ
            (Matrix.single 1 0 1 +
              ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹) • Matrix.single 2 1 1)))).submatrix
        id Prod.swap := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d 0 = s ^ 2 := typeA_one_param s
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_smul_tmul_of_two_le _ _ _ (by rw [dividedPower_zero, map_one])
      (by rw [dividedPower_zero, map_one])
      (fun t ht => Or.inl (weylRep_one_dividedPower_E_of_two_le s hs _ 0 ht)),
    map_mul, kroneckerAlgEquiv_finsum_smul_tmul_diagonal_pair
      (fun μ ν => ((s ^ (typeA 1).scaledWeightForm μ ν : Kˣ) : K)) _ _ _ _
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s 1 hs))
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s 2 hs)),
    dividedPower_one, dividedPower_one, weylRep_one_E_eq_single, weylRep_two_F_eq_single, hv]
  simp only [map_add, map_one, map_smul, Matrix.kroneckerAlgEquiv_apply,
    kroneckerLinearEquiv_tmul, scaledWeightForm_typeA_one_eq]
  congr 3

/-- The braiding `V ⊗ W → W ⊗ V` of the modules of dimensions `2` and `3` of quantum `sl₂`, on
the basis `e_a ⊗ e_b` of `V ⊗ W`, when `v = s ^ 2` is not a root of unity.  The lowering operator
acts on the first factor `V` and the raising operator on the second factor `W`:
`e_0 ⊗ e_2 ↦ s⁻² e_2 ⊗ e_0 + (s² - s⁻²) e_1 ⊗ e_1`. -/
theorem braiding_weylRep_one_weylRep_two_mulVec_single (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 0) 1) =
        (s : K) ^ 2 • Pi.single (0, 0) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 1) 1) =
        Pi.single (1, 0) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 2) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (2, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (1, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 0) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 1) 1) =
        Pi.single (1, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 2) 1) =
        (s : K) ^ 2 • Pi.single (2, 1) 1 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_weylRep_one_weylRep_two s hs hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [submatrix_swap_mulVec_single]
    simp [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, kronecker_mulVec_single, diagonal_mulVec_single_one,
      Matrix.single_apply, -Matrix.mulVec_single]
  all_goals (match_scalars; ring1)

/-- The braiding `W ⊗ V → V ⊗ W` of the modules of dimensions `3` and `2` of quantum `sl₂`, on
the basis `e_b ⊗ e_a` of `W ⊗ V`, when `v = s ^ 2` is not a root of unity:
`e_0 ⊗ e_1 ↦ s⁻² e_1 ⊗ e_0 + (s² - s⁻²) e_0 ⊗ e_1` and
`e_1 ⊗ e_1 ↦ e_1 ⊗ e_1 + s⁻² (s⁴ - s⁻⁴) e_0 ⊗ e_2`. -/
theorem braiding_weylRep_two_weylRep_one_mulVec_single (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (0, 0) 1) =
        (s : K) ^ 2 • Pi.single (0, 0) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (0, 1) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (1, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (1, 0) 1) =
        Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (1, 1) 1) =
        Pi.single (1, 1) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) • Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (2, 0) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (2, 1) 1) =
        (s : K) ^ 2 • Pi.single (1, 2) 1 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_weylRep_two_weylRep_one s hs hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [submatrix_swap_mulVec_single]
    simp [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, kronecker_mulVec_single, diagonal_mulVec_single_one,
      Matrix.single_apply, -Matrix.mulVec_single]
  all_goals (match_scalars; ring1)

/-! ### Properties -/

/-- The double braiding `V ⊗ W → W ⊗ V → V ⊗ W` of the modules of dimensions `2` and `3` of
quantum `sl₂` satisfies `(c' c - s⁴) (c' c - s⁻⁸) = 0`: its eigenvalues are `s⁴` on the summand of
dimension `4` of `V ⊗ W` and `s⁻⁸` on the summand of dimension `2`, the quotients
`θ_4 / (θ_2 θ_3)` and `θ_2 / (θ_2 θ_3)` of the twists `θ_(n + 1) = s ^ (n (n + 2))` of the
modules of dimension `n + 1`. -/
theorem braiding_weylRep_two_weylRep_one_mul (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0] *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] - (s : K) ^ 4 • 1) *
      (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0] *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] - ((s : K) ^ 8)⁻¹ • 1) = 0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ :=
    braiding_weylRep_one_weylRep_two_mulVec_single s hs hq
  obtain ⟨k00, k01, k10, k11, k20, k21⟩ :=
    braiding_weylRep_two_weylRep_one_mulVec_single s hs hq
  generalize braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] = c at *
  generalize braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0] = c' at *
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.zero_mulVec, h00, h01, h02, h10, h11, h12, k00, k01, k10, k11, k20, k21,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals (match_scalars <;> first | ring1 | (field_simp; ring1))

/-- The braiding `c : V ⊗ W → W ⊗ V` of the modules of dimensions `2` and `3` of quantum `sl₂`
intertwines the actions of `E` on the two tensor products, through the coproduct
`Δ E = E ⊗ 1 + K ⊗ E`: `c (E_V ⊗ 1 + K_V ⊗ E_W) = (E_W ⊗ 1 + K_W ⊗ E_V) c`. -/
theorem braiding_weylRep_one_weylRep_two_comm_E (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] *
        (weylRep s 1 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            (1 : Matrix (Fin 3) (Fin 3) K) +
          weylRep s 1 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (Finsupp.single 0 1)) ⊗ₖ
            weylRep s 2 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) =
      (weylRep s 2 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) K) +
          weylRep s 2 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (Finsupp.single 0 1)) ⊗ₖ
            weylRep s 1 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ :=
    braiding_weylRep_one_weylRep_two_mulVec_single s hs hq
  rw [weylRep_one_E_eq_single, weylRep_two_E_eq_single, weylRep_one_K_single_eq_diagonal,
    weylRep_two_K_single_eq_diagonal]
  generalize braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] = c at *
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul]
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Matrix.mulVec_zero, single_kronecker_one_mulVec_single,
      diagonal_kronecker_single_mulVec_single, h00, h01, h02, h10, h11, h12, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.isValue, ↓reduceIte, Matrix.cons_val]
  all_goals (match_scalars <;> first | ring1 | (field_simp <;> ring1))

/-- The braiding `c : V ⊗ W → W ⊗ V` of the modules of dimensions `2` and `3` of quantum `sl₂`
intertwines the actions of `F` on the two tensor products, through the coproduct
`Δ F = F ⊗ K⁻¹ + 1 ⊗ F`: `c (F_V ⊗ K_W⁻¹ + 1 ⊗ F_W) = (F_W ⊗ K_V⁻¹ + 1 ⊗ F_V) c`. -/
theorem braiding_weylRep_one_weylRep_two_comm_F (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] *
        (weylRep s 1 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            weylRep s 2 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (-Finsupp.single 0 1)) +
          (1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ
            weylRep s 2 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) =
      (weylRep s 2 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            weylRep s 1 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (-Finsupp.single 0 1)) +
          (1 : Matrix (Fin 3) (Fin 3) K) ⊗ₖ
            weylRep s 1 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ :=
    braiding_weylRep_one_weylRep_two_mulVec_single s hs hq
  rw [weylRep_one_F_eq_single, weylRep_two_F_eq_single, weylRep_one_K_neg_single_eq_diagonal,
    weylRep_two_K_neg_single_eq_diagonal]
  generalize braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] = c at *
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul]
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Matrix.mulVec_zero, one_kronecker_single_mulVec_single,
      single_kronecker_diagonal_mulVec_single, h00, h01, h02, h10, h11, h12, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.isValue, ↓reduceIte, Matrix.cons_val]
  all_goals (match_scalars <;> first | ring1 | (field_simp <;> ring1))

end Mixed

end QuantumGroup
