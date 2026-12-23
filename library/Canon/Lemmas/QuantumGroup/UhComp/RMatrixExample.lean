/-
The universal R-matrix of the h-adic quantum group of type A₁ × A₁ with a parameter for each of
the two components, in the tensor square of a four-dimensional representation.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrix
import Canon.Lemmas.QuantumGroup.UhComp.Example
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The universal R-matrix of `UhComp.ofSeries` in type `A₁ × A₁`

The Dynkin diagram of type `A₁ × A₁` has two vertices and no edge, so a family of parameters for
`QuantumGroup.UhComp.ofSeries` is a pair of power series `t₀`, `t₁`.  On `k⟦X⟧² ⊗ k⟦X⟧²` the
generators of the vertex `0` act on the first factor and those of the vertex `1` on the second, by
the matrices of the vector representation of `𝔰𝔩₂`.  This file computes the image of the universal
R-matrix `QuantumGroup.UhComp.rMatrixOp.ofSeries` along the word `[0, 1]` in the tensor square of
this representation: it is the product of the matrices
`diag (e^{± t_i h / 2}) (1 + (v_i - v_i⁻¹) • F_i ⊗ E_i)`, `v_i = e^{t_i h}`, of the two vertices,
each formed with the parameter of its own component.

## Main statements

* `QuantumGroup.UhB.rMatrixOp_pair_of_cartan_eq_zero`: the element `D Θ⁻¹` of `UhB` along two
  commuting letters.
* `QuantumGroup.UhB.cartan_typeA1A1`, `QuantumGroup.UhB.map_rMatrixOp_typeA1A1`: the Cartan part
  of type `A₁ × A₁`, and the image of `D Θ⁻¹` in the tensor square of a representation in which
  the generators `E_i` have square zero.
* `QuantumGroup.UhComp.ofSeries.map_classMap_rMatrixOp_zero`,
  `QuantumGroup.UhComp.ofSeries.map_classMap_rMatrixOp_one`: the images of the factors of the two
  components.
* `QuantumGroup.UhComp.ofSeries.map_rMatrixOp_typeA1A1`: the image of the universal R-matrix.
* `QuantumGroup.UhComp.ofSeries.coeff_one_map_rMatrixOp_typeA1A1`: its linear terms are `2 a₀`,
  `2 a₁` at the entries of `F_0 ⊗ E_0`, `F_1 ⊗ E_1`, for the constant coefficients `a₀`, `a₁` of the
  two parameters.
-/

namespace QuantumGroup

open PowerSeries Kronecker

namespace UhB

section Pair

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The element `D Θ⁻¹` along two commuting letters.**  Along a word `[i, j]` with
`a i j = 0` the element `D Θ⁻¹` is the diagonal part times the `q`-exponentials
`exp_{v_i⁻²} ((v_i - v_i⁻¹) • F_i ⊗̂ E_i)` and `exp_{v_j⁻²} ((v_j - v_j⁻¹) • F_j ⊗̂ E_j)` of the
two letters, `v_i = e^{t h d_i}`. -/
theorem rMatrixOp_pair_of_cartan_eq_zero (hC : C.IsFiniteType) {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = 0) :
    rMatrixOp k C t hC [i, j] =
      rMatrix.cartan k C t t *
        (Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
              Hadic.tmul k (F k C t i) (E k C t i)) *
          Hadic.qExp k (((q k t ^ C.d j) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            ((((q k t ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
              Hadic.tmul k (F k C t j) (E k C t j))) := by
  have e : (List.ofFn fun r : Fin [i, j].length =>
        Hadic.qExp k (((q k t ^ C.d ([i, j].get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d ([i, j].get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d ([i, j].get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C t [i, j] r) (posRootVector k C t [i, j] r))).prod =
      Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k
              (rootVectorF (q k t) C (E k C t) (F k C t) (fun i => (K k C t i : UhB k C t))
                (fun i => ((K k C t i)⁻¹ : (UhB k C t)ˣ)) [i, j] ⟨0, Nat.succ_pos _⟩)
              (rootVectorE (q k t) C (E k C t) (F k C t) (fun i => (K k C t i : UhB k C t))
                (fun i => ((K k C t i)⁻¹ : (UhB k C t)ˣ)) [i, j] ⟨0, Nat.succ_pos _⟩)) *
        (Hadic.qExp k (((q k t ^ C.d j) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k
              (rootVectorF (q k t) C (E k C t) (F k C t) (fun i => (K k C t i : UhB k C t))
                (fun i => ((K k C t i)⁻¹ : (UhB k C t)ˣ)) [i, j] (1 : Fin 2))
              (rootVectorE (q k t) C (E k C t) (F k C t) (fun i => (K k C t i : UhB k C t))
                (fun i => ((K k C t i)⁻¹ : (UhB k C t)ˣ)) [i, j] (1 : Fin 2))) * 1) := rfl
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi, completedTensorComm_map_quasi, e, mul_one,
    rootVectorE_cons_zero, rootVectorF_cons_zero,
    rootVectorE_pair_of_cartan_eq_zero _ _ _ _ _ hij h,
    rootVectorF_pair_of_cartan_eq_zero _ _ _ _ _ hij h]

end Pair

section TypeA1A1

open CartanDatum

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- In type `A₁ × A₁` the matrix `(d_i a_ij)` is `diag (2, 2)` and its inverse `(c_ij)` is
`diag (1/2, 1/2)`. -/
theorem invPairing_typeA1A1 : rMatrix.invPairing typeA1A1 = !![1 / 2, 0; 0, 1 / 2] := by
  have hP : (Matrix.of fun i j => (typeA1A1.pairing i j : ℚ)) = !![2, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [CartanDatum.pairing, typeA1A1, CartanDatum.ofSymm]
  rw [rMatrix.invPairing, hP]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Cartan part in type `A₁ × A₁`.**  The matrix `(d_i c_ij d_j)` is `diag (1/2, 1/2)`,
so the Cartan part is `exp (s h • (1/2 • H_0 ⊗̂ H_0 + 1/2 • H_1 ⊗̂ H_1))`. -/
theorem cartan_typeA1A1 (s : k⟦X⟧) :
    rMatrix.cartan k typeA1A1 t s =
      Hadic.exp k ((X * s : k⟦X⟧) •
        ((PowerSeries.C (algebraMap ℚ k (1 / 2)) : k⟦X⟧) •
            Hadic.tmul k (H k typeA1A1 t 0) (H k typeA1A1 t 0) +
          (PowerSeries.C (algebraMap ℚ k (1 / 2)) : k⟦X⟧) •
            Hadic.tmul k (H k typeA1A1 t 1) (H k typeA1A1 t 1))) := by
  have h00 : ((typeA1A1.d 0 : ℚ) * rMatrix.invPairing typeA1A1 0 0 * typeA1A1.d 0) = 1 / 2 := by
    rw [invPairing_typeA1A1]
    norm_num [typeA1A1_d]
  have h01 : ((typeA1A1.d 0 : ℚ) * rMatrix.invPairing typeA1A1 0 1 * typeA1A1.d 1) = 0 := by
    rw [invPairing_typeA1A1]
    norm_num [typeA1A1_d]
  have h10 : ((typeA1A1.d 1 : ℚ) * rMatrix.invPairing typeA1A1 1 0 * typeA1A1.d 0) = 0 := by
    rw [invPairing_typeA1A1]
    norm_num [typeA1A1_d]
  have h11 : ((typeA1A1.d 1 : ℚ) * rMatrix.invPairing typeA1A1 1 1 * typeA1A1.d 1) = 1 / 2 := by
    rw [invPairing_typeA1A1]
    norm_num [typeA1A1_d]
  unfold rMatrix.cartan
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, h10, h11]
  simp only [map_zero, zero_smul, add_zero, zero_add]

variable {k t}
variable (σ : UhB k typeA1A1 t →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
  (Ψ : Hadic.completedTensor k (UhB k typeA1A1 t) (UhB k typeA1A1 t) →ₐ[k⟦X⟧]
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧)

/-- In the tensor square of a representation `σ` in which `E_i` has square zero, the
`q`-exponential of a multiple `c • F_i ⊗̂ E_i`, with `c` divisible by `h`, is
`1 + c • σ (F_i) ⊗ σ (E_i)`, at every base. -/
theorem map_qExp_smul_tmul_F_E_of_sq (hΨ : ∀ a b, Ψ (Hadic.tmul k a b) = σ a ⊗ₖ σ b) (i : Fin 2)
    (hE : σ (E k typeA1A1 t i) * σ (E k typeA1A1 t i) = 0) (p : k⟦X⟧) {c : k⟦X⟧}
    (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Ψ (Hadic.qExp k p (c • Hadic.tmul k (F k typeA1A1 t i) (E k typeA1A1 t i))) =
      1 + c • (σ (F k typeA1A1 t i) ⊗ₖ σ (E k typeA1A1 t i)) := by
  obtain ⟨c', rfl⟩ := hc
  rw [Hadic.map_qExp_of_sq_eq_zero k Ψ p
    ⟨c' • Hadic.tmul k (F k typeA1A1 t i) (E k typeA1A1 t i), by rw [mul_smul]⟩
    (by rw [map_smul, hΨ, smul_pow, pow_two (Matrix.kroneckerMap _ _ _),
      ← Matrix.mul_kronecker_mul, hE, Matrix.kronecker_zero, smul_zero]),
    map_smul, hΨ]

/-- **The element `D Θ⁻¹` of type `A₁ × A₁` in a tensor square.**  Let `σ` be a representation
of `UhB k typeA1A1 t` by matrices in which `E_0` and `E_1` have square zero, and let `Ψ` be an
algebra map on the completed tensor square with `Ψ (a ⊗̂ b) = σ a ⊗ₖ σ b`.  The image of
`D Θ⁻¹` along the word `[0, 1]` is the image of the diagonal part times
`(1 + (v - v⁻¹) • F_0 ⊗ E_0) (1 + (v - v⁻¹) • F_1 ⊗ E_1)`, `v = e^{t h}`. -/
theorem map_rMatrixOp_typeA1A1 (hC : typeA1A1.IsFiniteType)
    (hΨ : ∀ a b, Ψ (Hadic.tmul k a b) = σ a ⊗ₖ σ b)
    (hE : ∀ i, σ (E k typeA1A1 t i) * σ (E k typeA1A1 t i) = 0) :
    Ψ (rMatrixOp k typeA1A1 t hC [0, 1]) =
      Ψ (rMatrix.cartan k typeA1A1 t t) *
        ((1 + (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            (σ (F k typeA1A1 t 0) ⊗ₖ σ (E k typeA1A1 t 0))) *
          (1 + (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            (σ (F k typeA1A1 t 1) ⊗ₖ σ (E k typeA1A1 t 1)))) := by
  have h0 := exists_q_pow_sub_inv_eq k t 1
  rw [pow_one] at h0
  rw [rMatrixOp_pair_of_cartan_eq_zero k typeA1A1 t hC (by decide)
    (typeA1A1_cartan_of_ne (by decide)), typeA1A1_d, typeA1A1_d, pow_one, map_mul, map_mul,
    map_qExp_smul_tmul_F_E_of_sq σ Ψ hΨ 0 (hE 0) _ h0,
    map_qExp_smul_tmul_F_E_of_sq σ Ψ hΨ 1 (hE 1) _ h0]

/-- The image of the Cartan part of type `A₁ × A₁` in a tensor square is the exponential of
`s h • (1/2 • σ (H_0) ⊗ σ (H_0) + 1/2 • σ (H_1) ⊗ σ (H_1))`. -/
theorem map_cartan_typeA1A1 (hΨ : ∀ a b, Ψ (Hadic.tmul k a b) = σ a ⊗ₖ σ b) (s : k⟦X⟧) :
    Ψ (rMatrix.cartan k typeA1A1 t s) =
      Hadic.exp k ((X * s : k⟦X⟧) •
        ((PowerSeries.C (algebraMap ℚ k (1 / 2)) : k⟦X⟧) •
            (σ (H k typeA1A1 t 0) ⊗ₖ σ (H k typeA1A1 t 0)) +
          (PowerSeries.C (algebraMap ℚ k (1 / 2)) : k⟦X⟧) •
            (σ (H k typeA1A1 t 1) ⊗ₖ σ (H k typeA1A1 t 1)))) := by
  rw [cartan_typeA1A1, Hadic.map_exp k Ψ ⟨_, mul_smul _ _ _⟩, map_smul, map_add, map_smul,
    map_smul, hΨ, hΨ]

end TypeA1A1

end UhB

namespace UhComp.ofSeries

open CartanDatum

section Matrices

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The Cartan datum of type `A₁ × A₁` is of finite type. -/
theorem typeA1A1_isFiniteType : typeA1A1.IsFiniteType :=
  isFiniteType_of_fin_two _ (by decide)

omit [Algebra ℚ k] in
/-- The matrices of `E_0` and `E_1` on the tensor square of `k²` have square zero. -/
theorem pairE_mul_pairE_self (i : Fin 2) : pairE k i * pairE k i = 0 := by
  have h0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 0, 0] = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  fin_cases i <;> simp [pairE, ← Matrix.mul_kronecker_mul, h0]

/-- The exponential of `s h c • H_0 ⊗ H_0` on the tensor square of `k⟦X⟧² ⊗ k⟦X⟧²` is the
diagonal matrix with the entries `e^{± s h c}`, the sign being the product of the signs of the
weights of the first factors. -/
theorem exp_smul_kronecker_pairH_zero (s c : k⟦X⟧) :
    Hadic.exp k ((X * s : k⟦X⟧) • (c • (pairH k⟦X⟧ 0 ⊗ₖ pairH k⟦X⟧ 0))) =
      Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        ((UhB.q k (s * c * (![1, -1] x.1.1 * ![1, -1] x.2.1)) : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [pairH_zero_eq_diagonal, Matrix.diagonal_kronecker_diagonal]
  have hd : ((X * s : k⟦X⟧) • c • Matrix.diagonal fun mn : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      (PowerSeries.C (![1, -1] mn.1.1 : k) : k⟦X⟧) * PowerSeries.C (![1, -1] mn.2.1 : k)) =
      Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        X * (s * c * (![1, -1] x.1.1 * ![1, -1] x.2.1) : k⟦X⟧) := by
    refine Matrix.ext fun x y => ?_
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
      fin_cases x1 <;> fin_cases x3 <;> simp <;> ring
    · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.smul_apply]
  rw [hd, Hadic.exp_diagonal k fun x => by simp]
  rfl

/-- The exponential of `s h c • H_1 ⊗ H_1` on the tensor square of `k⟦X⟧² ⊗ k⟦X⟧²` is the
diagonal matrix with the entries `e^{± s h c}`, the sign being the product of the signs of the
weights of the second factors. -/
theorem exp_smul_kronecker_pairH_one (s c : k⟦X⟧) :
    Hadic.exp k ((X * s : k⟦X⟧) • (c • (pairH k⟦X⟧ 1 ⊗ₖ pairH k⟦X⟧ 1))) =
      Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        ((UhB.q k (s * c * (![1, -1] x.1.2 * ![1, -1] x.2.2)) : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [pairH_one_eq_diagonal, Matrix.diagonal_kronecker_diagonal]
  have hd : ((X * s : k⟦X⟧) • c • Matrix.diagonal fun mn : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      (PowerSeries.C (![1, -1] mn.1.2 : k) : k⟦X⟧) * PowerSeries.C (![1, -1] mn.2.2 : k)) =
      Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        X * (s * c * (![1, -1] x.1.2 * ![1, -1] x.2.2) : k⟦X⟧) := by
    refine Matrix.ext fun x y => ?_
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
      fin_cases x2 <;> fin_cases x4 <;> simp <;> ring
    · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.smul_apply]
  rw [hd, Hadic.exp_diagonal k fun x => by simp]
  rfl

end Matrices

section TypeA1A1

variable {k : Type*} [CommRing k] [Algebra ℚ k] {t : typeA1A1.Component → k⟦X⟧}
variable (ρ : ofSeries k typeA1A1 t →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (ofSeries k typeA1A1 t) (ofSeries k typeA1A1 t) →ₐ[k⟦X⟧]
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧)

/-- **The factor of the first component.**  In the tensor square of the representation on
`k⟦X⟧² ⊗ k⟦X⟧²`, the image under the class map of the component of the vertex `0` of the
element `D Θ⁻¹` of the algebra at the parameter of that component is
`diag (e^{± t₀ h / 2}) (1 + (v₀ - v₀⁻¹) • F_0 ⊗ E_0)`, `v₀ = e^{t₀ h}`. -/
theorem map_classMap_rMatrixOp_zero (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    Φ (Hadic.completedTensorMap k (classMap k typeA1A1 t (typeA1A1.component 0))
        (classMap k typeA1A1 t (typeA1A1.component 0))
        (UhB.rMatrixOp k typeA1A1 (t (typeA1A1.component 0)) hC [0, 1])) =
      (Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
          ((UhB.q k (t (typeA1A1.component 0) * PowerSeries.C (algebraMap ℚ k (1 / 2)) *
            (![1, -1] x.1.1 * ![1, -1] x.2.1)) : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((UhB.q k (t (typeA1A1.component 0)) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((UhB.q k (t (typeA1A1.component 0)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (pairF k⟦X⟧ 0 ⊗ₖ pairE k⟦X⟧ 0)) := by
  have h01 : typeA1A1.component 1 ≠ typeA1A1.component 0 := typeA1A1_component_zero_ne_one.symm
  have hΨ : ∀ a b, (Φ.comp (Hadic.completedTensorMap k
      (classMap k typeA1A1 t (typeA1A1.component 0))
      (classMap k typeA1A1 t (typeA1A1.component 0)))) (Hadic.tmul k a b) =
      (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 0))) a ⊗ₖ
        (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 0))) b := fun a b => by
    rw [AlgHom.comp_apply, Hadic.completedTensorMap_tmul, hΦ]
    rfl
  have hσE : ∀ i, (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 0)))
      (UhB.E k typeA1A1 (t (typeA1A1.component 0)) i) *
      (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 0)))
        (UhB.E k typeA1A1 (t (typeA1A1.component 0)) i) = 0 := fun i => by
    rw [AlgHom.comp_apply]
    fin_cases i
    · change ρ (classMap k typeA1A1 t (typeA1A1.component 0) (UhB.E k typeA1A1 _ 0)) *
        ρ (classMap k typeA1A1 t (typeA1A1.component 0) (UhB.E k typeA1A1 _ 0)) = 0
      rw [classMap_E_of_mem rfl, hE, pairE_mul_pairE_self]
    · change ρ (classMap k typeA1A1 t (typeA1A1.component 0) (UhB.E k typeA1A1 _ 1)) *
        ρ (classMap k typeA1A1 t (typeA1A1.component 0) (UhB.E k typeA1A1 _ 1)) = 0
      rw [classMap_E_of_not_mem h01, map_zero, mul_zero]
  have key := UhB.map_rMatrixOp_typeA1A1 _ _ hC hΨ hσE
  rw [UhB.map_cartan_typeA1A1 _ _ hΨ] at key
  simp only [AlgHom.comp_apply] at key
  rw [classMap_E_of_mem rfl, classMap_F_of_mem rfl, classMap_H_of_mem rfl,
    classMap_E_of_not_mem h01, classMap_F_of_not_mem h01, classMap_H_of_not_mem h01, hE, hF, hH,
    map_zero, Matrix.zero_kronecker, smul_zero, smul_zero, add_zero, add_zero, mul_one,
    exp_smul_kronecker_pairH_zero] at key
  exact key

/-- **The factor of the second component.**  In the tensor square of the representation on
`k⟦X⟧² ⊗ k⟦X⟧²`, the image under the class map of the component of the vertex `1` of the
element `D Θ⁻¹` of the algebra at the parameter of that component is
`diag (e^{± t₁ h / 2}) (1 + (v₁ - v₁⁻¹) • F_1 ⊗ E_1)`, `v₁ = e^{t₁ h}`. -/
theorem map_classMap_rMatrixOp_one (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    Φ (Hadic.completedTensorMap k (classMap k typeA1A1 t (typeA1A1.component 1))
        (classMap k typeA1A1 t (typeA1A1.component 1))
        (UhB.rMatrixOp k typeA1A1 (t (typeA1A1.component 1)) hC [0, 1])) =
      (Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
          ((UhB.q k (t (typeA1A1.component 1) * PowerSeries.C (algebraMap ℚ k (1 / 2)) *
            (![1, -1] x.1.2 * ![1, -1] x.2.2)) : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((UhB.q k (t (typeA1A1.component 1)) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((UhB.q k (t (typeA1A1.component 1)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (pairF k⟦X⟧ 1 ⊗ₖ pairE k⟦X⟧ 1)) := by
  have h01 : typeA1A1.component 0 ≠ typeA1A1.component 1 := typeA1A1_component_zero_ne_one
  have hΨ : ∀ a b, (Φ.comp (Hadic.completedTensorMap k
      (classMap k typeA1A1 t (typeA1A1.component 1))
      (classMap k typeA1A1 t (typeA1A1.component 1)))) (Hadic.tmul k a b) =
      (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 1))) a ⊗ₖ
        (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 1))) b := fun a b => by
    rw [AlgHom.comp_apply, Hadic.completedTensorMap_tmul, hΦ]
    rfl
  have hσE : ∀ i, (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 1)))
      (UhB.E k typeA1A1 (t (typeA1A1.component 1)) i) *
      (ρ.comp (classMap k typeA1A1 t (typeA1A1.component 1)))
        (UhB.E k typeA1A1 (t (typeA1A1.component 1)) i) = 0 := fun i => by
    rw [AlgHom.comp_apply]
    fin_cases i
    · change ρ (classMap k typeA1A1 t (typeA1A1.component 1) (UhB.E k typeA1A1 _ 0)) *
        ρ (classMap k typeA1A1 t (typeA1A1.component 1) (UhB.E k typeA1A1 _ 0)) = 0
      rw [classMap_E_of_not_mem h01, map_zero, mul_zero]
    · change ρ (classMap k typeA1A1 t (typeA1A1.component 1) (UhB.E k typeA1A1 _ 1)) *
        ρ (classMap k typeA1A1 t (typeA1A1.component 1) (UhB.E k typeA1A1 _ 1)) = 0
      rw [classMap_E_of_mem rfl, hE, pairE_mul_pairE_self]
  have key := UhB.map_rMatrixOp_typeA1A1 _ _ hC hΨ hσE
  rw [UhB.map_cartan_typeA1A1 _ _ hΨ] at key
  simp only [AlgHom.comp_apply] at key
  rw [classMap_E_of_mem rfl, classMap_F_of_mem rfl, classMap_H_of_mem rfl,
    classMap_E_of_not_mem h01, classMap_F_of_not_mem h01, classMap_H_of_not_mem h01, hE, hF, hH,
    map_zero, Matrix.zero_kronecker, smul_zero, smul_zero, zero_add, add_zero, one_mul,
    exp_smul_kronecker_pairH_one] at key
  exact key

/-- **The universal R-matrix of type `A₁ × A₁` with two parameters.**  Let `ρ` be a
representation of `UhComp.ofSeries k typeA1A1 t` on `k⟦X⟧² ⊗ k⟦X⟧²` in which the generators act by
the matrices `pairE`, `pairF`, `pairH`, and let `Φ` be an algebra map on the completed tensor square
with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`.  The image of the universal R-matrix along the word `[0, 1]` is the
product of the matrices `diag (e^{± t_i h / 2}) (1 + (v_i - v_i⁻¹) • F_i ⊗ E_i)` of the two
vertices, `v_i = e^{t_i h}`, each at the parameter `t_i` of its own component. -/
theorem map_rMatrixOp_typeA1A1 (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) =
      ((Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
          ((UhB.q k (t (typeA1A1.component 0) * PowerSeries.C (algebraMap ℚ k (1 / 2)) *
            (![1, -1] x.1.1 * ![1, -1] x.2.1)) : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((UhB.q k (t (typeA1A1.component 0)) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((UhB.q k (t (typeA1A1.component 0)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (pairF k⟦X⟧ 0 ⊗ₖ pairE k⟦X⟧ 0))) *
      ((Matrix.diagonal fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
          ((UhB.q k (t (typeA1A1.component 1) * PowerSeries.C (algebraMap ℚ k (1 / 2)) *
            (![1, -1] x.1.2 * ![1, -1] x.2.2)) : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((UhB.q k (t (typeA1A1.component 1)) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((UhB.q k (t (typeA1A1.component 1)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (pairF k⟦X⟧ 1 ⊗ₖ pairE k⟦X⟧ 1))) := by
  rw [rMatrixOp_eq_list_prod k typeA1A1 t hC [0, 1]
    [typeA1A1.component 0, typeA1A1.component 1]
    (List.nodup_cons.2 ⟨by simpa using typeA1A1_component_zero_ne_one, List.nodup_singleton _⟩)
    (fun κ => by rcases typeA1A1_component_eq κ with h | h <;> simp [h]),
    List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, map_mul, map_classMap_rMatrixOp_zero ρ Φ hC hΦ hE hF hH,
    map_classMap_rMatrixOp_one ρ Φ hC hΦ hE hF hH]

/-- The entry of the image of the universal R-matrix from `(e₀ ⊗ e₀) ⊗ (e₁ ⊗ e₀)` to
`(e₁ ⊗ e₀) ⊗ (e₀ ⊗ e₀)`, the entry of `F_0 ⊗ E_0`: it is
`e^{-t₀ h / 2} (v₀ - v₀⁻¹) e^{t₁ h / 2}`, `v₀ = e^{t₀ h}`. -/
theorem map_rMatrixOp_typeA1A1_apply_zero (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) ((1, 0), (0, 0)) ((0, 0), (1, 0)) =
      ((UhB.q k (-(t (typeA1A1.component 0) * PowerSeries.C (algebraMap ℚ k (1 / 2)))) : k⟦X⟧ˣ) :
          k⟦X⟧) *
        (((UhB.q k (t (typeA1A1.component 0)) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((UhB.q k (t (typeA1A1.component 0)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        ((UhB.q k (t (typeA1A1.component 1) * PowerSeries.C (algebraMap ℚ k (1 / 2))) : k⟦X⟧ˣ) :
          k⟦X⟧) := by
  rw [map_rMatrixOp_typeA1A1 ρ Φ hC hΦ hE hF hH]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pairE, pairF,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]

/-- The entry of the image of the universal R-matrix from `(e₀ ⊗ e₀) ⊗ (e₀ ⊗ e₁)` to
`(e₀ ⊗ e₁) ⊗ (e₀ ⊗ e₀)`, the entry of `F_1 ⊗ E_1`: it is
`e^{t₀ h / 2} e^{-t₁ h / 2} (v₁ - v₁⁻¹)`, `v₁ = e^{t₁ h}`. -/
theorem map_rMatrixOp_typeA1A1_apply_one (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) ((0, 1), (0, 0)) ((0, 0), (0, 1)) =
      ((UhB.q k (t (typeA1A1.component 0) * PowerSeries.C (algebraMap ℚ k (1 / 2))) : k⟦X⟧ˣ) :
          k⟦X⟧) *
        (((UhB.q k (-(t (typeA1A1.component 1) * PowerSeries.C (algebraMap ℚ k (1 / 2)))) :
          k⟦X⟧ˣ) : k⟦X⟧) *
        (((UhB.q k (t (typeA1A1.component 1)) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((UhB.q k (t (typeA1A1.component 1)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) := by
  rw [map_rMatrixOp_typeA1A1 ρ Φ hC hΦ hE hF hH]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pairE, pairF,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]

/-- The entry of the image of the universal R-matrix at `(e₀ ⊗ e₀) ⊗ (e₀ ⊗ e₀)`, an entry of
the diagonal part: it is `e^{t₀ h / 2} e^{t₁ h / 2}`. -/
theorem map_rMatrixOp_typeA1A1_apply_diag (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) ((0, 0), (0, 0)) ((0, 0), (0, 0)) =
      ((UhB.q k (t (typeA1A1.component 0) * PowerSeries.C (algebraMap ℚ k (1 / 2))) : k⟦X⟧ˣ) :
          k⟦X⟧) *
        ((UhB.q k (t (typeA1A1.component 1) * PowerSeries.C (algebraMap ℚ k (1 / 2))) : k⟦X⟧ˣ) :
          k⟦X⟧) := by
  rw [map_rMatrixOp_typeA1A1 ρ Φ hC hΦ hE hF hH]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pairE, pairF,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]

/-- The entry of the image of the universal R-matrix from `(e₁ ⊗ e₀) ⊗ (e₀ ⊗ e₀)` to
`(e₀ ⊗ e₀) ⊗ (e₁ ⊗ e₀)`, the entry of `E_0 ⊗ F_0`, vanishes. -/
theorem map_rMatrixOp_typeA1A1_apply_flip (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) ((0, 0), (1, 0)) ((1, 0), (0, 0)) = 0 := by
  rw [map_rMatrixOp_typeA1A1 ρ Φ hC hΦ hE hF hH]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pairE, pairF,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]

omit [Algebra ℚ k] in
/-- The linear coefficient of a product `a * c * b` of power series, with `c` divisible by `X`
and `a`, `b` of constant coefficient `1`, is the linear coefficient of `c`. -/
theorem coeff_one_mul_mul_of_constantCoeff {a c b : k⟦X⟧} (ha : constantCoeff a = 1)
    (hc : constantCoeff c = 0) (hb : constantCoeff b = 1) :
    coeff 1 (a * c * b) = coeff 1 c := by
  have ha' : coeff 0 a = 1 := by rw [coeff_zero_eq_constantCoeff_apply, ha]
  have hc' : coeff 0 c = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hc]
  have hb' : coeff 0 b = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hb]
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, ha', hc', hb']

/-- **The linear terms of the universal R-matrix of type `A₁ × A₁`.**  In the image of the
universal R-matrix along the word `[0, 1]`, the linear coefficients of the entry of `F_0 ⊗ E_0`,
of the entry of `F_1 ⊗ E_1` and of the diagonal entry at `(e₀ ⊗ e₀) ⊗ (e₀ ⊗ e₀)` are `2 a₀`,
`2 a₁` and `(a₀ + a₁) / 2`, where `a₀` and `a₁` are the constant coefficients of the parameters
of the two components: each vertex is deformed by the parameter of its own component. -/
theorem coeff_one_map_rMatrixOp_typeA1A1 (hC : typeA1A1.IsFiniteType)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hE : ∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) (hF : ∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i)
    (hH : ∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) :
    coeff 1 (Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) ((1, 0), (0, 0)) ((0, 0), (1, 0))) =
        2 * constantCoeff (t (typeA1A1.component 0)) ∧
      coeff 1 (Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) ((0, 1), (0, 0)) ((0, 0), (0, 1))) =
        2 * constantCoeff (t (typeA1A1.component 1)) ∧
      coeff 1 (Φ (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) ((0, 0), (0, 0)) ((0, 0), (0, 0))) =
        algebraMap ℚ k (1 / 2) * (constantCoeff (t (typeA1A1.component 0)) +
          constantCoeff (t (typeA1A1.component 1))) := by
  have hq : ∀ s : k⟦X⟧, constantCoeff ((UhB.q k s : k⟦X⟧ˣ) : k⟦X⟧) = 1 := fun s => by
    simpa using UhB.constantCoeff_q_zpow k s 1
  have hq1 : ∀ s : k⟦X⟧, coeff 1 ((UhB.q k s : k⟦X⟧ˣ) : k⟦X⟧) = constantCoeff s := fun s => by
    simpa using UhB.coeff_one_q_zpow s 1
  have h0 : ∀ s : k⟦X⟧, constantCoeff (((UhB.q k s : k⟦X⟧ˣ) : k⟦X⟧) -
      (((UhB.q k s)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) = 0 := fun s => by
    simpa using UhB.constantCoeff_q_pow_sub_inv k s 1
  have h1 : ∀ s : k⟦X⟧, coeff 1 (((UhB.q k s : k⟦X⟧ˣ) : k⟦X⟧) -
      (((UhB.q k s)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) = 2 * constantCoeff s := fun s => by
    simpa using UhB.coeff_one_q_pow_sub_inv k s 1
  refine ⟨?_, ?_, ?_⟩
  · rw [map_rMatrixOp_typeA1A1_apply_zero ρ Φ hC hΦ hE hF hH,
      coeff_one_mul_mul_of_constantCoeff (hq _) (h0 _) (hq _), h1]
  · rw [map_rMatrixOp_typeA1A1_apply_one ρ Φ hC hΦ hE hF hH, ← mul_assoc, mul_comm _ (_ - _),
      ← mul_assoc, mul_comm (_ - _), coeff_one_mul_mul_of_constantCoeff (hq _) (h0 _) (hq _), h1]
  · have e : ∀ a b : k⟦X⟧, constantCoeff a = 1 → constantCoeff b = 1 →
        coeff 1 (a * b) = coeff 1 a + coeff 1 b := fun a b ha hb => by
      have ha' : coeff 0 a = 1 := by rw [coeff_zero_eq_constantCoeff_apply, ha]
      have hb' : coeff 0 b = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hb]
      simp [coeff_mul, Finset.Nat.antidiagonal_succ, ha', hb', add_comm]
    rw [map_rMatrixOp_typeA1A1_apply_diag ρ Φ hC hΦ hE hF hH, e _ _ (hq _) (hq _), hq1, hq1,
      map_mul, map_mul, constantCoeff_C]
    ring

end TypeA1A1

end UhComp.ofSeries

end QuantumGroup
