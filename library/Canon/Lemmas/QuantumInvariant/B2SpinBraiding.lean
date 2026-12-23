/-
The braiding of the spin module of the quantum group of type `B₂`.
-/
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.QuantumInvariant.TensorSquareBasis
import Canon.Lemmas.QuantumGroup.B2SpinRMatrix
import Canon.Lemmas.QuantumGroup.DividedPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The braiding of the spin module of type `B₂`

The quantum group of the Cartan datum `B₂` is `Uq K (s ^ 2) (RootDatum.rootLattice typeB2)`: the
determinant of the Cartan matrix is `2`, the parameter is `v = s ^ 2`, and the parameters of the
two simple roots are `v_0 = v` (short) and `v_1 = v ^ 2` (long).  This is the smallest example in
which the symmetrizers `d i` of the Cartan datum are not all `1`.

* `QuantumInvariant.spinRep s hs`: the spin module, of dimension `4`, in the basis
  `e_0, e_1, e_2, e_3` of weights `(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)`.
* `QuantumGroup.braiding_spinRep_eq`: when `v` is not a root of unity, its braiding along a word
  is the R-matrix of the matrix data `spin4E`, `spin4F`, `spin4W`, after the flip.
-/

namespace QuantumInvariant

open QuantumGroup CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- The determinant of the Cartan matrix of `B₂` is `2`. -/
theorem index_typeB2 : typeB2.index = 2 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  simp [index, hc, Matrix.det_fin_two]

/-- For `s ^ 8 ≠ 1` the parameter `v = s ^ 2` of the quantum group of type `B₂` has
`v ^ 4 ≠ 1`. -/
theorem typeB2_param_pow_four_ne_one (hs : (s : K) ^ 8 ≠ 1) :
    ((s ^ typeB2.index : Kˣ) : K) ^ 4 ≠ 1 := by
  rw [index_typeB2]
  intro h
  apply hs
  have e2 : ((s ^ (2 : ℤ) : Kˣ) : K) = (s : K) ^ 2 := by norm_num
  rw [e2] at h
  calc (s : K) ^ 8 = ((s : K) ^ 2) ^ 4 := by ring
    _ = 1 := h

/-- The spin module of the quantum group of the Cartan datum `B₂`, with parameter `v = s ^ 2`,
as matrices in the basis `e_0, e_1, e_2, e_3`: `E_0 e_1 = e_0`, `E_0 e_3 = e_2`, `E_1 e_2 = e_1`,
`F_0 e_0 = e_1`, `F_0 e_2 = e_3`, `F_1 e_1 = e_2`, and `K_0`, `K_1` act by the diagonal matrices
with entries `v, v⁻¹, v, v⁻¹` and `1, v², v⁻², 1`.  It needs `s ^ 8 ≠ 1`. -/
noncomputable def spinRep (hs : (s : K) ^ 8 ≠ 1) :
    Uq K (s ^ typeB2.index) (RootDatum.rootLattice typeB2) →ₐ[K] Matrix (Fin 4) (Fin 4) K :=
  B2Spin.rep (s ^ typeB2.index) (typeB2_param_pow_four_ne_one s hs)

variable (hs : (s : K) ^ 8 ≠ 1)

/-- `E_i` acts on the spin module by the matrix `B2Spin.E i`. -/
@[simp]
theorem spinRep_E (i : Fin 2) :
    spinRep s hs (Uq.E K (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i) = B2Spin.E i :=
  B2Spin.rep_E _ _ i

/-- `F_i` acts on the spin module by the matrix `B2Spin.F i`. -/
@[simp]
theorem spinRep_F (i : Fin 2) :
    spinRep s hs (Uq.F K (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i) = B2Spin.F i :=
  B2Spin.rep_F _ _ i

/-- `K_i` acts on the spin module by the diagonal matrix `B2Spin.K v i` with `v = s ^ 2`. -/
@[simp]
theorem spinRep_K_single (i : Fin 2) :
    spinRep s hs (Uq.K K (s ^ typeB2.index) (RootDatum.rootLattice typeB2)
        (Finsupp.single i 1)) = B2Spin.K (s ^ typeB2.index) i :=
  B2Spin.rep_K _ _ i

/-- `K_i⁻¹` acts on the spin module by the diagonal matrix `B2Spin.Kinv v i`. -/
theorem spinRep_K_neg_single (i : Fin 2) :
    spinRep s hs (Uq.K K (s ^ typeB2.index) (RootDatum.rootLattice typeB2)
        (-Finsupp.single i 1)) = B2Spin.Kinv (s ^ typeB2.index) i := by
  have h := congrArg (spinRep s hs)
    (Uq.K_neg_mul_K (k := K) (q := s ^ typeB2.index) (R := RootDatum.rootLattice typeB2)
      (Finsupp.single i 1))
  rw [map_mul, map_one, spinRep_K_single] at h
  calc _ = spinRep s hs (Uq.K K (s ^ typeB2.index) (RootDatum.rootLattice typeB2)
        (-Finsupp.single i 1)) * (B2Spin.K (s ^ typeB2.index) i *
          B2Spin.Kinv (s ^ typeB2.index) i) := by
        rw [B2Spin.K_mul_Kinv, mul_one]
    _ = B2Spin.Kinv (s ^ typeB2.index) i := by rw [← mul_assoc, h, one_mul]

/-- The basis vector `e_a` of the spin module of type `B₂` is a weight vector, of the weight
with coordinates `WeightData.spin4Weight a` in the fundamental weights: `(1, 0)`, `(-1, 1)`,
`(1, -1)`, `(-1, 0)`. -/
theorem isWeightVector_single_spinRep (a : Fin 4) :
    IsWeightVector typeB2 s (spinRep s hs) (WeightData.spin4Weight a) (Pi.single a 1) := by
  intro i
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  rw [spinRep_K_single]
  fin_cases i <;> fin_cases a <;> funext b <;> fin_cases b <;>
    simp [B2Spin.K, WeightData.spin4Weight, Matrix.mulVec, dotProduct, Fin.sum_univ_four, d0, d1,
      zpow_neg]

end QuantumInvariant

namespace QuantumGroup

open QuantumInvariant CartanDatum WeightData

open scoped Kronecker TensorProduct

section B2Spin

variable {K : Type*} [Field K] (s : Kˣ)

/-- The weight projections of the spin module of type `B₂` are the coordinate projections onto
the basis vectors, of weights `(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)`. -/
theorem weightProj_spinRep (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) :
    weightProj typeB2 s (spinRep s hs) = spin4W K := by
  funext μ
  rw [weightProj_eq_diagonal hq (isWeightVector_single_spinRep s hs) μ, spin4W]

/-- The divided powers of `E_i` act on the spin module of type `B₂` by `1`, the matrix
`B2Spin.E i` and `0` from the second on, whatever the parameter. -/
theorem spinRep_dividedPower_E (hs : (s : K) ^ 8 ≠ 1) (v : Kˣ) (i : Fin 2) (t : ℕ) :
    spinRep s hs (dividedPowerB v
      (Uq.E K (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i) t) = spin4E K i t := by
  rcases t with _ | _ | t
  · rw [dividedPower_zero, map_one]
    rfl
  · rw [dividedPower_one, spinRep_E]
    rfl
  · have h2 : (B2Spin.E i : Matrix (Fin 4) (Fin 4) K) ^ 2 = 0 := by
      rw [pow_two, B2Spin.E_mul_E_self]
    unfold dividedPowerB
    rw [map_smul, map_pow, spinRep_E, pow_eq_zero_of_le (by omega) h2, smul_zero]
    rfl

/-- The divided powers of `F_i` act on the spin module of type `B₂` by `1`, the matrix
`B2Spin.F i` and `0` from the second on, whatever the parameter. -/
theorem spinRep_dividedPower_F (hs : (s : K) ^ 8 ≠ 1) (v : Kˣ) (i : Fin 2) (t : ℕ) :
    spinRep s hs (dividedPowerB v
      (Uq.F K (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i) t) = spin4F K i t := by
  rcases t with _ | _ | t
  · rw [dividedPower_zero, map_one]
    rfl
  · rw [dividedPower_one, spinRep_F]
    rfl
  · have h2 : (B2Spin.F i : Matrix (Fin 4) (Fin 4) K) ^ 2 = 0 := by
      rw [pow_two, B2Spin.F_mul_F_self]
    unfold dividedPowerB
    rw [map_smul, map_pow, spinRep_F, pow_eq_zero_of_le (by omega) h2, smul_zero]
    rfl

/-- The braiding of the spin module of type `B₂` along a reduced word of the longest element is
the R-matrix of the matrix data `spin4E`, `spin4F`, `spin4W` of the module, with the parameters
`v_i = v ^ d i` of the two simple roots, after the flip. -/
theorem braiding_spinRep_eq (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) {w : List (Fin 2)}
    (hw : typeB2.IsLongestWord w) :
    braiding typeB2 s (spinRep s hs) (spinRep s hs) w =
      (Matrix.kroneckerAlgEquiv (Fin 4) (Fin 4) K
        (rMatrixFormula (fun μ ν => ((s ^ typeB2.scaledWeightForm μ ν : Kˣ) : K))
          (fun i => (s ^ typeB2.index) ^ typeB2.d i)
          (spin4E K) (spin4F K) (spin4W K) (spin4E K) (spin4F K) (spin4W K) w)).submatrix
        id Prod.swap := by
  have hE : (fun (i : Fin 2) (t : ℕ) => spinRep s hs
      (dividedPowerB ((s ^ typeB2.index) ^ typeB2.d i)
        (Uq.E K (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i) t)) = spin4E K := by
    funext i t
    exact spinRep_dividedPower_E s hs _ i t
  have hF : (fun (i : Fin 2) (t : ℕ) => spinRep s hs
      (dividedPowerB ((s ^ typeB2.index) ^ typeB2.d i)
        (Uq.F K (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i) t)) = spin4F K := by
    funext i t
    exact spinRep_dividedPower_F s hs _ i t
  rw [braiding_of_isLongestWord hw, hE, hF, weightProj_spinRep s hs hq]

/-- The numerator of the form on the weights of type `B₂`:
`2 x₀ y₀ + 2 x₀ y₁ + 2 x₁ y₀ + 4 x₁ y₁`, twice the form for which the short roots have square
length `2`. -/
theorem scaledWeightForm_typeB2_eq (x y : Fin 2 → ℤ) :
    typeB2.scaledWeightForm x y =
      2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 + 4 * x 1 * y 1 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_two, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two]
  ring

/-- The braiding of the spin module of type `B₂` along the reduced word `0, 1, 0, 1` of the
longest element, as a product of matrices on the tensor square: the diagonal matrix of the
values `s ^ (D (μ, ν))` on the weights of the basis vectors, times the four factors
`1 + (v_r - v_r⁻¹) E_r ⊗ F_r` of the roots `α₀`, `2 α₀ + α₁`, `α₀ + α₁`, `α₁`, with `v_r = s ^ 2`
for the short roots and `v_r = s ^ 4` for the long ones, after the flip. -/
theorem braiding_spinRep_longest (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) :
    braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] =
      (Matrix.diagonal (fun p : Fin 4 × Fin 4 =>
          ((s ^ typeB2.scaledWeightForm (spin4Weight p.1) (spin4Weight p.2) : Kˣ) : K)) *
        ((1 + ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • (B2Spin.E 0 ⊗ₖ B2Spin.F 0)) *
          ((1 + ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) • (Matrix.single 0 3 1 ⊗ₖ Matrix.single 3 0 1)) *
            ((1 + ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) •
                ((Matrix.single 0 2 1 - ((s : K) ^ 4)⁻¹ • Matrix.single 1 3 1) ⊗ₖ
                  (Matrix.single 2 0 1 - (s : K) ^ 4 • Matrix.single 3 1 1))) *
              (1 + ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) •
                (Matrix.single 1 2 1 ⊗ₖ Matrix.single 2 1 1)))))).submatrix id Prod.swap := by
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  have hv0 : ((((s ^ typeB2.index) ^ typeB2.d 0 : Kˣ)) : K) = (s : K) ^ 2 := by
    rw [index_typeB2, d0]
    norm_num
  have hv1 : ((((s ^ typeB2.index) ^ typeB2.d 1 : Kˣ)) : K) = (s : K) ^ 4 := by
    rw [index_typeB2, d1]
    norm_num
    ring
  rw [braiding_spinRep_eq s hs hq isLongestWord_typeB2, rMatrix_spin4, hv0, hv1]
  congr 1
  simp only [map_mul, map_add, map_one, map_smul, map_sum, Matrix.kroneckerAlgEquiv_apply,
    kroneckerLinearEquiv_tmul]
  rw [sum_smul_kronecker_single]

/-- The braiding of the spin module of type `B₂` along the reduced word `0, 1, 0, 1` of the
longest element, on the basis `e_a ⊗ e_b` of the tensor square, when `v = s ^ 2` is not a root
of unity.  The factor of the long simple root `α₁` gives the coefficient
`v⁻¹ (v² - v⁻²)` of `e_1 ⊗ e_2` in the image of `e_1 ⊗ e_2`: its parameter is `v_1 = v²`. -/
theorem braiding_spinRep_mulVec_single (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) :
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 0) 1) =
        (s : K) ^ 2 • Pi.single (0, 0) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 1) 1) =
        Pi.single (1, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (0, 1) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 2) 1) =
        Pi.single (2, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (0, 2) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 3) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (3, 0) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹)) • Pi.single (2, 1) 1 +
          (-(((s : K) ^ 6)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹))) • Pi.single (1, 2) 1 +
          (((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) * (1 + ((s : K) ^ 8)⁻¹)) • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 0) 1) =
        Pi.single (0, 1) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 1) 1) =
        (s : K) ^ 2 • Pi.single (1, 1) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 2) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (2, 1) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) • Pi.single (1, 2) 1 +
          (-(((s : K) ^ 6)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹))) • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 3) 1) =
        Pi.single (3, 1) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (1, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 0) 1) =
        Pi.single (0, 2) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 1) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (1, 2) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹)) • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 2) 1) =
        (s : K) ^ 2 • Pi.single (2, 2) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 3) 1) =
        Pi.single (3, 2) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (2, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 0) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 1) 1) =
        Pi.single (1, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 2) 1) =
        Pi.single (2, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 3) 1) =
        (s : K) ^ 2 • Pi.single (3, 3) 1 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_spinRep_longest s hs hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [submatrix_swap_mulVec_single] <;>
    simp [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, kronecker_mulVec_single, diagonal_mulVec_single_one,
      B2Spin.E, B2Spin.F, Matrix.single_apply, scaledWeightForm_typeB2_eq, spin4Weight,
      Matrix.mulVec_neg, -Matrix.mulVec_single] <;>
    match_scalars <;> field_simp <;> ring

/-- The cubic relation of the braiding `c` of the spin module of type `B₂`:
`(c - s²) (c + s⁻²) (c + s⁻¹⁰) = 0`.  With `v = s ^ 2` the eigenvalues are `v`, `-v⁻¹`, `-v⁻⁵`,
on the summands of dimensions `10`, `5`, `1` of the tensor square. -/
theorem braiding_spinRep_cubic (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) :
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] - (s : K) ^ 2 • 1) *
      (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] + ((s : K) ^ 2)⁻¹ • 1) *
        (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] + ((s : K) ^ 10)⁻¹ • 1) =
      0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    braiding_spinRep_mulVec_single s hs hq
  generalize braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] = c at *
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.zero_mulVec, h00, h01, h02,
      h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    match_scalars <;> field_simp <;> ring

/-- On the spin module of type `B₂`, `K_0` and `K_1` are the diagonal matrices with the entries
`s², s⁻², s², s⁻²` and `1, s⁴, s⁻⁴, 1`: the parameters are `v_0 = s ^ 2` and `v_1 = s ^ 4`. -/
theorem spinRep_K_single_eq (hs : (s : K) ^ 8 ≠ 1) (i : Fin 2) :
    spinRep s hs (Uq.K K (s ^ typeB2.index) (RootDatum.rootLattice typeB2)
        (Finsupp.single i 1)) =
      ![Matrix.diagonal ![(s : K) ^ 2, ((s : K) ^ 2)⁻¹, (s : K) ^ 2, ((s : K) ^ 2)⁻¹],
        Matrix.diagonal ![1, (s : K) ^ 4, ((s : K) ^ 4)⁻¹, 1]] i := by
  rw [spinRep_K_single, index_typeB2]
  fin_cases i
  · simp only [B2Spin.K, Fin.zero_eta, Matrix.cons_val_zero]
    congr 1
    funext j
    fin_cases j <;> simp
  · simp only [B2Spin.K, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    funext j
    fin_cases j <;> simp <;> ring

/-- The braiding of the spin module of type `B₂` along the reduced word `0, 1, 0, 1` commutes
with the action of the generators `E_i` on the tensor square, through the coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem braiding_spinRep_comm_tensorE (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) (i : Fin 2) :
    braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] *
        tensorE typeB2 s (spinRep s hs) i =
      tensorE typeB2 s (spinRep s hs) i *
        braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    braiding_spinRep_mulVec_single s hs hq
  rw [tensorE, spinRep_E, spinRep_K_single_eq]
  generalize braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] = c at *
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases i
  · simp only [B2Spin.E, Fin.zero_eta, Matrix.cons_val_zero, Matrix.add_kronecker,
      Matrix.kronecker_add]
    fin_cases a <;> fin_cases b <;>
      simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, single_kronecker_one_mulVec_single,
        diagonal_kronecker_single_mulVec_single, h00, h01, h02, h03, h10, h11, h12, h13, h20,
        h21, h22, h23, h30, h31, h32, h33, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, Fin.isValue, ↓reduceIte, Matrix.cons_val]
    all_goals (match_scalars <;> first | ring1 | (field_simp <;> ring1))
  · simp only [B2Spin.E, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fin_cases a <;> fin_cases b <;>
      simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, single_kronecker_one_mulVec_single,
        diagonal_kronecker_single_mulVec_single, h00, h01, h02, h03, h10, h11, h12, h13, h20,
        h21, h22, h23, h30, h31, h32, h33, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, Fin.isValue, ↓reduceIte, Matrix.cons_val]
    all_goals (match_scalars <;> first | ring1 | (field_simp <;> ring1))

/-- On the spin module of type `B₂`, `K_0⁻¹` and `K_1⁻¹` are the diagonal matrices with the
entries `s⁻², s², s⁻², s²` and `1, s⁻⁴, s⁴, 1`. -/
theorem spinRep_K_neg_single_eq (hs : (s : K) ^ 8 ≠ 1) (i : Fin 2) :
    spinRep s hs (Uq.K K (s ^ typeB2.index) (RootDatum.rootLattice typeB2)
        (-Finsupp.single i 1)) =
      ![Matrix.diagonal ![((s : K) ^ 2)⁻¹, (s : K) ^ 2, ((s : K) ^ 2)⁻¹, (s : K) ^ 2],
        Matrix.diagonal ![1, ((s : K) ^ 4)⁻¹, (s : K) ^ 4, 1]] i := by
  rw [spinRep_K_neg_single, index_typeB2]
  fin_cases i
  · simp only [B2Spin.Kinv, Fin.zero_eta, Matrix.cons_val_zero]
    congr 1
    funext j
    fin_cases j <;> simp
  · simp only [B2Spin.Kinv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    funext j
    fin_cases j <;> simp <;> ring

/-- The braiding of the spin module of type `B₂` along the reduced word `0, 1, 0, 1` commutes
with the action of the generators `F_i` on the tensor square, through the coproduct
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem braiding_spinRep_comm_tensorF (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) (i : Fin 2) :
    braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] *
        tensorF typeB2 s (spinRep s hs) i =
      tensorF typeB2 s (spinRep s hs) i *
        braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    braiding_spinRep_mulVec_single s hs hq
  rw [tensorF, spinRep_F, spinRep_K_neg_single_eq]
  generalize braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] = c at *
  apply Matrix.ext_of_mulVec_single
  rintro ⟨a, b⟩
  fin_cases i
  · simp only [B2Spin.F, Fin.zero_eta, Matrix.cons_val_zero, Matrix.add_kronecker,
      Matrix.kronecker_add]
    fin_cases a <;> fin_cases b <;>
      simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, one_kronecker_single_mulVec_single,
        single_kronecker_diagonal_mulVec_single, h00, h01, h02, h03, h10, h11, h12, h13, h20,
        h21, h22, h23, h30, h31, h32, h33, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, Fin.isValue, ↓reduceIte, Matrix.cons_val]
    all_goals (match_scalars <;> first | ring1 | (field_simp <;> ring1))
  · simp only [B2Spin.F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fin_cases a <;> fin_cases b <;>
      simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, one_kronecker_single_mulVec_single,
        single_kronecker_diagonal_mulVec_single, h00, h01, h02, h03, h10, h11, h12, h13, h20,
        h21, h22, h23, h30, h31, h32, h33, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, Fin.isValue, ↓reduceIte, Matrix.cons_val]
    all_goals (match_scalars <;> first | ring1 | (field_simp <;> ring1))

end B2Spin

end QuantumGroup
