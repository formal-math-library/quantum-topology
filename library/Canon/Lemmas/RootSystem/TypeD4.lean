/-
The Cartan datum of type `D₄`: its roots, its highest root and its numbers.
-/
import Canon.Lemmas.RootSystem.Highest
import Canon.QuantumInvariant.WeightForm

/-!
# The Cartan datum of type `D₄`

The Cartan datum `typeD4` on Mathlib's Cartan matrix `CartanMatrix.D 4`, with all symmetrizers
`1`; it is the Cartan datum of the Lie algebra `𝔰𝔬₈`.  The index `1` is the node of the Dynkin
diagram that is joined to the three others.

## Main results

* `QuantumGroup.CartanDatum.mem_roots_typeD4`: the twenty-four roots.
* `QuantumGroup.CartanDatum.typeD4_highestRoot`: the highest root is `α₀ + 2 α₁ + α₂ + α₃`.
* `QuantumGroup.CartanDatum.typeD4_dualCoxeterNumber`: the dual Coxeter number is `6`.
* `QuantumGroup.CartanDatum.typeD4_lacingNumber`: the lacing number is `1`.
* `QuantumGroup.CartanDatum.typeD4_index`: the determinant of the Cartan matrix is `4`.
* `QuantumGroup.CartanDatum.isSimple_typeD4`: the datum is that of a simple Lie algebra.
-/

namespace QuantumGroup

namespace CartanDatum

/-- The Cartan datum of type `D₄` (that of `𝔰𝔬₈`), on Mathlib's `CartanMatrix.D 4`, with all
symmetrizers `1`. -/
def typeD4 : CartanDatum (Fin 4) :=
  ofSymm (CartanMatrix.D 4) (CartanMatrix.D_diag 4) (CartanMatrix.D_off_diag_nonpos 4)
    (CartanMatrix.D_isSymm 4)

/-- The twenty-four roots of type `D₄`. -/
theorem mem_roots_typeD4 (β : Fin 4 → ℤ) :
    β ∈ typeD4.roots ↔ β ∈ [![1, 2, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 0], ![1, 1, 0, 1],
      ![0, 1, 1, 1], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, -1, 0], ![0, -1, 0, 0],
      ![-1, 0, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0], ![-1, -1, 0, 0], ![0, -1, -1, -1],
      ![-1, -1, 0, -1], ![-1, -1, -1, 0], ![-1, -1, -1, -1], ![-1, -2, -1, -1]] := by
  rw [mem_roots_iff_of_words typeD4
    [([1, 3, 2, 1], 0), ([3, 2, 1], 0), ([2, 1], 0), ([3, 1], 0), ([3, 2], 1), ([1], 0),
      ([2], 1), ([3], 1), ([], 0), ([], 1), ([], 2), ([], 3), ([3], 3), ([2], 2), ([1], 1),
      ([0], 0), ([3, 1], 1), ([2, 1], 1), ([1, 0], 0), ([3, 2, 1], 1), ([3, 1, 0], 0),
      ([2, 1, 0], 0), ([3, 2, 1, 0], 0), ([1, 3, 2, 1, 0], 0)] (by decide) (by decide)]
  have : List.map typeD4.rootOfWord
      [([1, 3, 2, 1], 0), ([3, 2, 1], 0), ([2, 1], 0), ([3, 1], 0), ([3, 2], 1), ([1], 0),
        ([2], 1), ([3], 1), ([], 0), ([], 1), ([], 2), ([], 3), ([3], 3), ([2], 2), ([1], 1),
        ([0], 0), ([3, 1], 1), ([2, 1], 1), ([1, 0], 0), ([3, 2, 1], 1), ([3, 1, 0], 0),
        ([2, 1, 0], 0), ([3, 2, 1, 0], 0), ([1, 3, 2, 1, 0], 0)]
      = [![1, 2, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 0], ![1, 1, 0, 1],
        ![0, 1, 1, 1], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![1, 0, 0, 0],
        ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, -1, 0],
        ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0], ![-1, -1, 0, 0],
        ![0, -1, -1, -1], ![-1, -1, 0, -1], ![-1, -1, -1, 0], ![-1, -1, -1, -1],
        ![-1, -2, -1, -1]] := by
    decide
  rw [this]

/-- The highest root of type `D₄` is `α₀ + 2 α₁ + α₂ + α₃`. -/
theorem typeD4_highestRoot : typeD4.highestRoot = ![1, 2, 1, 1] :=
  highestRoot_eq_of_forall_mem mem_roots_typeD4 (by decide) (by decide)

/-- The dual Coxeter number of type `D₄` is `6`. -/
theorem typeD4_dualCoxeterNumber : typeD4.dualCoxeterNumber = 6 := by
  rw [dualCoxeterNumber, typeD4_highestRoot]
  decide

/-- Type `D₄` is indecomposable. -/
theorem isIndecomposable_typeD4 : typeD4.IsIndecomposable :=
  isIndecomposable_of_cartan_eq_D (n := 1) rfl

/-- The lacing number of type `D₄` is `1`. -/
theorem typeD4_lacingNumber : typeD4.lacingNumber = 1 :=
  isIndecomposable_typeD4.lacingNumber_of_isSymm (CartanMatrix.D_isSymm 4)

/-- The determinant of the Cartan matrix of type `D₄` is `4`. -/
theorem typeD4_index : typeD4.index = 4 := by
  have hc : typeD4.cartan = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] :=
    CartanMatrix.D_four
  rw [index, hc]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

/-- Type `D₄` is of finite type: twice the square length of `β` is
`(2 β₀ - β₁)² + (2 β₂ - β₁)² + (2 β₃ - β₁)² + β₁²`. -/
theorem isFiniteType_typeD4 : typeD4.IsFiniteType := by
  intro β hβ
  have hd : ∀ i, (typeD4.d i : ℤ) = 1 := fun _ => rfl
  have hc : typeD4.cartan = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] :=
    CartanMatrix.D_four
  have key : 2 * typeD4.rootNorm β =
      (2 * β 0 - β 1) ^ 2 + (2 * β 2 - β 1) ^ 2 + (2 * β 3 - β 1) ^ 2 + β 1 ^ 2 := by
    simp only [rootNorm, form, toWeight, simpleRoot, hd, hc, Fin.sum_univ_four, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    simp
    ring
  by_contra hneg
  have h0 : (2 * β 0 - β 1) ^ 2 + (2 * β 2 - β 1) ^ 2 + (2 * β 3 - β 1) ^ 2 + β 1 ^ 2 ≤ 0 := by
    linarith
  have hsq := sq_nonneg (2 * β 0 - β 1)
  have hsq' := sq_nonneg (2 * β 2 - β 1)
  have hsq'' := sq_nonneg (2 * β 3 - β 1)
  have h1 : β 1 = 0 := by
    have := sq_nonneg (β 1)
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  rw [h1] at h0 hsq hsq' hsq''
  have h2 : β 0 = 0 := by
    have : (2 * β 0 - 0) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith
  have h3 : β 2 = 0 := by
    have : (2 * β 2 - 0) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith
  have h4 : β 3 = 0 := by
    have : (2 * β 3 - 0) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith
  exact hβ (funext fun i => by fin_cases i <;> assumption)

/-- Type `D₄` is the Cartan datum of a simple Lie algebra. -/
theorem isSimple_typeD4 : typeD4.IsSimple :=
  ⟨isFiniteType_typeD4, isIndecomposable_typeD4, 0, rfl⟩

end CartanDatum

end QuantumGroup
