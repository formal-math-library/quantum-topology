/-
Tests for the special orthogonal group of real square matrices.
-/
import Canon.LinearAlgebra.Matrix.SpecialOrthogonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for `Matrix.SO`

* Membership: `A ∈ SO(n)` exactly when `A * Aᵀ = 1` and `det A = 1`, that is, when `A` lies in
  `O(n)` and has determinant `1`.
* The determinant on `O(n)`: it takes only the values `1` and `-1`, and for `n ≥ 1` it takes the
  value `-1`; `SO(n)`, as a subgroup of `O(n)`, has index two for `n ≥ 1`.
* Examples: the rotations of the plane lie in `SO(2)`, and every element of `SO(2)` is a
  rotation; the cyclic permutation matrix of order three lies in `SO(3)`.
* Non-examples: the reflection `diag(-1, 1, …, 1)` lies in `O(n)` and not in `SO(n)`; the shear
  `(1 1; 0 1)` has determinant `1` and is not in `SO(2)`; twice the identity is not in `SO(2)`.
* Small cases: `SO(1)` is trivial, and so is `SO(0)`, where the determinant is not onto `{±1}`.
-/

namespace Matrix

open Matrix

/-! ### Membership -/

/-- A real square matrix lies in `SO(n)` exactly when `A * Aᵀ = 1` and `det A = 1`. -/
theorem mem_SO_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ SO n ↔ A * Aᵀ = 1 ∧ A.det = 1 := by
  rw [SO, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]

/-- `SO(n)` consists of the elements of the orthogonal group `O(n)` of determinant `1`. -/
theorem mem_SO_iff_mem_orthogonalGroup (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ SO n ↔ A ∈ orthogonalGroup (Fin n) ℝ ∧ A.det = 1 :=
  mem_specialOrthogonalGroup_iff

/-- The determinant of an orthogonal matrix is `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_mem_orthogonalGroup (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ orthogonalGroup (Fin n) ℝ) : A.det = 1 ∨ A.det = -1 := by
  rw [mem_orthogonalGroup_iff] at hA
  have h := congrArg det hA
  rw [det_mul, det_transpose, det_one] at h
  have h' : (A.det - 1) * (A.det + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h1)

/-- An orthogonal matrix that is not in `SO(n)` has determinant `-1`: the determinant maps
`O(n)` into `{1, -1}`, and `SO(n)` is the fibre over `1`. -/
theorem det_eq_neg_one_of_notMem_SO (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ orthogonalGroup (Fin n) ℝ) (h : A ∉ SO n) : A.det = -1 := by
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup n A hA with h1 | h1
  · exact absurd ((mem_SO_iff_mem_orthogonalGroup n A).mpr ⟨hA, h1⟩) h
  · exact h1

/-! ### The reflection, and the index of `SO(n)` in `O(n)` -/

/-- The reflection `diag(-1, 1, …, 1)` in the first coordinate hyperplane. -/
def firstReflection (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal fun i => if i = 0 then -1 else 1

/-- The reflection `diag(-1, 1, …, 1)` is orthogonal. -/
theorem firstReflection_mem_orthogonalGroup (n : ℕ) :
    firstReflection n ∈ orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [mem_orthogonalGroup_iff, firstReflection, diagonal_transpose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  ext i
  split_ifs <;> norm_num

/-- The reflection `diag(-1, 1, …, 1)` has determinant `-1`: for `n ≥ 1` the determinant maps
`O(n)` onto `{1, -1}`. -/
theorem det_firstReflection (n : ℕ) : (firstReflection n).det = -1 := by
  rw [firstReflection, det_diagonal, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero]

/-- The reflection `diag(-1, 1, …, 1)` is not in `SO(n)`. -/
theorem firstReflection_notMem_SO (n : ℕ) : firstReflection n ∉ SO (n + 1) := by
  intro h
  have h1 := ((mem_SO_iff _ _).mp h).2
  rw [det_firstReflection] at h1
  norm_num at h1

/-- For `n ≥ 1` the determinant maps `O(n)` onto `{1, -1}`: the identity has determinant `1` and
lies in `SO(n)`, the reflection `diag(-1, 1, …, 1)` is orthogonal of determinant `-1` and lies
outside `SO(n)`. -/
theorem det_surjective_on_orthogonalGroup (n : ℕ) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ SO (n + 1) ∧
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      firstReflection n ∈ orthogonalGroup (Fin (n + 1)) ℝ ∧ firstReflection n ∉ SO (n + 1) ∧
      (firstReflection n).det = -1 :=
  ⟨(SO (n + 1)).one_mem, det_one, firstReflection_mem_orthogonalGroup n,
    firstReflection_notMem_SO n, det_firstReflection n⟩

/-- `SO(n)` as a subgroup of the orthogonal group `O(n)`. -/
def specialOrthogonalIn (n : ℕ) : Subgroup (orthogonalGroup (Fin n) ℝ) where
  carrier := {A | (A : Matrix (Fin n) (Fin n) ℝ) ∈ SO n}
  mul_mem' := fun {A B} hA hB => (SO n).mul_mem hA hB
  one_mem' := (SO n).one_mem
  inv_mem' := fun {A} hA => by
    have hA' := (mem_SO_iff _ _).mp hA
    refine (mem_SO_iff _ _).mpr ⟨?_, ?_⟩
    · have h1 : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        mul_eq_one_comm.mp hA'.1
      simpa [UnitaryGroup.inv_val, star_eq_conjTranspose] using h1
    · have : ((A⁻¹ : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          (A : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        simp [UnitaryGroup.inv_val, star_eq_conjTranspose]
      rw [this, det_transpose]
      exact hA'.2

/-- For `n ≥ 1` the subgroup `SO(n)` has index two in `O(n)`. -/
theorem index_specialOrthogonalIn (n : ℕ) : (specialOrthogonalIn (n + 1)).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨firstReflection n, firstReflection_mem_orthogonalGroup n⟩, fun B => ?_⟩
  have hB := det_eq_one_or_neg_one_of_mem_orthogonalGroup _ _ B.2
  have key : ∀ C : orthogonalGroup (Fin (n + 1)) ℝ,
      C ∈ specialOrthogonalIn (n + 1) ↔ (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 :=
    fun C => ⟨fun h => ((mem_SO_iff _ _).mp h).2,
      fun h => (mem_SO_iff_mem_orthogonalGroup _ _).mpr ⟨C.2, h⟩⟩
  rw [key, key]
  have hmul : ((B * ⟨firstReflection n, firstReflection_mem_orthogonalGroup n⟩ :
      orthogonalGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det =
      -(B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det := by
    rw [UnitaryGroup.mul_val, det_mul, det_firstReflection]
    ring
  rw [hmul]
  rcases hB with h | h
  · rw [h]
    exact Or.inr ⟨rfl, by norm_num⟩
  · rw [h]
    exact Or.inl ⟨by norm_num, by norm_num⟩

/-! ### The plane and three-space -/

/-- The rotation of the plane by the angle `θ` lies in `SO(2)`. -/
theorem rotation_mem_SO_two (θ : ℝ) :
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] ∈ SO 2 := by
  rw [SO, of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, by ring, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Every element of `SO(2)` is a rotation of the plane. -/
theorem exists_rotation_of_mem_SO_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ∈ SO 2) :
    ∃ θ : ℝ, A = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  obtain ⟨h00, h01, hsq⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp hA
  have hsq' : A 0 0 ^ 2 + A 1 0 ^ 2 = 1 := by rw [h01] at hsq; linarith
  obtain ⟨θ, hc, hs⟩ : ∃ θ : ℝ, Real.cos θ = A 0 0 ∧ Real.sin θ = A 1 0 := by
    have hz : ‖(⟨A 0 0, A 1 0⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      exact hsq'
    have hne : (⟨A 0 0, A 1 0⟩ : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact zero_ne_one hz
    refine ⟨Complex.arg ⟨A 0 0, A 1 0⟩, ?_, ?_⟩
    · rw [Complex.cos_arg hne, hz, div_one]
    · rw [Complex.sin_arg, hz, div_one]
  refine ⟨θ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc, hs, h00, h01]

/-- The cyclic permutation matrix of order three, a rotation by a third of a turn about the
diagonal of three-space, lies in `SO(3)`. -/
theorem cyclicPermutation_mem_SO_three :
    !![(0 : ℝ), 0, 1; 1, 0, 0; 0, 1, 0] ∈ SO 3 := by
  rw [mem_SO_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  · simp [det_fin_three]

/-- The shear `(1 1; 0 1)` has determinant `1` and is not orthogonal, so it is not in `SO(2)`. -/
theorem shear_notMem_SO_two :
    (!![(1 : ℝ), 1; 0, 1]).det = 1 ∧ !![(1 : ℝ), 1; 0, 1] ∉ SO 2 := by
  refine ⟨by simp [det_fin_two], fun h => ?_⟩
  have h01 := (of_mem_specialOrthogonalGroup_fin_two_iff.mp h).2.1
  norm_num at h01

/-- Twice the identity is not in `SO(2)`. -/
theorem two_smul_one_notMem_SO_two : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ SO 2 := by
  intro h
  have hd := ((mem_SO_iff _ _).mp h).2
  rw [det_smul, det_one] at hd
  norm_num at hd

/-! ### Small cases -/

/-- `SO(1)` is the trivial group. -/
theorem SO_one_eq_bot : SO 1 = ⊥ := by
  ext A
  rw [Submonoid.mem_bot, mem_SO_iff]
  constructor
  · rintro ⟨-, hd⟩
    ext i j
    rw [det_unique] at hd
    fin_cases i; fin_cases j
    simpa using hd
  · rintro rfl
    simp

/-- For `n = 0`, outside the source's range, every matrix of `O(0)` has determinant `1`: the
determinant is not onto `{1, -1}`, and `SO(0)` is all of `O(0)`. -/
theorem SO_zero_eq_top : SO 0 = ⊤ := by
  ext A
  simp [Subsingleton.elim A 1]

end Matrix
