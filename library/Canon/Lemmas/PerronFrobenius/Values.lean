import Canon.Lemmas.PerronFrobenius.LeftMul
import Canon.Lemmas.ZPlusRing.Examples
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Largest eigenvalues of left multiplications: computed values

For an element `x` of a ring `A` with a `ℤ`-basis, this file computes the number
`sSup {r | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}`, the
supremum of the eigenvalues `≥ 0` of left multiplication by `x` on `ℝ ⊗ A`, in examples:

* the identity of any ring with a nonempty basis: `1`;
* the rings `ℤ[ω] / (ω² = a + bω)` with `a, b ≥ 0` (Mathlib's `QuadraticAlgebra ℤ a b`): the
  value at `ω` is `(b + √(b² + 4a)) / 2`, the golden ratio for `a = b = 1`;
* rings given by structure constants `≥ 0` together with a positive solution `d` of
  `∑ k, c i j k * d k = d i * d j`: the value at the `i`-th basis element is `d i`; the Ising
  ring (`1, 1, √2`) and the representation ring of the symmetric group on three letters
  (`1, 1, 2`);
* the group ring of a finite group: the value at every group element is `1`.

It also shows that `0` is an eigenvalue of left multiplication by a left zero divisor, and
decides for these bases whether every basis element occurs in a left and in a right multiple of
every other one.  The file imports Mathlib and lemma files resting on Mathlib only.
-/

open Module
open scoped TensorProduct

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

section General

/-- In a ring with a nonempty `ℤ`-basis, left multiplication by `1` has largest eigenvalue
`1`. -/
theorem sSup_eigenvalues_mul_one [Nonempty ι] (b : Basis ι ℤ A) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A 1).baseChange ℝ) r}
      = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : (1 : A) ≠ 0 := by
    intro h
    apply b.ne_zero i
    rw [← mul_one (b i), h, mul_zero]
  exact sSup_eigenvalues_mul_eq_one_of_isIdempotentElem IsIdempotentElem.one
    (one_tmul_ne_zero b h1)

/-- In a ring with a `ℤ`-basis, `0` is an eigenvalue of left multiplication by `x` on `ℝ ⊗ A`
as soon as `x * y = 0` for some `y ≠ 0`. -/
theorem hasEigenvalue_zero_of_mul_eq_zero (b : Basis ι ℤ A) {x y : A} (hy : y ≠ 0)
    (h : x * y = 0) : Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) 0 := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : ℝ) ⊗ₜ[ℤ] y)
    ⟨?_, one_tmul_ne_zero b hy⟩
  rw [Module.End.mem_eigenspace_iff, LinearMap.baseChange_tmul, zero_smul, LinearMap.mul_apply',
    h, TensorProduct.tmul_zero]

/-- The supremum of a set of real numbers `≤ 0` is `≤ 0`. -/
theorem sSup_nonpos_le_zero (p : ℝ → Prop) : sSup {r : ℝ | 0 ≥ r ∧ p r} ≤ 0 :=
  Real.sSup_nonpos fun _ hr => hr.1

end General

section Quadratic

/-- In the ring `ℤ[ω] / (ω² = a + bω)` left multiplication by the first basis element, the
identity, has largest eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_quadratic_zero (a b : ℤ) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (QuadraticAlgebra ℤ a b) (QuadraticAlgebra.basis a b 0)).baseChange ℝ) r}
      = 1 := by
  rw [QuadraticAlgebra.basis_zero_eq_one]
  exact sSup_eigenvalues_mul_one (QuadraticAlgebra.basis a b)

/-- In the ring `ℤ[ω] / (ω² = a + bω)` with `a, b ≥ 0` left multiplication by `ω`, the second
basis element, has largest eigenvalue `(b + √(b² + 4a)) / 2`, the root `≥ 0` of
`t² = a + bt`. -/
theorem sSup_eigenvalues_mul_quadratic_one {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (QuadraticAlgebra ℤ a b) (QuadraticAlgebra.basis a b 1)).baseChange ℝ) r}
      = ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * a)) / 2 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  set t : ℝ := ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * a)) / 2 with ht
  have hdisc : (0 : ℝ) ≤ (b : ℝ) ^ 2 + 4 * a := by positivity
  have hsq : t ^ 2 = a + b * t := by
    have h := Real.sq_sqrt hdisc
    rw [ht]
    nlinarith
  have ht0 : 0 ≤ t := by positivity
  rcases ht0.lt_or_eq with htpos | htzero
  · refine sSup_eigenvalues_mul_eq_of_pos_left (QuadraticAlgebra.basis a b)
      (QuadraticAlgebra.basis a b 1) (fun j k => QuadraticAlgebra.basis_repr_mul_nonneg a b ha hb
        1 j k) ![1, t] ?_ t ?_
    · intro i
      fin_cases i
      · exact zero_lt_one
      · exact htpos
    · intro j
      rw [Fin.sum_univ_two]
      simp only [QuadraticAlgebra.basis_repr_mul]
      fin_cases j
      · simp
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
          mul_one, Matrix.cons_val_one]
        rw [← pow_two, hsq]
  · have hsqrt : √((b : ℝ) ^ 2 + 4 * a) = 0 := by
      have h1 : 0 ≤ √((b : ℝ) ^ 2 + 4 * a) := Real.sqrt_nonneg _
      rw [ht] at htzero
      linarith
    have hzero : (b : ℝ) ^ 2 + 4 * a = 0 := (Real.sqrt_eq_zero hdisc).1 hsqrt
    have hb0 : b = 0 := by
      have : (b : ℝ) = 0 := by nlinarith
      exact_mod_cast this
    have ha0 : a = 0 := by
      have : (a : ℝ) = 0 := by nlinarith
      exact_mod_cast this
    subst hb0 ha0
    rw [← htzero]
    refine sSup_eigenvalues_mul_eq_zero_of_isNilpotent ⟨2, ?_⟩
    rw [pow_two, QuadraticAlgebra.basis_one_mul_basis_one, zero_smul, zero_smul, add_zero]

/-- In the ring `ℤ[ω] / (ω² = 1 + ω)` left multiplication by `ω` has largest eigenvalue the
golden ratio. -/
theorem sSup_eigenvalues_mul_quadratic_one_one :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (QuadraticAlgebra ℤ 1 1) (QuadraticAlgebra.basis 1 1 1)).baseChange ℝ) r}
      = Real.goldenRatio := by
  rw [sSup_eigenvalues_mul_quadratic_one zero_le_one zero_le_one]
  norm_num [Real.goldenRatio]

/-- In the ring `ℤ[ω] / (ω² = a + bω)` with its basis `1, ω`, every basis element occurs in a
left and in a right multiple of every other one exactly when `a ≠ 0`. -/
theorem transitive_quadratic_iff (a b : ℤ) :
    (∀ x z : Fin 2,
      (∃ y, (QuadraticAlgebra.basis a b).repr
        (QuadraticAlgebra.basis a b x * QuadraticAlgebra.basis a b y) z ≠ 0) ∧
      ∃ y, (QuadraticAlgebra.basis a b).repr
        (QuadraticAlgebra.basis a b y * QuadraticAlgebra.basis a b x) z ≠ 0) ↔ a ≠ 0 := by
  simp only [QuadraticAlgebra.basis_repr_mul]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (h 1 0).1
    fin_cases y
    · simp at hy
    · simpa using hy
  · intro ha x z
    fin_cases x <;> fin_cases z
    · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    · exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
    · exact ⟨⟨1, by simpa using ha⟩, ⟨1, by simpa using ha⟩⟩
    · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

end Quadratic

section Tables

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Values from a positive character.**  Let `D` be structure constants `≥ 0` on a nonempty
finite set and `d` a function with values `> 0` such that `∑ k, c i j k * d k = d i * d j`.
Then left multiplication by the `i`-th basis element of the ring of `D` has largest eigenvalue
`d i`. -/
theorem sSup_eigenvalues_mul_structureConstants [Nonempty κ] (D : StructureConstants κ)
    (hc : ∀ i j k, 0 ≤ D.c i j k) (d : κ → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ∑ k, (D.c i j k : ℝ) * d k = d i * d j) (i : κ) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ D.Carrier (D.basis i)).baseChange ℝ) r} = d i := by
  refine sSup_eigenvalues_mul_eq_of_pos_left D.basis (D.basis i) (fun j k => ?_) d hd (d i)
    fun j => ?_
  · rw [D.repr_basis_mul_basis]
    exact hc i j k
  · simp only [D.repr_basis_mul_basis]
    exact h i j

/-- The dimension function `1, 1, √2` of the Ising ring. -/
noncomputable def isingDim : Fin 3 → ℝ := ![1, 1, √2]

/-- The dimension function of the Ising ring has values `> 0`. -/
theorem isingDim_pos (i : Fin 3) : 0 < isingDim i := by
  fin_cases i <;> simp [isingDim]

/-- The dimension function of the Ising ring is compatible with its structure constants. -/
theorem isingDim_mul (i j : Fin 3) :
    ∑ k, (StructureConstants.ising.c i j k : ℝ) * isingDim k = isingDim i * isingDim j := by
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, StructureConstants.ising, isingDim, h2]
  norm_num

/-- The structure constants of the Ising ring are `≥ 0`. -/
theorem ising_c_nonneg : ∀ i j k, 0 ≤ StructureConstants.ising.c i j k := by decide

/-- In the Ising ring left multiplication by the `i`-th basis element has largest eigenvalue
`1, 1, √2` for `i = 0, 1, 2`. -/
theorem sSup_eigenvalues_mul_ising (i : Fin 3) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.ising.Carrier
        (StructureConstants.ising.basis i)).baseChange ℝ) r} = isingDim i :=
  sSup_eigenvalues_mul_structureConstants StructureConstants.ising ising_c_nonneg isingDim
    isingDim_pos isingDim_mul i

/-- In the Ising ring left multiplication by `1` has largest eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_ising_zero :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.ising.Carrier
        (StructureConstants.ising.basis 0)).baseChange ℝ) r} = 1 :=
  (sSup_eigenvalues_mul_ising 0).trans (by simp [isingDim])

/-- In the Ising ring left multiplication by `χ` has largest eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_ising_one :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.ising.Carrier
        (StructureConstants.ising.basis 1)).baseChange ℝ) r} = 1 :=
  (sSup_eigenvalues_mul_ising 1).trans (by simp [isingDim])

/-- In the Ising ring left multiplication by `V` has largest eigenvalue `√2`. -/
theorem sSup_eigenvalues_mul_ising_two :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.ising.Carrier
        (StructureConstants.ising.basis 2)).baseChange ℝ) r} = √2 :=
  (sSup_eigenvalues_mul_ising 2).trans (by simp [isingDim])

/-- In the Ising ring `V * (1 - χ) = 0` and `1 - χ ≠ 0`. -/
theorem ising_V_mul_one_sub_chi :
    StructureConstants.ising.basis 2 * (1 - StructureConstants.ising.basis 1) = 0 ∧
      (1 - StructureConstants.ising.basis 1 : StructureConstants.ising.Carrier) ≠ 0 := by
  constructor
  · rw [mul_sub, mul_one, StructureConstants.ising_V_mul_chi, sub_self]
  · rw [← StructureConstants.ising_basis_zero]
    intro h
    have h01 := StructureConstants.ising.basis.injective (sub_eq_zero.1 h)
    exact absurd h01 (by decide)

/-- In the Ising ring `0` is an eigenvalue `≥ 0` of left multiplication by `V`: the smallest
eigenvalue `≥ 0` is not the largest one. -/
theorem zero_mem_eigenvalues_mul_ising_two :
    (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.ising.Carrier
        (StructureConstants.ising.basis 2)).baseChange ℝ) r} :=
  ⟨le_rfl, hasEigenvalue_zero_of_mul_eq_zero StructureConstants.ising.basis
    ising_V_mul_one_sub_chi.2 ising_V_mul_one_sub_chi.1⟩

/-- The dimension function `1, 1, 2` of the representation ring of the symmetric group on three
letters. -/
def repS3Dim : Fin 3 → ℝ := ![1, 1, 2]

/-- The dimension function of the representation ring of `S₃` has values `> 0`. -/
theorem repS3Dim_pos (i : Fin 3) : 0 < repS3Dim i := by
  fin_cases i <;> simp [repS3Dim]

/-- The dimension function of the representation ring of `S₃` is compatible with its structure
constants. -/
theorem repS3Dim_mul (i j : Fin 3) :
    ∑ k, (StructureConstants.repS3.c i j k : ℝ) * repS3Dim k = repS3Dim i * repS3Dim j := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, StructureConstants.repS3, repS3Dim]
  norm_num

/-- The structure constants of the representation ring of `S₃` are `≥ 0`. -/
theorem repS3_c_nonneg : ∀ i j k, 0 ≤ StructureConstants.repS3.c i j k := by decide

/-- In the representation ring of `S₃` left multiplication by the `i`-th basis element has
largest eigenvalue `1, 1, 2` for `i = 0, 1, 2`. -/
theorem sSup_eigenvalues_mul_repS3 (i : Fin 3) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.repS3.Carrier
        (StructureConstants.repS3.basis i)).baseChange ℝ) r} = repS3Dim i :=
  sSup_eigenvalues_mul_structureConstants StructureConstants.repS3 repS3_c_nonneg repS3Dim
    repS3Dim_pos repS3Dim_mul i

/-- In the representation ring of `S₃` left multiplication by `1` has largest eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_repS3_zero :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.repS3.Carrier
        (StructureConstants.repS3.basis 0)).baseChange ℝ) r} = 1 :=
  (sSup_eigenvalues_mul_repS3 0).trans (by simp [repS3Dim])

/-- In the representation ring of `S₃` left multiplication by `χ` has largest eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_repS3_one :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.repS3.Carrier
        (StructureConstants.repS3.basis 1)).baseChange ℝ) r} = 1 :=
  (sSup_eigenvalues_mul_repS3 1).trans (by simp [repS3Dim])

/-- In the representation ring of `S₃` left multiplication by `V` has largest eigenvalue `2`. -/
theorem sSup_eigenvalues_mul_repS3_two :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ StructureConstants.repS3.Carrier
        (StructureConstants.repS3.basis 2)).baseChange ℝ) r} = 2 :=
  (sSup_eigenvalues_mul_repS3 2).trans (by simp [repS3Dim])

end Tables

section GroupRing

variable {G : Type*} [Group G]

/-- In the group ring of a finite group left multiplication by a group element has largest
eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_groupRing [Finite G] (g : G) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (MonoidAlgebra ℤ G) (MonoidAlgebra.basis G ℤ g)).baseChange ℝ) r} = 1 := by
  classical
  cases nonempty_fintype G
  refine sSup_eigenvalues_mul_eq_of_pos_left (MonoidAlgebra.basis G ℤ) (MonoidAlgebra.basis G ℤ g)
    (fun j k => MonoidAlgebra.basis_repr_mul_nonneg g j k) (fun _ => 1) (fun _ => zero_lt_one) 1
    fun j => ?_
  simp only [MonoidAlgebra.basis_repr_mul, mul_one]
  rw [Finset.sum_eq_single (g * j)]
  · simp
  · intro k _ hk
    rw [if_neg (Ne.symm hk), Int.cast_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- In the group ring of a group with its basis of group elements, every basis element occurs
in a left and in a right multiple of every other one. -/
theorem transitive_groupRing (x z : G) :
    (∃ y, (MonoidAlgebra.basis G ℤ).repr
      (MonoidAlgebra.basis G ℤ x * MonoidAlgebra.basis G ℤ y) z ≠ 0) ∧
    ∃ y, (MonoidAlgebra.basis G ℤ).repr
      (MonoidAlgebra.basis G ℤ y * MonoidAlgebra.basis G ℤ x) z ≠ 0 := by
  classical
  refine ⟨⟨x⁻¹ * z, ?_⟩, ⟨z * x⁻¹, ?_⟩⟩
  · rw [MonoidAlgebra.basis_repr_mul, if_pos (mul_inv_cancel_left x z)]
    exact one_ne_zero
  · rw [MonoidAlgebra.basis_repr_mul, if_pos (inv_mul_cancel_right z x)]
    exact one_ne_zero

/-- In the group ring of a group, if `x` and `z` do not commute then no single basis element
`y` has `z` occurring both in `x * y` and in `y * x`. -/
theorem not_exists_groupRing_repr_mul_ne_zero {x z : G} (h : x * z ≠ z * x) :
    ¬ ∃ y, (MonoidAlgebra.basis G ℤ).repr
        (MonoidAlgebra.basis G ℤ x * MonoidAlgebra.basis G ℤ y) z ≠ 0 ∧
      (MonoidAlgebra.basis G ℤ).repr
        (MonoidAlgebra.basis G ℤ y * MonoidAlgebra.basis G ℤ x) z ≠ 0 := by
  classical
  rintro ⟨y, h1, h2⟩
  rw [MonoidAlgebra.basis_repr_mul] at h1 h2
  have e1 : x * y = z := by
    by_contra hne
    exact h1 (if_neg hne)
  have e2 : y * x = z := by
    by_contra hne
    exact h2 (if_neg hne)
  apply h
  rw [← e1, mul_assoc, e2, e1]

end GroupRing

end ZPlusRingB
