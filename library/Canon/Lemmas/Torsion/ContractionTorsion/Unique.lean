/-
The torsion of a based complex over a commutative ring, computed from a chain contraction, does
not depend on the contraction, up to sign.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsionClass
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The torsion of a based complex is unique up to sign

Let `d` be the matrix of the differential of a complex of free modules over a commutative ring
`R`, with a finite set `ι` of basis vectors, of degrees `deg i`: `d` lowers degrees by one and
`d * d = 0`.  A chain contraction is a matrix `s` raising degrees by one with
`d * s + s * d = 1`.  Then `d + s` exchanges the basis vectors of even and of odd degree, and
its matrix from odd to even degrees is invertible; its determinant, for a bijection between the
two sets of basis vectors, is a torsion of the complex (`Matrix.IsContractionTorsion`).

Two torsions of one complex are equal or opposite.  For two contractions `s` and `s'`, the
matrix `κ = s' - s` anticommutes with `d`, and

`(d + s') * (d + s) = 1 + κ * d + s' * s`.

The matrix `N = κ * d` preserves degrees, and `N * N = 0`.  Its part `N_n` in degree `n` is
`κ d = - d κ` with `κ` and `d` between the degrees `n` and `n - 1`, so, exchanging the two
factors, `det (1 + N_n) = det (1 - N_{n-1}) = (det (1 + N_{n-1}))⁻¹`; by induction on `n`,
`det (1 + N_n) = 1` for every `n`.  As `s' * s` raises degrees by two, the matrix
`(d + s') * (d + s)` on the odd degrees has determinant one.  It is the product of the matrix of
`d + s` from odd to even degrees with the matrix of `d + s'` from even to odd degrees.  The
same holds with `s'` in place of `s`; hence the determinants of `d + s` and of `d + s'` from
odd to even degrees agree, up to the sign of the permutation comparing the two bijections.

## Main results

* `Matrix.det_one_add_indProj_mem_mul`: the part of `1 + κ * d` in a set of degrees has
  determinant one.
* `Matrix.det_toSquareBlockProp_add_mul_add`: `(d + s') * (d + s)` on the odd degrees has
  determinant one.
* `Matrix.IsContractionTorsion.eq_or_eq_neg`: two torsions of a based complex are equal or
  opposite.
-/

namespace Matrix

variable {ι : Type*} {R : Type*} [CommRing R]

/-- The definition of a torsion of a based complex, with explicit instances. -/
theorem isContractionTorsion_iff [Fintype ι] [DecidableEq ι] (deg : ι → ℤ) (d : Matrix ι ι R)
    (u : Rˣ) :
    IsContractionTorsion deg d u ↔
      ∃ (s : Matrix ι ι R) (e : {i // Even (deg i)} ≃ {i // ¬ Even (deg i)}),
        (∀ i j, s i j ≠ 0 → deg i = deg j + 1) ∧ d * s + s * d = 1 ∧
          (u : R) = ((d + s).submatrix Subtype.val fun i => (e i).val).det := by
  unfold IsContractionTorsion
  constructor
  · rintro ⟨s, e, h1, h2, h3⟩
    refine ⟨s, e, h1, ?_, ?_⟩
    · convert h2
    · convert h3
  · rintro ⟨s, e, h1, h2, h3⟩
    refine ⟨s, e, h1, ?_, ?_⟩
    · convert h2
    · convert h3

/-- The matrix `A` has non-zero entries only from basis vectors of degree `n` to basis vectors
of degree `n + k`. -/
def ShiftsDegree (deg : ι → ℤ) (k : ℤ) (A : Matrix ι ι R) : Prop :=
  ∀ i j, A i j ≠ 0 → deg i = deg j + k

namespace ShiftsDegree

variable {deg : ι → ℤ} {k l : ℤ} {A B : Matrix ι ι R}

/-- A sum of matrices shifting degrees by `k` shifts degrees by `k`. -/
theorem add (hA : ShiftsDegree deg k A) (hB : ShiftsDegree deg k B) :
    ShiftsDegree deg k (A + B) := by
  intro i j h
  by_cases hA' : A i j = 0
  · refine hB i j ?_
    rwa [add_apply, hA', zero_add] at h
  · exact hA i j hA'

/-- The opposite of a matrix shifting degrees by `k` shifts degrees by `k`. -/
theorem neg (hA : ShiftsDegree deg k A) : ShiftsDegree deg k (-A) := by
  intro i j h
  exact hA i j (by rwa [neg_apply, neg_ne_zero] at h)

/-- A difference of matrices shifting degrees by `k` shifts degrees by `k`. -/
theorem sub (hA : ShiftsDegree deg k A) (hB : ShiftsDegree deg k B) :
    ShiftsDegree deg k (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- A product of matrices shifting degrees by `k` and by `l` shifts degrees by `k + l`. -/
theorem mul [Fintype ι] (hA : ShiftsDegree deg k A) (hB : ShiftsDegree deg l B) {m : ℤ}
    (hm : k + l = m) : ShiftsDegree deg m (A * B) := by
  intro i j h
  rw [mul_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hA i a (left_ne_zero_of_mul ha)
  have h2 := hB a j (right_ne_zero_of_mul ha)
  omega

/-- The identity matrix preserves degrees. -/
theorem one [DecidableEq ι] : ShiftsDegree deg 0 (1 : Matrix ι ι R) := by
  intro i j h
  have : i = j := by
    by_contra hij
    exact h (one_apply_ne hij)
  rw [this, add_zero]

/-- A diagonal matrix preserves degrees. -/
theorem diagonal [DecidableEq ι] (v : ι → R) : ShiftsDegree deg 0 (diagonal v) := by
  intro i j h
  have : i = j := by
    by_contra hij
    exact h (diagonal_apply_ne _ hij)
  rw [this, add_zero]

end ShiftsDegree

section Proj

variable [Fintype ι] [DecidableEq ι]

variable (R) in
/-- The diagonal matrix with entry `1` at the indices with the property `P` and `0` at the
others: the projection onto the span of the basis vectors with the property `P`. -/
def indProj (P : ι → Prop) [DecidablePred P] : Matrix ι ι R :=
  diagonal fun i => if P i then 1 else 0

omit [Fintype ι] in
/-- The entries of the projection onto the basis vectors with the property `P`. -/
theorem indProj_apply (P : ι → Prop) [DecidablePred P] (i j : ι) :
    indProj R P i j = if i = j ∧ P i then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [indProj]
  · simp [indProj, hij]

omit [Fintype ι] in
/-- The projection onto the basis vectors with the property `P` preserves degrees. -/
theorem indProj_shiftsDegree (deg : ι → ℤ) (P : ι → Prop) [DecidablePred P] :
    ShiftsDegree deg 0 (indProj R P) :=
  ShiftsDegree.diagonal _

/-- Multiplying on the left by the projection onto the basis vectors with the property `P`
keeps the rows with the property `P`. -/
theorem indProj_mul_apply (P : ι → Prop) [DecidablePred P] (A : Matrix ι ι R) (i j : ι) :
    (indProj R P * A) i j = if P i then A i j else 0 := by
  rw [indProj, diagonal_mul]
  split_ifs <;> simp

/-- Multiplying on the right by the projection onto the basis vectors with the property `P`
keeps the columns with the property `P`. -/
theorem mul_indProj_apply (P : ι → Prop) [DecidablePred P] (A : Matrix ι ι R) (i j : ι) :
    (A * indProj R P) i j = if P j then A i j else 0 := by
  rw [indProj, mul_diagonal]
  split_ifs <;> simp

/-- A matrix whose non-zero entries join indices with the property `P` to indices with the
property `P'`, and the others to the others, intertwines the two projections. -/
theorem indProj_mul_eq {P P' : ι → Prop} [DecidablePred P] [DecidablePred P']
    {A : Matrix ι ι R} (h : ∀ i j, A i j ≠ 0 → (P i ↔ P' j)) :
    indProj R P * A = A * indProj R P' := by
  ext i j
  rw [indProj_mul_apply, mul_indProj_apply]
  by_cases hA : A i j = 0
  · simp [hA]
  · simp only [h i j hA]

omit [Fintype ι] in
/-- The projection for a property that no index has is zero. -/
theorem indProj_of_forall_not {P : ι → Prop} [DecidablePred P] (h : ∀ i, ¬ P i) :
    indProj R P = 0 := by
  ext i j
  rw [indProj_apply]
  simp [h i]

omit [Fintype ι] in
/-- Equivalent properties have the same projection. -/
theorem indProj_congr {P P' : ι → Prop} [DecidablePred P] [DecidablePred P']
    (h : ∀ i, P i ↔ P' i) : indProj R P = indProj R P' := by
  ext i j
  rw [indProj_apply, indProj_apply]
  simp only [h i]

omit [Fintype ι] in
/-- The projection for the disjunction of two exclusive properties is the sum of their
projections. -/
theorem indProj_or {P P' : ι → Prop} [DecidablePred P] [DecidablePred P']
    (h : ∀ i, P i → ¬ P' i) :
    indProj R (fun i => P i ∨ P' i) = indProj R P + indProj R P' := by
  ext i j
  rw [add_apply, indProj_apply, indProj_apply, indProj_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : P i
    · simp [h1, h i h1]
    · by_cases h2 : P' i <;> simp [h1, h2]
  · simp [hij]

end Proj

section Unique

variable [Fintype ι] [DecidableEq ι] {deg : ι → ℤ}

/-- A matrix `1 + K`, where `K` raises degrees strictly, has determinant `1`. -/
theorem det_one_add_of_lt {K : Matrix ι ι R} (hK : ∀ i j, K i j ≠ 0 → deg j < deg i) :
    (1 + K).det = 1 := by
  have hB : (1 + K).BlockTriangular (fun i => OrderDual.toDual (deg i)) := by
    intro i j hij
    have hij' : deg i < deg j := hij
    have hne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hij'
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    by_contra h
    exact absurd (hK i j h) (not_lt.2 hij'.le)
  rw [hB.det]
  apply Finset.prod_eq_one
  intro a _
  have h1 : (1 + K).toSquareBlock (fun i => OrderDual.toDual (deg i)) a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hK0 : K i j = 0 := by
      by_contra h
      have h2 := hK i j h
      have hdeg : deg i = deg j := OrderDual.toDual.injective (hi.trans hj.symm)
      omega
    simp only [toSquareBlock_def, of_apply, add_apply, hK0, add_zero, one_apply,
      Subtype.mk.injEq]
  rw [h1, det_one]

variable {d κ : Matrix ι ι R}

/-- For a matrix `N` of degree zero, the projection onto the basis vectors whose degree has a
given property commutes with `N`. -/
theorem indProj_mul_comm_of_shiftsDegree {N : Matrix ι ι R} (hN : ShiftsDegree deg 0 N)
    (p : ℤ → Prop) [DecidablePred p] :
    indProj R (fun i => p (deg i)) * N = N * indProj R (fun i => p (deg i)) := by
  refine indProj_mul_eq fun i j h => ?_
  rw [hN i j h, add_zero]

omit [DecidableEq ι] in
/-- If `d * d = 0` and `κ` anticommutes with `d`, then `κ * d` has square zero. -/
theorem mul_mul_self_eq_zero (hdd : d * d = 0) (hκd : d * κ + κ * d = 0) :
    κ * d * (κ * d) = 0 := by
  have h1 : d * κ = -(κ * d) := eq_neg_of_add_eq_zero_left hκd
  calc κ * d * (κ * d) = κ * (d * κ) * d := by simp only [Matrix.mul_assoc]
    _ = -(κ * κ * (d * d)) := by rw [h1]; simp only [Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
    _ = 0 := by rw [hdd, Matrix.mul_zero, neg_zero]

/-- The degree `n` part of `1 + κ d`, for a chain map `κ` of degree one with `d κ + κ d = 0`
(the difference of two chain contractions), has determinant one, for every `n`. -/
theorem det_one_add_indProj_eq_mul (hd : ShiftsDegree deg (-1) d) (hdd : d * d = 0)
    (hκ : ShiftsDegree deg 1 κ) (hκd : d * κ + κ * d = 0) (n : ℤ) :
    (1 + indProj R (fun i => deg i = n) * (κ * d)).det = 1 := by
  have hN : ShiftsDegree deg 0 (κ * d) := hκ.mul hd (by norm_num)
  have hNN := mul_mul_self_eq_zero hdd hκd
  have h1 : d * κ = -(κ * d) := eq_neg_of_add_eq_zero_left hκd
  have step : ∀ n : ℤ, (1 + indProj R (fun i => deg i = n) * (κ * d)).det *
      (1 + indProj R (fun i => deg i = n - 1) * (κ * d)).det = 1 := by
    intro n
    have e1 : indProj R (fun i => deg i = n) * κ = κ * indProj R (fun i => deg i = n - 1) := by
      refine indProj_mul_eq fun i j h => ?_
      have := hκ i j h
      constructor <;> intro h' <;> omega
    have e2 : (1 + indProj R (fun i => deg i = n) * (κ * d)).det =
        (1 - indProj R (fun i => deg i = n - 1) * (κ * d)).det := by
      rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, h1,
        Matrix.mul_neg, ← sub_eq_add_neg]
    rw [e2, ← det_mul]
    have e3 : (1 - indProj R (fun i => deg i = n - 1) * (κ * d)) *
        (1 + indProj R (fun i => deg i = n - 1) * (κ * d)) = 1 := by
      have e4 : indProj R (fun i => deg i = n - 1) * (κ * d) *
          (indProj R (fun i => deg i = n - 1) * (κ * d)) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (κ * d),
          ← indProj_mul_comm_of_shiftsDegree hN (fun m => m = n - 1), Matrix.mul_assoc, hNN,
          Matrix.mul_zero, Matrix.mul_zero]
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, e4]
      simp
    rw [e3, det_one]
  obtain ⟨m₀, hm₀⟩ := (Set.finite_range deg).bddBelow
  have hlow : ∀ n, n < m₀ → (1 + indProj R (fun i => deg i = n) * (κ * d)).det = 1 := by
    intro n hn
    rw [indProj_of_forall_not, Matrix.zero_mul, add_zero, det_one]
    intro i hi
    have := hm₀ (Set.mem_range_self i)
    omega
  have key : ∀ k : ℕ, (1 + indProj R (fun i => deg i = m₀ - 1 + k) * (κ * d)).det = 1 := by
    intro k
    induction k with
    | zero => exact hlow _ (by simp)
    | succ k ih =>
      have := step (m₀ - 1 + (k + 1 : ℕ))
      have e5 : m₀ - 1 + ((k + 1 : ℕ) : ℤ) - 1 = m₀ - 1 + k := by push_cast; ring
      rw [e5, ih, mul_one] at this
      exact this
  by_cases hn : n < m₀
  · exact hlow n hn
  · have e6 : n = m₀ - 1 + ((n - m₀ + 1).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [e6]
    exact key _

/-- The part of `1 + κ d` in the degrees of a finite set has determinant one. -/
theorem det_one_add_indProj_mem_mul (hd : ShiftsDegree deg (-1) d) (hdd : d * d = 0)
    (hκ : ShiftsDegree deg 1 κ) (hκd : d * κ + κ * d = 0) (S : Finset ℤ) :
    (1 + indProj R (fun i => deg i ∈ S) * (κ * d)).det = 1 := by
  have hN : ShiftsDegree deg 0 (κ * d) := hκ.mul hd (by norm_num)
  have hNN := mul_mul_self_eq_zero hdd hκd
  induction S using Finset.induction_on with
  | empty =>
    rw [indProj_of_forall_not, Matrix.zero_mul, add_zero, det_one]
    intro i
    simp
  | insert a S ha ih =>
    have e1 : indProj R (fun i => deg i ∈ insert a S) =
        indProj R (fun i => deg i = a) + indProj R (fun i => deg i ∈ S) := by
      rw [← indProj_or]
      · exact indProj_congr fun i => Finset.mem_insert
      · intro i hi
        rw [hi]
        exact ha
    have e2 : 1 + indProj R (fun i => deg i ∈ insert a S) * (κ * d) =
        (1 + indProj R (fun i => deg i = a) * (κ * d)) *
          (1 + indProj R (fun i => deg i ∈ S) * (κ * d)) := by
      have e3 : indProj R (fun i => deg i = a) * (κ * d) *
          (indProj R (fun i => deg i ∈ S) * (κ * d)) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (κ * d),
          ← indProj_mul_comm_of_shiftsDegree hN (fun m => m ∈ S), Matrix.mul_assoc, hNN,
          Matrix.mul_zero, Matrix.mul_zero]
      rw [e1, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e3]
      simp only [Matrix.one_mul, Matrix.mul_one, add_zero]
      abel
    rw [e2, det_mul, ih, det_one_add_indProj_eq_mul hd hdd hκ hκd, mul_one]

omit [DecidableEq ι] [Fintype ι] in
/-- In a ring, `(1 + a) (1 + (1 - a) b) = 1 + (a + b)` when `a ^ 2 = 0`. -/
theorem one_add_mul_one_add_of_mul_self_eq_zero {A : Type*} [Ring A] {a : A} (h : a * a = 0)
    (b : A) : (1 + a) * (1 + (1 - a) * b) = 1 + (a + b) := by
  have h1 : (1 + a) * (1 - a) = 1 := by
    have : (1 + a) * (1 - a) = 1 - a * a := by noncomm_ring
    rw [this, h, sub_zero]
  calc (1 + a) * (1 + (1 - a) * b) = 1 + a + (1 + a) * (1 - a) * b := by noncomm_ring
    _ = 1 + (a + b) := by rw [h1, one_mul, add_assoc]

variable {s s' : Matrix ι ι R}

/-- For two chain contractions `s` and `s'` of a complex with differential `d`, the composite
`(d + s') (d + s)`, restricted to the basis vectors of odd degree, has determinant one. -/
theorem det_toSquareBlockProp_add_mul_add (hd : ShiftsDegree deg (-1) d) (hdd : d * d = 0)
    (hs : ShiftsDegree deg 1 s) (hs' : ShiftsDegree deg 1 s') (hc : d * s + s * d = 1)
    (hc' : d * s' + s' * d = 1) :
    (((d + s') * (d + s)).toSquareBlockProp fun i => ¬ Even (deg i)).det = 1 := by
  have hκ : ShiftsDegree deg 1 (s' - s) := hs'.sub hs
  have hκd : d * (s' - s) + (s' - s) * d = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hc, hc', sub_self]
  have hN : ShiftsDegree deg 0 ((s' - s) * d) := hκ.mul hd (by norm_num)
  have hNN := mul_mul_self_eq_zero hdd hκd
  have hK : ShiftsDegree deg 2 (s' * s) := hs'.mul hs (by norm_num)
  have hT : (d + s') * (d + s) = 1 + ((s' - s) * d + s' * s) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hdd, ← hc, Matrix.sub_mul]
    abel
  have hQN : (1 + indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d)).det = 1 := by
    have h := det_one_add_indProj_mem_mul hd hdd hκ hκd
      ((Finset.univ.image deg).filter fun n => ¬ Even n)
    rwa [indProj_congr (P' := fun i => ¬ Even (deg i))] at h
    intro i
    simp
  have hQQ : indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d) *
      (indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d)) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((s' - s) * d),
      ← indProj_mul_comm_of_shiftsDegree hN (fun m => ¬ Even m), Matrix.mul_assoc, hNN,
      Matrix.mul_zero, Matrix.mul_zero]
  have hM : 1 + indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d + s' * s) =
      (1 + indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d)) *
        (1 + (1 - indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d)) *
          (indProj R (fun i => ¬ Even (deg i)) * (s' * s))) := by
    rw [Matrix.mul_add]
    exact (one_add_mul_one_add_of_mul_self_eq_zero hQQ _).symm
  have hQN' : ShiftsDegree deg 0 (indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d)) :=
    (indProj_shiftsDegree deg _).mul hN (by norm_num)
  have hQK : ShiftsDegree deg 2 (indProj R (fun i => ¬ Even (deg i)) * (s' * s)) :=
    (indProj_shiftsDegree deg _).mul hK (by norm_num)
  have hK' : ShiftsDegree deg 2 ((1 - indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d)) *
      (indProj R (fun i => ¬ Even (deg i)) * (s' * s))) :=
    (ShiftsDegree.one.sub hQN').mul hQK (by norm_num)
  have hdetM : (1 + indProj R (fun i => ¬ Even (deg i)) * ((s' - s) * d + s' * s)).det = 1 := by
    rw [hM, det_mul, hQN, one_mul]
    refine det_one_add_of_lt (deg := deg) fun i j h => ?_
    have := hK' i j h
    omega
  rw [twoBlockTriangular_det _ (fun i => ¬ Even (deg i))] at hdetM
  · have e1 : (1 + indProj R (fun i => ¬ Even (deg i)) *
        ((s' - s) * d + s' * s)).toSquareBlockProp (fun i => ¬ ¬ Even (deg i)) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [toSquareBlockProp_def, of_apply, add_apply, indProj_mul_apply, if_neg hi, add_zero,
        one_apply, one_apply]
      simp only [Subtype.mk.injEq]
    have e2 : (1 + indProj R (fun i => ¬ Even (deg i)) *
        ((s' - s) * d + s' * s)).toSquareBlockProp (fun i => ¬ Even (deg i)) =
        ((d + s') * (d + s)).toSquareBlockProp fun i => ¬ Even (deg i) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [toSquareBlockProp_def, toSquareBlockProp_def, of_apply, of_apply, add_apply,
        indProj_mul_apply, if_pos hi, hT, add_apply]
      rfl
    rw [e1, det_one, mul_one, e2] at hdetM
    exact hdetM
  · intro i hi j hj
    have hij : i ≠ j := by
      rintro rfl
      exact hi hj
    rw [add_apply, indProj_mul_apply, if_neg hi, add_zero, one_apply_ne hij]

omit [DecidableEq ι] in
/-- A product of two matrices exchanging the parity of the degree, restricted to the odd
degrees, is the product of their blocks from even to odd and from odd to even degrees. -/
theorem toSquareBlockProp_mul_of_parity {T T' : Matrix ι ι R}
    (hT' : ∀ i j, T' i j ≠ 0 → (Even (deg i) ↔ ¬ Even (deg j))) :
    (T' * T).toSquareBlockProp (fun i => ¬ Even (deg i)) =
      T'.toBlock (fun i => ¬ Even (deg i)) (fun i => Even (deg i)) *
        T.toBlock (fun i => Even (deg i)) (fun i => ¬ Even (deg i)) := by
  have h0 : T'.toBlock (fun i => ¬ Even (deg i)) (fun i => ¬ Even (deg i)) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [toBlock_apply, zero_apply]
    by_contra h
    exact hi ((hT' i j h).2 hj)
  change (T' * T).toBlock _ _ = _
  rw [toBlock_mul_eq_add (fun i => ¬ Even (deg i)) (fun i => Even (deg i)), h0, Matrix.zero_mul,
    add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- The sum of a matrix of degree `-1` and a matrix of degree `1` exchanges the parity of the
degree. -/
theorem parity_of_shiftsDegree_add (hd : ShiftsDegree deg (-1) d) (hs : ShiftsDegree deg 1 s)
    (i j : ι) (h : (d + s) i j ≠ 0) : Even (deg i) ↔ ¬ Even (deg j) := by
  rw [Int.even_iff, Int.even_iff]
  by_cases hd0 : d i j = 0
  · have := hs i j (by rwa [add_apply, hd0, zero_add] at h)
    omega
  · have := hd i j hd0
    omega

/-- **Uniqueness of the torsion of a based complex up to sign**: two torsions of a complex,
computed from two chain contractions and two bijections between the basis vectors of even and
of odd degree, are equal or opposite. -/
theorem IsContractionTorsion.eq_or_eq_neg {u u' : Rˣ} (hd : ShiftsDegree deg (-1) d)
    (hdd : d * d = 0) (h : IsContractionTorsion deg d u) (h' : IsContractionTorsion deg d u') :
    u' = u ∨ u' = -u := by
  obtain ⟨s, e, hs, hc, hu⟩ := (isContractionTorsion_iff deg d u).1 h
  obtain ⟨s', e', hs', hc', hu'⟩ := (isContractionTorsion_iff deg d u').1 h'
  have h1 : (((d + s').toBlock (fun i => ¬ Even (deg i)) (fun i => Even (deg i))).submatrix
      e (Equiv.refl _)).det * (u : R) = 1 := by
    have e1 : (u : R) = (((d + s).toBlock (fun i => Even (deg i))
      (fun i => ¬ Even (deg i))).submatrix (Equiv.refl _) e).det := hu
    rw [e1, ← det_mul, submatrix_mul_equiv, det_submatrix_equiv_self,
      ← toSquareBlockProp_mul_of_parity (parity_of_shiftsDegree_add hd hs')]
    exact det_toSquareBlockProp_add_mul_add hd hdd hs hs' hc hc'
  have h2 : (((d + s').toBlock (fun i => ¬ Even (deg i)) (fun i => Even (deg i))).submatrix
      e' (Equiv.refl _)).det * (u' : R) = 1 := by
    have e1 : (u' : R) = (((d + s').toBlock (fun i => Even (deg i))
      (fun i => ¬ Even (deg i))).submatrix (Equiv.refl _) e').det := hu'
    rw [e1, ← det_mul, submatrix_mul_equiv, det_submatrix_equiv_self,
      ← toSquareBlockProp_mul_of_parity (parity_of_shiftsDegree_add hd hs')]
    exact det_toSquareBlockProp_add_mul_add hd hdd hs' hs' hc' hc'
  have h3 : ((d + s').toBlock (fun i => ¬ Even (deg i)) (fun i => Even (deg i))).submatrix
      e' (Equiv.refl _) = (((d + s').toBlock (fun i => ¬ Even (deg i))
        (fun i => Even (deg i))).submatrix e (Equiv.refl _)).submatrix (e'.trans e.symm) id := by
    ext i j
    simp
  rw [h3, det_permute] at h2
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.trans e.symm)) with hσ | hσ
  · left
    rw [hσ] at h2
    simp only [Units.val_one, Int.cast_one, one_mul] at h2
    apply Units.ext
    calc (u' : R) = (((d + s').toBlock (fun i => ¬ Even (deg i))
          (fun i => Even (deg i))).submatrix e (Equiv.refl _)).det * (u : R) * u' := by
          rw [h1, one_mul]
      _ = u := by rw [mul_right_comm, h2, one_mul]
  · right
    rw [hσ] at h2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2
    apply Units.ext
    rw [Units.val_neg]
    calc (u' : R) = (((d + s').toBlock (fun i => ¬ Even (deg i))
          (fun i => Even (deg i))).submatrix e (Equiv.refl _)).det * (u : R) * u' := by
          rw [h1, one_mul]
      _ = -u := by rw [mul_right_comm, ← neg_neg (_ * (u' : R)), h2, neg_mul, one_mul]

end Unique

end Matrix
