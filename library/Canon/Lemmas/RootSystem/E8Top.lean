/-
The root system of type `E₈`: finite type, the highest root and the roots of greatest height.
-/
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.RootNormSymm
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The top of the root system of type `E₈`

Let `C` be a Cartan datum on an index type `I` with an equivalence `e : I ≃ Fin 8` under which
its Cartan matrix is Mathlib's `CartanMatrix.E₈` (Bourbaki's labels, starting at `0`).

* `CartanDatum.IsFiniteType.mem_roots_of_rootNorm_eq`: in a datum of finite type with equal
  symmetrizers, a nonnegative element of the root lattice of the square length of a simple root
  is a root.
* `CartanDatum.isFiniteType_of_cartan_apply_eq_E₈`,
  `CartanDatum.isIndecomposable_of_cartan_apply_eq_E₈`: the datum is of finite type and
  indecomposable.
* `CartanDatum.mem_positiveRoots_iff_of_cartan_apply_eq_E₈`: the positive roots are the
  nonnegative `β` with `∑ i, β i * ⟨β, α_i^∨⟩ = 2`.
* `CartanDatum.isGreatest_roots_of_cartan_apply_eq_E₈`: the greatest root is
  `(2, 3, 4, 6, 5, 4, 3, 2)`, the only root with a dominant weight.
* `CartanDatum.eq_of_mem_positiveRoots_of_le_sum_of_cartan_apply_eq_E₈`: the six positive roots
  of height at least `24`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- In a datum of finite type with equal symmetrizers, a nonnegative element of the root
lattice with the square length of a simple root is a root. -/
theorem IsFiniteType.mem_roots_of_rootNorm_eq (hC : C.IsFiniteType)
    (hd : ∀ i j, C.d i = C.d j) (i₀ : I) {β : I → ℤ} (hβ : 0 ≤ β)
    (h : C.rootNorm β = 2 * C.d i₀) : β ∈ C.roots := by
  have hd0 : (0 : ℤ) < C.d i₀ := by exact_mod_cast C.d_pos i₀
  induction hn : (∑ i, β i).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    -- some simple root has a positive coefficient and a positive pairing
    have hsum : C.rootNorm β = C.d i₀ * ∑ i, β i * C.toWeight β i := by
      rw [rootNorm, form, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd i i₀]
      ring
    obtain ⟨i, hi⟩ : ∃ i, 0 < β i * C.toWeight β i := by
      by_contra hall
      have : ∑ i, β i * C.toWeight β i ≤ 0 :=
        Finset.sum_nonpos fun i _ => not_lt.mp fun hi => hall ⟨i, hi⟩
      nlinarith
    have hβi : 0 < β i := by
      rcases (hβ i).lt_or_eq with h1 | h1
      · exact h1
      · simp only [Pi.zero_apply] at h1
        rw [← h1, zero_mul] at hi
        exact absurd hi (lt_irrefl _)
    have hxi : 0 < C.toWeight β i := (pos_iff_pos_of_mul_pos hi).mp hβi
    -- the square length of `β - α_i`
    have hnorm : C.rootNorm (β - Pi.single i 1) = C.d i₀ * (4 - 2 * C.toWeight β i) := by
      rw [rootNorm_sub, rootNorm_single, h, toWeight_single, ← toWeight_single,
        form_toWeight_comm, form_single_left, hd i i₀]
      ring
    have hle : C.toWeight β i ≤ 2 := by
      have := hC.rootNorm_nonneg (β - Pi.single i 1)
      rw [hnorm] at this
      nlinarith
    rcases (show C.toWeight β i = 2 ∨ C.toWeight β i = 1 by omega) with h2 | h1
    · rw [h2] at hnorm
      have h0 := hC.eq_zero_of_rootNorm_eq_zero (by rw [hnorm]; ring)
      rw [sub_eq_zero.mp h0]
      exact C.single_mem_roots i
    · have hγ0 : 0 ≤ β - Pi.single i 1 := fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simpa [Pi.single_eq_of_ne hj] using hβ j
      have hγ : β - Pi.single i 1 ∈ C.roots := by
        refine ih _ ?_ hγ0 (by rw [hnorm, h1]; ring) rfl
        have hs : ∑ j, (β - Pi.single i (1 : ℤ) : I → ℤ) j = ∑ j, β j - 1 := by
          simp [Finset.sum_sub_distrib]
        have hpos : 0 < ∑ j, β j :=
          Finset.sum_pos' (fun j _ => hβ j) ⟨i, Finset.mem_univ i, hβi⟩
        rw [hs, ← hn]
        omega
      have hrefl := C.rootReflection_mem_roots i hγ
      have hw : C.toWeight (β - Pi.single i 1) i = -1 := by
        rw [toWeight_sub, Pi.sub_apply, h1, toWeight_single, simpleRoot, C.cartan_diag]
        rfl
      rw [rootReflection, hw, neg_one_smul, sub_neg_eq_add, sub_add_cancel] at hrefl
      exact hrefl

/-! ### Coordinates in type `E₈` -/

section E8

variable {e : I ≃ Fin 8}

omit [DecidableEq I] in
/-- A sum over the index set of a datum of type `E₈`, written out. -/
theorem sum_eq_of_equiv_fin_eight (e : I ≃ Fin 8) (f : I → ℤ) :
    ∑ i, f i = f (e.symm 0) + f (e.symm 1) + f (e.symm 2) + f (e.symm 3) + f (e.symm 4) +
      f (e.symm 5) + f (e.symm 6) + f (e.symm 7) := by
  rw [← e.symm.sum_comp f, Fin.sum_univ_eight]

omit [DecidableEq I] in
/-- A datum of type `E₈` is indecomposable. -/
theorem isIndecomposable_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_rank_lt (fun i => 7 - (e i).val) (e.symm 7) fun i hi => ?_
  have hk : e i ≠ 7 := fun h => hi (by rw [← h, e.symm_apply_apply])
  refine ⟨e.symm (![2, 3, 3, 4, 5, 6, 7, 7] (e i)), ?_, ?_⟩
  · rw [e.apply_symm_apply]
    generalize e i = k at hk
    fin_cases k <;> first | exact absurd rfl hk | decide
  · rw [he, e.apply_symm_apply]
    generalize e i = k at hk
    fin_cases k <;> first | exact absurd rfl hk | decide

omit [DecidableEq I] in
/-- The symmetrizers of a datum of type `E₈` are equal. -/
theorem d_eq_of_cartan_apply_eq_E₈ (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (i j : I) : C.d i = C.d j :=
  (isIndecomposable_of_cartan_apply_eq_E₈ he).d_eq_of_isSymm
    (Matrix.IsSymm.ext fun i j => by rw [he, he, CartanMatrix.E₈_isSymm.apply]) i j

omit [DecidableEq I] in
/-- The weight of an element of the root lattice of `E₈`, in Bourbaki's labels. -/
theorem toWeight_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (β : I → ℤ) :
    C.toWeight β = fun i =>
      ![2 * β (e.symm 0) - β (e.symm 2),
        2 * β (e.symm 1) - β (e.symm 3),
        2 * β (e.symm 2) - β (e.symm 0) - β (e.symm 3),
        2 * β (e.symm 3) - β (e.symm 1) - β (e.symm 2) - β (e.symm 4),
        2 * β (e.symm 4) - β (e.symm 3) - β (e.symm 5),
        2 * β (e.symm 5) - β (e.symm 4) - β (e.symm 6),
        2 * β (e.symm 6) - β (e.symm 5) - β (e.symm 7),
        2 * β (e.symm 7) - β (e.symm 6)] (e i) := by
  funext i
  rw [toWeight_apply, sum_eq_of_equiv_fin_eight e]
  simp only [he, Equiv.apply_symm_apply]
  generalize e i = k
  fin_cases k <;> simp [CartanMatrix.E₈] <;> ring

omit [DecidableEq I] in
/-- The square length in `E₈`: the common symmetrizer times `∑ i, β i * ⟨β, α_i^∨⟩`. -/
theorem rootNorm_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (β : I → ℤ) (i₀ : I) :
    C.rootNorm β = C.d i₀ * ∑ i, β i * C.toWeight β i := by
  rw [rootNorm, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d_eq_of_cartan_apply_eq_E₈ he i i₀]
  ring

omit [DecidableEq I] in
/-- The form of `E₈` as a sum of squares. -/
theorem sum_mul_toWeight_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (β : I → ℤ) :
    60 * ∑ i, β i * C.toWeight β i =
      30 * (2 * β (e.symm 0) - β (e.symm 2)) ^ 2 + 30 * (2 * β (e.symm 1) - β (e.symm 3)) ^ 2 +
        10 * (3 * β (e.symm 2) - 2 * β (e.symm 3)) ^ 2 +
        2 * (5 * β (e.symm 3) - 6 * β (e.symm 4)) ^ 2 +
        3 * (4 * β (e.symm 4) - 5 * β (e.symm 5)) ^ 2 +
        5 * (3 * β (e.symm 5) - 4 * β (e.symm 6)) ^ 2 +
        10 * (2 * β (e.symm 6) - 3 * β (e.symm 7)) ^ 2 + 30 * β (e.symm 7) ^ 2 := by
  rw [sum_eq_of_equiv_fin_eight e, toWeight_of_cartan_apply_eq_E₈ he]
  simp only [Equiv.apply_symm_apply]
  simp
  ring

omit [DecidableEq I] in
/-- A datum of type `E₈` is of finite type. -/
theorem isFiniteType_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) : C.IsFiniteType := by
  intro β hβ
  have hd0 : (0 : ℤ) < C.d (e.symm 0) := by exact_mod_cast C.d_pos _
  rw [rootNorm_of_cartan_apply_eq_E₈ he β (e.symm 0)]
  refine mul_pos hd0 ?_
  by_contra hle
  have h := sum_mul_toWeight_of_cartan_apply_eq_E₈ he β
  have hz : ∀ {a : ℤ}, a ^ 2 ≤ 0 → a = 0 := fun ha =>
    pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm ha (sq_nonneg _))
  have s0 := sq_nonneg (2 * β (e.symm 0) - β (e.symm 2))
  have s1 := sq_nonneg (2 * β (e.symm 1) - β (e.symm 3))
  have s2 := sq_nonneg (3 * β (e.symm 2) - 2 * β (e.symm 3))
  have s3 := sq_nonneg (5 * β (e.symm 3) - 6 * β (e.symm 4))
  have s4 := sq_nonneg (4 * β (e.symm 4) - 5 * β (e.symm 5))
  have s5 := sq_nonneg (3 * β (e.symm 5) - 4 * β (e.symm 6))
  have s6 := sq_nonneg (2 * β (e.symm 6) - 3 * β (e.symm 7))
  have s7 := sq_nonneg (β (e.symm 7))
  have h7 : β (e.symm 7) = 0 := hz (by linarith)
  have h6 : β (e.symm 6) = 0 := by
    have := hz (a := 2 * β (e.symm 6) - 3 * β (e.symm 7)) (by linarith)
    omega
  have h5 : β (e.symm 5) = 0 := by
    have := hz (a := 3 * β (e.symm 5) - 4 * β (e.symm 6)) (by linarith)
    omega
  have h4 : β (e.symm 4) = 0 := by
    have := hz (a := 4 * β (e.symm 4) - 5 * β (e.symm 5)) (by linarith)
    omega
  have h3 : β (e.symm 3) = 0 := by
    have := hz (a := 5 * β (e.symm 3) - 6 * β (e.symm 4)) (by linarith)
    omega
  have h2 : β (e.symm 2) = 0 := by
    have := hz (a := 3 * β (e.symm 2) - 2 * β (e.symm 3)) (by linarith)
    omega
  have h1 : β (e.symm 1) = 0 := by
    have := hz (a := 2 * β (e.symm 1) - β (e.symm 3)) (by linarith)
    omega
  have h0 : β (e.symm 0) = 0 := by
    have := hz (a := 2 * β (e.symm 0) - β (e.symm 2)) (by linarith)
    omega
  refine hβ (funext fun i => ?_)
  rw [← e.symm_apply_apply i]
  generalize e i = k
  fin_cases k <;> assumption

/-! ### The roots of `E₈` -/

omit [DecidableEq I] in
/-- A root `β` of `E₈` has `∑ i, β i * ⟨β, α_i^∨⟩ = 2`. -/
theorem sum_mul_toWeight_of_mem_roots_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ}
    (hβ : β ∈ C.roots) : ∑ i, β i * C.toWeight β i = 2 := by
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  rw [rootNorm_of_cartan_apply_eq_E₈ he β j, mul_comm 2] at hj
  have hd0 : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
  exact mul_left_cancel₀ hd0 hj

omit [DecidableEq I] in
/-- The pairing with the coroot of a root of `E₈`. -/
theorem corootPairing_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ}
    (hβ : β ∈ C.roots) (x : I → ℤ) : C.corootPairing β x = ∑ i, β i * x i := by
  have hd0 : (2 * C.d (e.symm 0) : ℤ) ≠ 0 := by
    have := C.d_pos (e.symm 0)
    positivity
  have hform : C.form β x = C.d (e.symm 0) * ∑ i, β i * x i := by
    rw [form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d_eq_of_cartan_apply_eq_E₈ he i (e.symm 0)]
    ring
  rw [corootPairing, rootNorm_of_cartan_apply_eq_E₈ he β (e.symm 0),
    sum_mul_toWeight_of_mem_roots_of_cartan_apply_eq_E₈ he hβ, hform, ← mul_assoc,
    mul_comm (C.d (e.symm 0) : ℤ) 2]
  exact Int.mul_ediv_cancel_left _ hd0

/-- The positive roots of `E₈` are the nonnegative elements of the root lattice with
`∑ i, β i * ⟨β, α_i^∨⟩ = 2`. -/
theorem mem_positiveRoots_iff_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ} :
    β ∈ C.positiveRoots ↔ 0 ≤ β ∧ ∑ i, β i * C.toWeight β i = 2 := by
  refine ⟨fun h => ⟨h.2, sum_mul_toWeight_of_mem_roots_of_cartan_apply_eq_E₈ he h.1⟩,
    fun h => ⟨?_, h.1⟩⟩
  refine (isFiniteType_of_cartan_apply_eq_E₈ he).mem_roots_of_rootNorm_eq
    (d_eq_of_cartan_apply_eq_E₈ he) (e.symm 0) h.1 ?_
  rw [rootNorm_of_cartan_apply_eq_E₈ he β (e.symm 0), h.2]
  ring

/-- Arithmetic of the dominant root of `E₈`: nonnegative integers `y` with `b = A⁻¹ y` and
`∑ b k * y k = 2` are those of the last fundamental weight. -/
private theorem e8_dominant_aux {b0 b1 b2 b3 b4 b5 b6 b7 y0 y1 y2 y3 y4 y5 y6 y7 : ℤ}
    (w0 : y0 = 2 * b0 - b2) (w1 : y1 = 2 * b1 - b3) (w2 : y2 = 2 * b2 - b0 - b3)
    (w3 : y3 = 2 * b3 - b1 - b2 - b4) (w4 : y4 = 2 * b4 - b3 - b5) (w5 : y5 = 2 * b5 - b4 - b6)
    (w6 : y6 = 2 * b6 - b5 - b7) (w7 : y7 = 2 * b7 - b6)
    (x0 : 0 ≤ y0) (x1 : 0 ≤ y1) (x2 : 0 ≤ y2) (x3 : 0 ≤ y3) (x4 : 0 ≤ y4) (x5 : 0 ≤ y5)
    (x6 : 0 ≤ y6) (x7 : 0 ≤ y7)
    (hs : b0 * y0 + b1 * y1 + b2 * y2 + b3 * y3 + b4 * y4 + b5 * y5 + b6 * y6 + b7 * y7 = 2) :
    b0 = 2 ∧ b1 = 3 ∧ b2 = 4 ∧ b3 = 6 ∧ b4 = 5 ∧ b5 = 4 ∧ b6 = 3 ∧ b7 = 2 := by
  have e0 : b0 = 4 * y0 + 5 * y1 + 7 * y2 + 10 * y3 + 8 * y4 + 6 * y5 + 4 * y6 + 2 * y7 := by
    omega
  have e1 : b1 = 5 * y0 + 8 * y1 + 10 * y2 + 15 * y3 + 12 * y4 + 9 * y5 + 6 * y6 + 3 * y7 := by
    omega
  have e2 : b2 = 7 * y0 + 10 * y1 + 14 * y2 + 20 * y3 + 16 * y4 + 12 * y5 + 8 * y6 + 4 * y7 := by
    omega
  have e3 : b3 = 10 * y0 + 15 * y1 + 20 * y2 + 30 * y3 + 24 * y4 + 18 * y5 + 12 * y6 + 6 * y7 := by
    omega
  have e4 : b4 = 8 * y0 + 12 * y1 + 16 * y2 + 24 * y3 + 20 * y4 + 15 * y5 + 10 * y6 + 5 * y7 := by
    omega
  have e5 : b5 = 6 * y0 + 9 * y1 + 12 * y2 + 18 * y3 + 15 * y4 + 12 * y5 + 8 * y6 + 4 * y7 := by
    omega
  have e6 : b6 = 4 * y0 + 6 * y1 + 8 * y2 + 12 * y3 + 10 * y4 + 8 * y5 + 6 * y6 + 3 * y7 := by
    omega
  have e7 : b7 = 2 * y0 + 3 * y1 + 4 * y2 + 6 * y3 + 5 * y4 + 4 * y5 + 3 * y6 + 2 * y7 := by
    omega
  have q0 : 4 * y0 ≤ b0 * y0 := by
    rcases x0.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x0
  have q1 : 8 * y1 ≤ b1 * y1 := by
    rcases x1.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x1
  have q2 : 14 * y2 ≤ b2 * y2 := by
    rcases x2.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x2
  have q3 : 30 * y3 ≤ b3 * y3 := by
    rcases x3.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x3
  have q4 : 20 * y4 ≤ b4 * y4 := by
    rcases x4.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x4
  have q5 : 12 * y5 ≤ b5 * y5 := by
    rcases x5.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x5
  have q6 : 6 * y6 ≤ b6 * y6 := by
    rcases x6.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x6
  have q7 : 2 * y7 ≤ b7 * y7 := by
    rcases x7.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by omega) x7
  obtain rfl : y0 = 0 := by omega
  obtain rfl : y1 = 0 := by omega
  obtain rfl : y2 = 0 := by omega
  obtain rfl : y3 = 0 := by omega
  obtain rfl : y4 = 0 := by omega
  obtain rfl : y5 = 0 := by omega
  obtain rfl : y6 = 0 := by omega
  have h7 : y7 = 1 := by
    rcases (show y7 = 0 ∨ y7 = 1 by omega) with h | h
    · rw [h] at hs
      omega
    · exact h
  subst h7
  omega

omit [DecidableEq I] in
/-- The only root of `E₈` with a dominant weight is `(2, 3, 4, 6, 5, 4, 3, 2)`. -/
theorem eq_of_isDominant_toWeight_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ}
    (hβ : β ∈ C.roots) (hdom : C.IsDominant (C.toWeight β)) :
    β = fun i => ![2, 3, 4, 6, 5, 4, 3, 2] (e i) := by
  have hs := sum_mul_toWeight_of_mem_roots_of_cartan_apply_eq_E₈ he hβ
  rw [sum_eq_of_equiv_fin_eight e] at hs
  have hw := toWeight_of_cartan_apply_eq_E₈ he β
  have w0 := congrFun hw (e.symm 0)
  have w1 := congrFun hw (e.symm 1)
  have w2 := congrFun hw (e.symm 2)
  have w3 := congrFun hw (e.symm 3)
  have w4 := congrFun hw (e.symm 4)
  have w5 := congrFun hw (e.symm 5)
  have w6 := congrFun hw (e.symm 6)
  have w7 := congrFun hw (e.symm 7)
  simp only [Equiv.apply_symm_apply] at w0 w1 w2 w3 w4 w5 w6 w7
  simp at w0 w1 w2 w3 w4 w5 w6 w7
  have x0 := hdom (e.symm 0)
  have x1 := hdom (e.symm 1)
  have x2 := hdom (e.symm 2)
  have x3 := hdom (e.symm 3)
  have x4 := hdom (e.symm 4)
  have x5 := hdom (e.symm 5)
  have x6 := hdom (e.symm 6)
  have x7 := hdom (e.symm 7)
  generalize C.toWeight β (e.symm 0) = y0 at *
  generalize C.toWeight β (e.symm 1) = y1 at *
  generalize C.toWeight β (e.symm 2) = y2 at *
  generalize C.toWeight β (e.symm 3) = y3 at *
  generalize C.toWeight β (e.symm 4) = y4 at *
  generalize C.toWeight β (e.symm 5) = y5 at *
  generalize C.toWeight β (e.symm 6) = y6 at *
  generalize C.toWeight β (e.symm 7) = y7 at *
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    e8_dominant_aux w0 w1 w2 w3 w4 w5 w6 w7 x0 x1 x2 x3 x4 x5 x6 x7 hs
  funext i
  rw [← e.symm_apply_apply i, e.apply_symm_apply]
  generalize e i = k
  fin_cases k <;> simpa

/-- The greatest root of `E₈`. -/
theorem isGreatest_roots_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) :
    IsGreatest C.roots (fun i => ![2, 3, 4, 6, 5, 4, 3, 2] (e i)) := by
  have hg := (isFiniteType_of_cartan_apply_eq_E₈ he).isGreatest_highestRoot
    (isIndecomposable_of_cartan_apply_eq_E₈ he)
  have hdom : C.IsDominant (C.toWeight C.highestRoot) :=
    IsFiniteType.toWeight_nonneg_of_maximal (fun i _ hβ => C.rootReflection_mem_roots i hβ)
      ⟨hg.1, fun β hβ _ => hg.2 hβ⟩
  rw [← eq_of_isDominant_toWeight_of_cartan_apply_eq_E₈ he hg.1 hdom]
  exact hg

/-! ### The roots of greatest height -/

omit [DecidableEq I] in
/-- The weight of the element of the root lattice of `E₈` with coordinates `t`. -/
theorem toWeight_comp_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (t : Fin 8 → ℤ) :
    C.toWeight (fun i => t (e i)) = fun i => (CartanMatrix.E₈.mulVec t) (e i) := by
  funext i
  rw [toWeight_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [he, mul_comm]

/-- The coordinates of the positive roots of `E₈` of height at least `24`. -/
private def e8Top : List (Fin 8 → ℤ) :=
  [![2, 3, 4, 6, 5, 4, 3, 2], ![2, 3, 4, 6, 5, 4, 3, 1], ![2, 3, 4, 6, 5, 4, 2, 1],
    ![2, 3, 4, 6, 5, 3, 2, 1], ![2, 3, 4, 6, 4, 3, 2, 1], ![2, 3, 4, 5, 4, 3, 2, 1]]

set_option maxRecDepth 100000 in
/-- A simple reflection that lowers one of the six highest roots of `E₈` gives another of them
or a root of height less than `24`. -/
private theorem e8Top_step : ∀ t ∈ e8Top, ∀ k : Fin 8, 0 < (CartanMatrix.E₈.mulVec t) k →
    t - (CartanMatrix.E₈.mulVec t) k • Pi.single k (1 : ℤ) ∈ e8Top ∨
      ∑ l, t l < 24 + (CartanMatrix.E₈.mulVec t) k := by
  decide

/-- A positive root of `E₈` of height at least `24` is one of the six of the list. -/
private theorem exists_mem_e8Top (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    {β : I → ℤ} (hβ : β ∈ C.positiveRoots) (h : 24 ≤ ∑ i, β i) :
    ∃ t ∈ e8Top, β = fun i => t (e i) := by
  have hg := isGreatest_roots_of_cartan_apply_eq_E₈ he
  induction hn : (29 - ∑ i, β i).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    by_cases hdom : C.IsDominant (C.toWeight β)
    · exact ⟨_, by simp [e8Top],
        eq_of_isDominant_toWeight_of_cartan_apply_eq_E₈ he hβ.1 hdom⟩
    · obtain ⟨i, hi⟩ : ∃ i, C.toWeight β i < 0 := by
        simpa [IsDominant] using hdom
      have hγr : C.rootReflection i β ∈ C.roots := C.rootReflection_mem_roots i hβ.1
      have hsum : ∑ j, C.rootReflection i β j = ∑ j, β j - C.toWeight β i := by
        simp [rootReflection, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hβγ : β ≤ C.rootReflection i β := fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
          omega
        · simp [rootReflection, Pi.single_eq_of_ne hj]
      have hle : ∑ j, C.rootReflection i β j ≤ 29 := by
        refine (Finset.sum_le_sum fun j _ => hg.2 hγr j).trans_eq ?_
        rw [sum_eq_of_equiv_fin_eight e]
        simp
      obtain ⟨t, ht, hγt⟩ := ih _ (by omega) ⟨hγr, hβ.2.trans hβγ⟩ (by omega) rfl
      have hwγ : C.toWeight (C.rootReflection i β) i = -C.toWeight β i := by
        rw [toWeight_rootReflection]
        simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          C.cartan_diag]
        ring
      have hwt : C.toWeight (C.rootReflection i β) i = (CartanMatrix.E₈.mulVec t) (e i) := by
        rw [hγt, toWeight_comp_of_cartan_apply_eq_E₈ he]
      have hβ' : β = fun j =>
          (t - (CartanMatrix.E₈.mulVec t) (e i) • Pi.single (e i) (1 : ℤ) : Fin 8 → ℤ)
            (e j) := by
        conv_lhs => rw [← C.rootReflection_rootReflection i β]
        rw [rootReflection, hwt, hγt]
        funext j
        simp [Pi.single_apply]
      rcases e8Top_step t ht (e i) (by rw [← hwt, hwγ]; omega) with h1 | h1
      · exact ⟨_, h1, hβ'⟩
      · exfalso
        have h2 : ∑ j, C.rootReflection i β j = ∑ l, t l := by
          rw [hγt]
          exact e.sum_comp t
        rw [← hwt, hwγ] at h1
        omega

/-- The positive roots of `E₈` of height at least `24`: one in each height, the highest root
less the last `29 - height` simple roots of the long arm. -/
theorem eq_of_mem_positiveRoots_of_le_sum_of_cartan_apply_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ}
    (hβ : β ∈ C.positiveRoots) (h : 24 ≤ ∑ i, β i) :
    (β = fun i => ![2, 3, 4, 6, 5, 4, 3, 2] (e i)) ∨
    (β = fun i => ![2, 3, 4, 6, 5, 4, 3, 1] (e i)) ∨
    (β = fun i => ![2, 3, 4, 6, 5, 4, 2, 1] (e i)) ∨
    (β = fun i => ![2, 3, 4, 6, 5, 3, 2, 1] (e i)) ∨
    (β = fun i => ![2, 3, 4, 6, 4, 3, 2, 1] (e i)) ∨
    (β = fun i => ![2, 3, 4, 5, 4, 3, 2, 1] (e i)) := by
  obtain ⟨t, ht, rfl⟩ := exists_mem_e8Top he hβ h
  simp only [e8Top, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end E8

end CartanDatum

end QuantumGroup
