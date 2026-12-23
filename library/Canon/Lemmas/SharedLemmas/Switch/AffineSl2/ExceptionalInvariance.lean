import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.VacuumRow

/-!
# The exceptional modular invariants, on the official matrices

Every value of the kernel `sin (π x / n)` is an integer combination of the values at
`0 ≤ j ≤ n / 2`. At the levels `10`, `16` and `28` commutation with `S` thus becomes a finite
computation with integers; at level `16` it also uses `sin (π / 2) = 2 sin (π / 6)`. The proof in
the library does this for a second copy of the matrices, on shifted labels.

## Main results

* `AffineSl2.isModularInvariant_exceptional_switched`
-/

open Finset hiding fold
open Matrix AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas.SlTwo

variable {k n : ℕ}

/-- The coefficient of the value at `j ≤ n / 2` in the value at `x` of the kernel. -/
def coord (n : ℕ) (x : ℤ) (j : ℕ) : ℤ :=
  if min (fold n x) (n - fold n x) = j then sgn n x else 0

/-- A value of the kernel as a combination of those on the first half of the labels. -/
theorem sn_eq_sum_coord (hn : n ≠ 0) (x : ℤ) :
    sn n x = ∑ j ∈ range (n / 2 + 1), (coord n x j : ℝ) * sn n j := by
  have hle := fold_le hn x
  rw [sum_eq_single (min (fold n x) (n - fold n x))]
  · rw [coord, if_pos rfl, sn_eq hn x]
    rcases le_total (fold n x) (n - fold n x) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.cast_sub hle, sn_self_sub hn]
  · intro j _ hj
    simp [coord, Ne.symm hj]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- The coefficient at `j ≤ n / 2` of the defect of commutation with the kernel, at the shifted
labels `a` and `b`, of the symmetric relation that joins a label `a` to the labels in `B a`. -/
def defect (n : ℕ) (B : ℕ → Finset ℕ) (a b j : ℕ) : ℤ :=
  ∑ c ∈ B a, coord n ((c : ℤ) * b) j - ∑ c ∈ B b, coord n ((a : ℤ) * c) j

/-- The defect of commutation as a combination of kernel values. -/
theorem sum_defect_mul (hn : n ≠ 0) (B : ℕ → Finset ℕ) (a b : ℕ) :
    ∑ j ∈ range (n / 2 + 1), (defect n B a b j : ℝ) * sn n j =
      ∑ c ∈ B a, sn n ((c : ℤ) * b) - ∑ c ∈ B b, sn n ((a : ℤ) * c) := by
  simp only [defect, Int.cast_sub, Int.cast_sum, sub_mul, sum_sub_distrib, sum_mul]
  congr 1 <;> rw [sum_comm] <;> exact sum_congr rfl fun c _ => (sn_eq_sum_coord hn _).symm

/-- The finite conditions under which the indicator of a symmetric relation between shifted labels
is a modular invariant. -/
theorem isModularInvariant_of_defect (hk : k + 2 = n) {W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (B : ℕ → Finset ℕ)
    (hW : ∀ a b : Fin (k + 1), W a b = ((if (b : ℕ) + 1 ∈ B (a + 1) then 1 else 0 : ℤ) : ℂ))
    (h₁ : 1 ∈ B 1) (hB : ∀ a < n, ∀ b ∈ B a, 0 < b ∧ b < n ∧ a ∈ B b ∧
      a * a % (4 * n) = b * b % (4 * n))
    (h₃ : ∀ a < n, 0 < a → ∀ b < n, 0 < b →
      ∑ j ∈ range (n / 2 + 1), (defect n B a b j : ℝ) * sn n j = 0) :
    IsModularInvariant k W where
  exists_natCast a b := ⟨if (b : ℕ) + 1 ∈ B (a + 1) then 1 else 0, by rw [hW]; push_cast; rfl⟩
  vacuum := by rw [hW]; simp [h₁]
  mul_sMatrix := by
    subst hk
    have hsum : ∀ a : Fin (k + 1), ∀ f : ℕ → ℝ,
        ∑ c : Fin (k + 1), (if (c : ℕ) + 1 ∈ B (a + 1) then f (c + 1) else 0) =
          ∑ c ∈ B (a + 1), f c := by
      intro a f
      rw [sum_shiftedLabel k fun c => if c ∈ B (a + 1) then f c else 0, sum_ite_mem]
      refine sum_congr (inter_eq_right.2 fun c hc => ?_) fun _ _ => rfl
      obtain ⟨h0, h1, -⟩ := hB (a + 1) (by omega) c hc
      exact mem_Ioo.2 ⟨h0, h1⟩
    ext a b
    have h := h₃ (a + 1) (by omega) (by omega) (b + 1) (by omega) (by omega)
    rw [sum_defect_mul (by omega), sub_eq_zero, ← hsum a fun c => sn (k + 2) ((c : ℤ) * _),
      ← hsum b fun c => sn (k + 2) (_ * (c : ℤ))] at h
    have h' := congrArg (fun x : ℝ => ((Real.sqrt (2 / (k + 2)) * x : ℝ) : ℂ)) h
    simp only [mul_sum, Complex.ofReal_sum] at h'
    simp only [Matrix.mul_apply, hW, sMatrix_eq_sn]
    refine Eq.trans ?_ (h'.trans ?_) <;> refine sum_congr rfl fun c _ => ?_
    · split_ifs <;> simp
    · rw [if_congr (show (c : ℕ) + 1 ∈ B (b + 1) ↔ (b : ℕ) + 1 ∈ B (c + 1) from
        ⟨fun h => (hB _ (by omega) _ h).2.2.1, fun h => (hB _ (by omega) _ h).2.2.1⟩) rfl rfl]
      split_ifs <;> simp
  mul_tMatrix := by
    subst hk
    have hT : tMatrix k = Matrix.diagonal fun a => tMatrix k a a := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [tMatrix, hab]
    ext a b
    rw [hT, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, hW]
    split_ifs with hP
    · rw [(tMatrix_apply_eq_iff k a b).2 (hB _ (by omega) _ hP).2.2.2]
    · simp

/-- The matrix of type `E₆` is a modular invariant: the two labels of each block are joined. -/
theorem isModularInvariant_exceptionalE6 : IsModularInvariant 10 exceptionalE6 := by
  let B : ℕ → Finset ℕ := fun a => if a ∈ [1, 7] then {1, 7} else if a ∈ [4, 8] then {4, 8} else
    if a ∈ [5, 11] then {5, 11} else ∅
  have h : ∀ a < 12, 0 < a → ∀ b < 12, 0 < b → ∀ j < 7, defect 12 B a b j = 0 := by
    decide +kernel
  refine isModularInvariant_of_defect rfl B (fun a b => ?_) (by decide) (by decide)
    fun a ha ha₀ b hb hb₀ => sum_eq_zero fun j hj => ?_
  · simp only [exceptionalE6, Matrix.add_apply, vecMulVec_apply, labelVector_mul_labelVector,
      ← Int.cast_add]
    refine congrArg (Int.cast : ℤ → ℂ) ?_
    revert a b
    decide
  · rw [h a ha ha₀ b hb hb₀ j (mem_range.1 hj)]; simp

/-- The matrix of type `E₈` is a modular invariant: the four labels of each block are joined. -/
theorem isModularInvariant_exceptionalE8 : IsModularInvariant 28 exceptionalE8 := by
  let B : ℕ → Finset ℕ := fun a => if a ∈ [1, 11, 19, 29] then {1, 11, 19, 29} else
    if a ∈ [7, 13, 17, 23] then {7, 13, 17, 23} else ∅
  have h : ∀ a < 30, 0 < a → ∀ b < 30, 0 < b → ∀ j < 16, defect 30 B a b j = 0 := by
    decide +kernel
  refine isModularInvariant_of_defect rfl B (fun a b => ?_) (by decide) (by decide)
    fun a ha ha₀ b hb hb₀ => sum_eq_zero fun j hj => ?_
  · simp only [exceptionalE8, Matrix.add_apply, vecMulVec_apply, labelVector_mul_labelVector,
      ← Int.cast_add]
    refine congrArg (Int.cast : ℤ → ℂ) ?_
    revert a b
    decide
  · rw [h a ha ha₀ b hb hb₀ j (mem_range.1 hj)]; simp

/-- The matrix of type `E₇` is a modular invariant: the two labels of the blocks `{1, 17}`,
`{5, 13}` and `{7, 11}` are joined, and the label `9` is joined to `3`, `9` and `15`. -/
theorem isModularInvariant_exceptionalE7 : IsModularInvariant 16 exceptionalE7 := by
  let B : ℕ → Finset ℕ := fun a => if a ∈ [1, 17] then {1, 17} else if a ∈ [5, 13] then {5, 13} else
    if a ∈ [7, 11] then {7, 11} else if a = 9 then {3, 9, 15} else if a ∈ [3, 15] then {9} else ∅
  have h : ∀ a < 18, 0 < a → ∀ b < 18, 0 < b →
      (∀ j ∈ range 10 \ {3, 9}, defect 18 B a b j = 0) ∧
        defect 18 B a b 3 + 2 * defect 18 B a b 9 = 0 := by
    decide +kernel
  refine isModularInvariant_of_defect rfl B (fun a b => ?_) (by decide) (by decide)
    fun a ha ha₀ b hb hb₀ => ?_
  · simp only [exceptionalE7, Matrix.add_apply, vecMulVec_apply, labelVector_mul_labelVector,
      ← Int.cast_add]
    refine congrArg (Int.cast : ℤ → ℂ) ?_
    revert a b
    decide
  · obtain ⟨h0, h39⟩ := h a ha ha₀ b hb hb₀
    have e9 : sn 18 9 = 2 * sn 18 3 := by
      unfold sn
      rw [show Real.pi * ((9 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
        show Real.pi * ((3 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) = Real.pi / 6 by norm_num; ring,
        Real.sin_pi_div_two, Real.sin_pi_div_six]
      norm_num
    rw [← sum_subset (show ({3, 9} : Finset ℕ) ⊆ range (18 / 2 + 1) by decide) fun j hj hj' => by
      rw [h0 j (mem_sdiff.2 ⟨hj, hj'⟩)]; simp]
    rw [sum_pair (by norm_num), show ((9 : ℕ) : ℤ) = 9 from rfl, show ((3 : ℕ) : ℤ) = 3 from rfl,
      e9]
    have h39' : (defect 18 B a b 3 : ℝ) + 2 * defect 18 B a b 9 = 0 := by exact_mod_cast h39
    linear_combination sn 18 3 * h39'

end SharedLemmas.SlTwo

namespace AffineSl2

/-- **Type E.** At the levels `10`, `16` and `28` the exceptional matrices are modular invariants,
and none of them is the identity or the matrix of type D of its level. -/
theorem isModularInvariant_exceptional_switched :
    (IsModularInvariant 10 exceptionalE6 ∧ exceptionalE6 ≠ 1 ∧
        exceptionalE6 ≠ dSeriesMatrix 10) ∧
      (IsModularInvariant 16 exceptionalE7 ∧ exceptionalE7 ≠ 1 ∧
        exceptionalE7 ≠ dSeriesMatrix 16) ∧
      IsModularInvariant 28 exceptionalE8 ∧ exceptionalE8 ≠ 1 ∧
        exceptionalE8 ≠ dSeriesMatrix 28 := by
  refine ⟨⟨SharedLemmas.SlTwo.isModularInvariant_exceptionalE6, fun h => ?_, fun h => ?_⟩,
    ⟨SharedLemmas.SlTwo.isModularInvariant_exceptionalE7, fun h => ?_, fun h => ?_⟩,
    SharedLemmas.SlTwo.isModularInvariant_exceptionalE8, fun h => ?_, fun h => ?_⟩
  · simpa [exceptionalE6, vecMulVec_apply, labelVector] using congrFun (congrFun h 0) 6
  · simpa [exceptionalE6, vecMulVec_apply, labelVector, dSeriesMatrix] using
      congrFun (congrFun h 0) 6
  · simpa [exceptionalE7, vecMulVec_apply, labelVector] using congrFun (congrFun h 2) 8
  · simpa [exceptionalE7, vecMulVec_apply, labelVector, dSeriesMatrix] using
      congrFun (congrFun h 2) 8
  · simpa [exceptionalE8, vecMulVec_apply, labelVector] using congrFun (congrFun h 0) 10
  · simpa [exceptionalE8, vecMulVec_apply, labelVector, dSeriesMatrix] using
      congrFun (congrFun h 0) 10

end AffineSl2
