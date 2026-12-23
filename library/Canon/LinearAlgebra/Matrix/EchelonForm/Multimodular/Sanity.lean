import Canon.LinearAlgebra.Matrix.EchelonForm.Multimodular

open Matrix Polynomial

namespace Matrix.MultimodularSanity

/-- The rank-one matrix `!![1, 2; 2, 4]` over `ℚ`. -/
def rankOne : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 4]

/-- The invertible matrix `!![1, 0; -2, 1]` clearing the second row of `rankOne`. -/
def clearRow : GL (Fin 2) ℚ :=
  ⟨!![1, 0; -2, 1], !![1, 0; 2, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

/-- Column `0` of `!![1, 2; 2, 4]` is a pivot column. -/
theorem isPivotColumn_rankOne_zero : rankOne.IsPivotColumn 0 := by
  have hP : (clearRow : Matrix (Fin 2) (Fin 2) ℚ) * rankOne = !![1, 2; 0, 0] := by
    norm_num [clearRow, rankOne]
  refine ⟨clearRow, ?_, 0, ?_⟩ <;> rw [hP]
  · refine ⟨fun i₁ i₂ hlt j₂ _ => ?_, fun i c h => ?_, fun i₁ i₂ c hlt h => ?_⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        first | exact absurd hlt (by decide) | decide
    · fin_cases i <;> fin_cases c <;>
        first | decide | exact (h.2 (by decide)).elim | exact absurd (h.1 0 (by decide)) (by decide)
    · fin_cases i₁ <;> fin_cases i₂ <;> fin_cases c <;>
        first | exact absurd hlt (by decide) | exact (h.2 (by decide)).elim
  · decide

/-- Column `1` of `!![1, 2; 2, 4]` is not a pivot column, though it has nonzero entries. -/
theorem not_isPivotColumn_rankOne_one : ¬ rankOne.IsPivotColumn 1 := by
  rintro ⟨P, -, i, h0, h1⟩
  have h := h0 0 (by decide)
  simp [rankOne, mul_apply, Fin.sum_univ_two] at h h1
  exact h1 (by linear_combination 2 * h)

/-- The zero matrix has no pivot column. -/
theorem not_isPivotColumn_zero (c : Fin 3) : ¬ (0 : Matrix (Fin 2) (Fin 3) ℚ).IsPivotColumn c := by
  rintro ⟨P, -, i, -, h⟩
  simp at h

/-- The pivot lists compared in step (5), `pivotSequence` through `Fin.val`: `[0, 2]` for
`!![1, 2, 0; 0, 0, 1]` and `[1]` for `!![0, 1, 5; 0, 0, 0]`. -/
theorem pivotSequence_examples :
    (!![1, 2, 0; 0, 0, 1] : Matrix (Fin 2) (Fin 3) ℚ).pivotSequence.map Fin.val = [0, 2] ∧
      (!![0, 1, 5; 0, 0, 0] : Matrix (Fin 2) (Fin 3) ℚ).pivotSequence.map Fin.val = [1] := by
  decide +kernel

/-- The reduced echelon form `!![1, 2, 0; 0, 0, 1]`. -/
def echelonExample : Matrix (Fin 2) (Fin 3) ℚ := !![1, 2, 0; 0, 0, 1]

/-- Its pivot map: row `0` has its pivot in column `0`, row `1` in column `2`. -/
def echelonPivots : Fin 2 → WithTop (Fin 3) :=
  ![((0 : Fin 3) : WithTop (Fin 3)), ((2 : Fin 3) : WithTop (Fin 3))]

/-- The kernel vector of `!![1, 2, 0; 0, 0, 1]` for the nonpivot column `1` is `(-2, 1, 0)`. -/
theorem echelonKernelVector_example :
    echelonExample.echelonKernelVector echelonPivots 1 = ![-2, 1, 0] := by
  decide +kernel

/-- That vector lies in the kernel of `!![1, 2, 0; 0, 0, 1]`. -/
theorem mulVec_echelonKernelVector_example :
    echelonExample *ᵥ echelonExample.echelonKernelVector echelonPivots 1 = 0 := by
  decide +kernel

/-- Degenerate case: for the zero matrix (all rows zero, pivot map `⊤`) the kernel vector for
column `1` is the unit vector `e₁`, as zero rows contribute nothing. -/
theorem echelonKernelVector_zero :
    (0 : Matrix (Fin 2) (Fin 3) ℚ).echelonKernelVector (fun _ => ⊤) 1 = ![0, 1, 0] := by
  decide +kernel

/-- `W₁ = span (1, 0)`. -/
def spanA : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]

/-- `W₂ = span (2, 0)`. -/
def spanB : Matrix (Fin 2) (Fin 1) ℚ := !![2; 0]

/-- `(2, -1)` is in the kernel of `[A₁ | A₂]`. -/
theorem mem_ker_example :
    (Sum.elim ![2] ![-1] : Fin 1 ⊕ Fin 1 → ℚ) ∈ LinearMap.ker (fromCols spanA spanB).mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  decide +kernel

/-- The kernel vector `(2, -1)` of `[(1, 0) | (2, 0)]` gives `(2, 0) ∈ W₁ ∩ W₂`. -/
theorem kernelToIntersection_example :
    (kernelToIntersection spanA spanB ⟨_, mem_ker_example⟩ : Fin 2 → ℚ) = ![2, 0] := by
  decide +kernel

/-- If `A₁` and `A₂` have independent columns, the map `ker [A₁ | A₂] → W₁ ∩ W₂` is injective. -/
theorem kernelToIntersection_injective {m n₁ n₂ K : Type*} [Field K] [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m n₁ K) (A₂ : Matrix m n₂ K) (h₁ : LinearMap.ker A₁.mulVecLin = ⊥)
    (h₂ : LinearMap.ker A₂.mulVecLin = ⊥) : Function.Injective (kernelToIntersection A₁ A₂) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨b, hb⟩ hb0
  have e₁ : b ∘ Sum.inl = 0 := LinearMap.ker_eq_bot'.1 h₁ _ (congrArg Subtype.val hb0)
  rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec, e₁, mulVec_zero, zero_add] at hb
  have e₂ : b ∘ Sum.inr = 0 := LinearMap.ker_eq_bot'.1 h₂ _ hb
  ext (i | i)
  · exact congrFun e₁ i
  · exact congrFun e₂ i

/-- Degenerate case: if `A₁` has no columns, then `W₁ = 0` and the map
`ker [A₁ | A₂] → W₁ ∩ W₂` is zero. -/
theorem kernelToIntersection_fin_zero {m n₂ K : Type*} [Field K] [Fintype n₂]
    (A₁ : Matrix m (Fin 0) K) (A₂ : Matrix m n₂ K) : kernelToIntersection A₁ A₂ = 0 := by
  ext b i
  simp [kernelToIntersection, mulVec, dotProduct]

/-- The source's example: `5/7 ≡ 2/11 (mod 41)`, as `5/7 - 2/11 = 41/77`. -/
theorem modEq_five_sevenths : Rat.ModEq 41 (5 / 7) (2 / 11) := by
  unfold Rat.ModEq; decide +kernel

/-- `1/2 ≡ 2 (mod 3)`: the numerator of the difference, not the difference of numerators. -/
theorem modEq_half_two : Rat.ModEq 3 (1 / 2) 2 := by
  unfold Rat.ModEq; decide +kernel

/-- `1/41` is not congruent to itself mod `41`: it is not `41`-integral. -/
theorem not_modEq_self : ¬ Rat.ModEq 41 (1 / 41) (1 / 41) := by
  unfold Rat.ModEq; decide +kernel

/-- `H(!![5/7, -12/11]) = 12`: absolute values of numerators count. -/
theorem height_example : (!![5 / 7, -12 / 11] : Matrix (Fin 1) (Fin 2) ℚ).height = 12 := by
  decide +kernel

/-- `H(!![1/3]) = 3`: denominators count. -/
theorem height_third : (!![1 / 3] : Matrix (Fin 1) (Fin 1) ℚ).height = 3 := by
  decide +kernel

/-- The zero `2 × 2` matrix has height `1` (entries `0/1`); a matrix with no entries has
height `0`. -/
theorem height_zero : (0 : Matrix (Fin 2) (Fin 2) ℚ).height = 1 ∧
    (0 : Matrix (Fin 0) (Fin 3) ℚ).height = 0 := by
  decide +kernel

/-- The source's comparisons `[1,2] < [1,2,3]` and `[1,2,7] < [1,2,5]`, and not
`[1,2,5] < [1,2,7]`. -/
theorem pivotLT_examples : [1, 2].PivotLT [1, 2, 3] ∧ [1, 2, 7].PivotLT [1, 2, 5] ∧
    ¬ [1, 2, 5].PivotLT [1, 2, 7] ∧ ¬ [1, 2, 3].PivotLT [4, 5] := by
  decide

/-- Among `[1,2,7]`, `[1,2,5]`, `[1,2]` the optimal pivot list is `[1,2,5]`, not `[1,2,7]`; a list
not yet encountered is not optimal. -/
theorem isOptimalPivotList_example :
    List.IsOptimalPivotList [[1, 2, 7], [1, 2, 5], [1, 2]] [1, 2, 5] ∧
      ¬ List.IsOptimalPivotList [[1, 2, 7], [1, 2, 5], [1, 2]] [1, 2, 7] ∧
      ¬ List.IsOptimalPivotList [[1, 2]] [1, 2, 3] := by
  unfold List.IsOptimalPivotList; decide

/-- Degenerate case: the empty pivot list (of the zero matrix) is below `[0]` and not above it,
and before any prime is seen no list is optimal. -/
theorem pivotLT_isOptimalPivotList_nil : ([] : List ℕ).PivotLT [0] ∧ ¬ [0].PivotLT [] ∧
    ∀ l, ¬ List.IsOptimalPivotList [] l := by
  refine ⟨by decide, by decide, fun l => ?_⟩
  unfold List.IsOptimalPivotList; simp

/-- Modulo `11`: `6` reconstructs to `1/2`, `5` to `-1/2`, and `3` to nothing (`|n|, d ≤ 2`);
modulo `25`, `11` reconstructs to `-3/2` (the loop stops once `|V₂| ≤ 3`). -/
theorem reconstruct_mod_eleven : Rat.reconstruct 6 11 = some (1 / 2) ∧
    Rat.reconstruct 5 11 = some (-1 / 2) ∧ Rat.reconstruct 3 11 = none ∧
    Rat.reconstruct 11 25 = some (-3 / 2) := by
  decide +kernel

/-- Entrywise reconstruction mod `11` of `(6, 5)` is `(1/2, -1/2)`; of `(6, 3)` it fails. -/
theorem reconstructPi_mod_eleven : Rat.reconstructPi ![6, 5] 11 = some ![1 / 2, -1 / 2] ∧
    Rat.reconstructPi ![6, 3] 11 = none := by
  decide +kernel

/-- Degenerate cases: step (2)'s trivial residues `a ≡ 0, 1 (mod m)` (after reduction, so also
`22` and `12`, `-10` mod `11`), and the empty vector, which reconstructs to the empty vector. -/
theorem reconstruct_trivial : Rat.reconstruct 0 11 = some 0 ∧ Rat.reconstruct 22 11 = some 0 ∧
    Rat.reconstruct 12 11 = some 1 ∧ Rat.reconstruct (-10) 11 = some 1 ∧
    Rat.reconstructPi (![] : Fin 0 → ℤ) 11 = some ![] := by
  decide +kernel

/-- For one-row matrices, scale the row by the inverse of its first entry. -/
def scaleRow (p : ℕ) (B : Matrix (Fin 1) (Fin 2) (ZMod p)) : Matrix (Fin 1) (Fin 2) (ZMod p) :=
  (B 0 0)⁻¹ • B

/-- `!![2, 1]` has echelon form `!![1, 1/2]`, recovered from the primes `11, 13`. -/
theorem multimodularRREF_half :
    multimodularRREF scaleRow !![2, 1] [11, 13] (by decide) = some !![1, 1 / 2] := by
  decide +kernel

/-- `!![1, 3]` (already reduced) is recovered from `5, 7` with the identity oracle. -/
theorem multimodularRREF_one_three :
    multimodularRREF (fun _ B => B) !![1, 3] [5, 7] (by decide) = some !![1, 3] := by
  decide +kernel

/-- With the prime `2` alone the height bound `1 · 1 · 2 < 2` fails, so more primes are asked
for. -/
theorem multimodularRREF_too_few_primes :
    multimodularRREF (fun _ B => B) !![(1 : ℚ), 1] [2] (by decide) = none := by
  decide +kernel

/-- Step (5) discards a bad prime: mod `2`, `!![2, 1]` becomes `!![0, 1]` and `scaleRow` returns
the zero row, whose pivot list `[]` is smaller than `[0]` from `11` and `13`; keeping `2` would
reconstruct modulo `286` and miss `!![1, 1/2]`. -/
theorem multimodularRREF_bad_prime :
    multimodularRREF scaleRow !![2, 1] [2, 11, 13] (by decide) = some !![1, 1 / 2] := by
  decide +kernel

/-- Degenerate case: with no primes the modulus is the empty product `1`, the step-(8) bound
`H(den(E) E) · H(A) · n < 1` fails, and more primes are asked for. -/
theorem multimodularRREF_nil :
    multimodularRREF (fun _ B => B) !![(1 : ℚ), 3] [] (by decide) = none := by
  decide +kernel

/-- `5` is prime. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `2` is a primitive fourth root of unity in `𝔽₅`. -/
theorem two_mem_primitiveRoots : (2 : ZMod 5) ∈ primitiveRoots 4 (ZMod 5) :=
  (mem_primitiveRoots (by norm_num)).2 <| IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide)
    fun l h0 h4 => by interval_cases l <;> decide

/-- `Ψ(X)` has coordinate `2` at the primitive root `2` of `𝔽₅` (evaluation at `ζ`, not
`ζ⁻¹ = 3`). -/
theorem cyclotomicEvalAtRoots_root :
    AdjoinRoot.cyclotomicEvalAtRoots 5 4 (AdjoinRoot.root _) ⟨2, two_mem_primitiveRoots⟩ = 2 := by
  simp only [AdjoinRoot.cyclotomicEvalAtRoots, RingHom.pi_apply]
  exact AdjoinRoot.lift_root _

/-- `Ψ(X²) = (-1, …, -1)` for `p = 5`, `n = 4`: every primitive fourth root squares to `-1`. -/
theorem cyclotomicEvalAtRoots_root_sq (ζ : primitiveRoots 4 (ZMod 5)) :
    AdjoinRoot.cyclotomicEvalAtRoots 5 4 (AdjoinRoot.root _ ^ 2) ζ = -1 := by
  have hζ := (mem_primitiveRoots (by norm_num : 0 < 4)).1 ζ.2
  have h4 := hζ.pow_eq_one
  have h2 := hζ.pow_ne_one_of_pos_of_lt (by norm_num : 2 ≠ 0) (by norm_num)
  simp only [AdjoinRoot.cyclotomicEvalAtRoots, map_pow, RingHom.pi_apply]
  rw [AdjoinRoot.lift_root]
  revert h4 h2
  generalize ζ.1 = x
  revert x
  decide

/-- `3` is prime. -/
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `13` is prime. -/
instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- For `p = 3`, which does not split in `ℚ(i)`, `Ψ` is not injective: `𝔽₃` has no primitive
fourth root, so the codomain is the zero ring while `𝔽₃[X]/Φ₄ = 𝔽₉` is not. -/
theorem not_injective_cyclotomicEvalAtRoots_three :
    ¬ Function.Injective (AdjoinRoot.cyclotomicEvalAtRoots 3 4) := by
  intro h
  have : Nontrivial (AdjoinRoot (cyclotomic 4 (ZMod 3))) :=
    AdjoinRoot.nontrivial _ (by rw [degree_cyclotomic]; decide)
  refine zero_ne_one (h (funext fun ζ => ?_))
  have hζ := (mem_primitiveRoots (by norm_num : 0 < 4)).1 ζ.2
  have h4 := hζ.pow_eq_one
  have h2 := hζ.pow_ne_one_of_pos_of_lt (by norm_num : 2 ≠ 0) (by norm_num)
  exact absurd h4 (by revert h2; generalize ζ.1 = x; revert x; decide)

/-- `Ψ⁻¹` for `p = 5`, `n = 4` sends the tuple of the primitive roots themselves to `X`. -/
theorem cyclotomicEvalAtRootsEquiv_symm_root :
    (AdjoinRoot.cyclotomicEvalAtRootsEquiv 5 4 (by decide)).symm (fun ζ => ζ.1) =
      AdjoinRoot.root _ := by
  rw [RingEquiv.symm_apply_eq]
  funext ζ
  simp [AdjoinRoot.cyclotomicEvalAtRootsEquiv, AdjoinRoot.cyclotomicEvalAtRoots]

/-- Reduction mod `5` of `7 + ζ₄ ∈ ℤ[i]` is `2 + X ∈ 𝔽₅[X]/Φ₄`. -/
theorem cyclotomicReduce_example :
    AdjoinRoot.cyclotomicReduce 5 4 (AdjoinRoot.of _ 7 + AdjoinRoot.root _) =
      AdjoinRoot.of _ 2 + AdjoinRoot.root _ := by
  simp only [AdjoinRoot.cyclotomicReduce, map_add, AdjoinRoot.map_of, AdjoinRoot.map_root]
  congr 1

/-- With the identity as echelon oracle, the per-prime step returns `A mod p`: `Ψ⁻¹ ∘ Ψ = id`. -/
theorem cyclotomicRREFModP_id {r c n : ℕ} [NeZero n]
    (A : Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n ℤ))) (p : ℕ) [Fact p.Prime]
    (h : p ≡ 1 [MOD n]) :
    A.cyclotomicRREFModP (fun _ B => B) p h = A.map (AdjoinRoot.cyclotomicReduce p n) := by
  ext i j
  simp only [cyclotomicRREFModP, cyclotomicRREFAtRoot, of_apply, map_apply]
  rw [RingEquiv.symm_apply_eq]
  rfl

/-- The row `!![2, ζ₄]` over `ℤ[ζ₄] = ℤ[i]`. -/
noncomputable def zetaRow : Matrix (Fin 1) (Fin 2) (AdjoinRoot (cyclotomic 4 ℤ)) :=
  !![AdjoinRoot.of _ 2, AdjoinRoot.root _]

/-- Modulo every split prime `p ≡ 1 (mod 4)`, the two per-coordinate echelon forms of `!![2, ζ]`
reassemble under `Ψ⁻¹` to `!![1, ζ/2]`. -/
theorem cyclotomicRREFModP_zetaRow (p : ℕ) [Fact p.Prime] (h : p ≡ 1 [MOD 4]) :
    zetaRow.cyclotomicRREFModP scaleRow p h =
      !![1, AdjoinRoot.of _ (2 : ZMod p)⁻¹ * AdjoinRoot.root _] := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0))
    subst this; exact absurd h (by decide)
  ext i j
  fin_cases i; fin_cases j <;>
  · simp only [cyclotomicRREFModP, cyclotomicRREFAtRoot, of_apply]
    rw [RingEquiv.symm_apply_eq]
    funext ζ
    simp [AdjoinRoot.cyclotomicEvalAtRootsEquiv, AdjoinRoot.cyclotomicEvalAtRoots, scaleRow,
      zetaRow, AdjoinRoot.cyclotomicReduce, map_ofNat, h2]

/-- CRT recognition: a `z < ∏ l` congruent to `a i` mod each `i ∈ l` is the CRT value. -/
theorem chineseRemainderOfList_eq {a : ℕ → ℕ} {l : List ℕ} (co : l.Pairwise Nat.Coprime) (z : ℕ)
    (hz : ∀ i ∈ l, z ≡ a i [MOD i]) (hlt : z < l.prod) (h0 : ∀ i ∈ l, i ≠ 0) :
    (Nat.chineseRemainderOfList a id l co : ℕ) = z := by
  have h1 := Nat.chineseRemainderOfList_modEq_unique a id l co hz
  have h2 := Nat.chineseRemainderOfList_lt_prod a id l co h0
  rw [List.map_id] at h1 h2
  exact (h1.eq_of_lt_of_lt hlt h2).symm

example : Nat.totient 4 = 2 := by decide

/-- The entries of the per-prime echelon form of `!![2, ζ]` in the basis `1, ζ`: `1` and
`2⁻¹ X`. -/
theorem modByMonic_zetaRow (p : ℕ) [Fact p.Prime] (h : p ≡ 1 [MOD 4]) :
    AdjoinRoot.modByMonicHom (cyclotomic.monic 4 (ZMod p))
        (zetaRow.cyclotomicRREFModP scaleRow p h 0 0) = 1 ∧
      AdjoinRoot.modByMonicHom (cyclotomic.monic 4 (ZMod p))
        (zetaRow.cyclotomicRREFModP scaleRow p h 0 1) = C (2 : ZMod p)⁻¹ * X := by
  have hdeg : degree (cyclotomic 4 (ZMod p)) = 2 := by
    rw [degree_cyclotomic]; decide
  have h0 : (1 : AdjoinRoot (cyclotomic 4 (ZMod p))) = AdjoinRoot.mk _ 1 := (map_one _).symm
  have h1 : AdjoinRoot.of (cyclotomic 4 (ZMod p)) (2 : ZMod p)⁻¹ * AdjoinRoot.root _ =
      AdjoinRoot.mk _ (C (2 : ZMod p)⁻¹ * X) := by simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [cyclotomicRREFModP_zetaRow]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, h0, h1,
    AdjoinRoot.modByMonicHom_mk]
  exact ⟨(modByMonic_eq_self_iff (cyclotomic.monic 4 (ZMod p))).2
      (by rw [hdeg, degree_one]; decide),
    (modByMonic_eq_self_iff (cyclotomic.monic 4 (ZMod p))).2
      (degree_C_mul_X_le _ |>.trans_lt (by rw [hdeg]; decide))⟩

/-- A matrix with one row whose first entry is not `0` has the pivot list `[0]`. -/
theorem pivotSequence_row {R : Type*} [Zero R] [DecidableEq R] {c : ℕ}
    (B : Matrix (Fin 1) (Fin (c + 1)) R) (h : B 0 0 ≠ 0) :
    B.pivotSequence.map Fin.val = [0] := by
  have h1 : (Fin.find? fun j => decide (B 0 j ≠ 0)) = some 0 :=
    Fin.find?_eq_some_iff.2 ⟨by simpa using h, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  simp only [pivotSequence, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.filterMap_cons, List.filterMap_nil, h1]
  rfl

/-- The only pivot list of `!![2, ζ]` modulo a split prime is `[0]`. -/
theorem eq_of_mem_cyclotomicPivotLists_zetaRow {p : ℕ} {l : List ℕ}
    (h : l ∈ zetaRow.cyclotomicPivotLists scaleRow p) : l = [0] := by
  obtain ⟨hp, ζ, h4, rfl⟩ := h
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0))
    subst this; exact absurd h4 (by decide)
  refine pivotSequence_row _ ?_
  simp [cyclotomicRREFAtRoot, AdjoinRoot.cyclotomicEvalAtRoots, scaleRow, zetaRow,
    AdjoinRoot.cyclotomicReduce, map_ofNat, h2]

/-- The matrix of coefficients of `!![2, ζ₄]` has height `2`. -/
theorem height_cyclotomicCoeff_zetaRow : zetaRow.cyclotomicCoeff.height = 2 := by
  have hdeg : degree (cyclotomic 4 ℤ) = 2 := by
    rw [degree_cyclotomic]; decide
  have h0 : AdjoinRoot.modByMonicHom (cyclotomic.monic 4 ℤ) (zetaRow 0 0) = C 2 := by
    change AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk _ (C 2)) = _
    rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff (cyclotomic.monic 4 ℤ), hdeg]
    exact degree_C_le.trans_lt (by decide)
  have h1 : AdjoinRoot.modByMonicHom (cyclotomic.monic 4 ℤ) (zetaRow 0 1) = X := by
    change AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk _ X) = _
    rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff (cyclotomic.monic 4 ℤ), hdeg, degree_X]
    decide
  have h : zetaRow.cyclotomicCoeff = of fun _ x => if (x.1 : ℕ) = 0 then
      if (x.2 : ℕ) = 0 then 2 else 0 else if (x.2 : ℕ) = 1 then 1 else 0 := by
    ext i ⟨j, k⟩
    fin_cases i
    fin_cases j
    · simp only [cyclotomicCoeff, of_apply, Fin.zero_eta, h0, coeff_C]
      simp
    · simp [cyclotomicCoeff, h1, coeff_X, eq_comm]
  rw [h]
  decide +kernel

/-- The cyclotomic algorithm on `!![2, ζ₄]` with the primes `3, 5, 13`: `3` does not split and is
dropped, and CRT over `5, 13` with coefficientwise reconstruction modulo `65` (`33 ↦ 1/2`) gives
`!![1, ζ/2]` over `ℚ(ζ₄)`. The bound is `2 · 2 · 2 · 2² = 32 < 65`. -/
theorem cyclotomicMultimodularRREF_zetaRow :
    zetaRow.cyclotomicMultimodularRREF scaleRow [3, 5, 13] (by decide) =
      some !![1, AdjoinRoot.of _ (1 / 2 : ℚ) * AdjoinRoot.root _] := by
  classical
  have hgood : ([3, 5, 13] : List ℕ).filter (fun p => (p.Prime ∧ p ≡ 1 [MOD 4]) ∧
      ∀ l ∈ zetaRow.cyclotomicPivotLists scaleRow p, ∀ q ∈ [3, 5, 13],
        ∀ l' ∈ zetaRow.cyclotomicPivotLists scaleRow q, ¬ l.PivotLT l') = [5, 13] := by
    rw [List.filter_congr (q := fun p => p.Prime ∧ p ≡ 1 [MOD 4]) fun p _ => ?_]
    · decide
    · rw [decide_eq_decide]
      refine and_iff_left fun l hl q _ l' hl' => ?_
      rw [eq_of_mem_cyclotomicPivotLists_zetaRow hl, eq_of_mem_cyclotomicPivotLists_zetaRow hl']
      decide
  let L : Fin 1 × Fin 2 × Fin (Nat.totient 4) → ℕ := fun x =>
    if (x.2.1 : ℕ) = 1 ∧ (x.2.2 : ℕ) = 1 then 33 else if (x.2.2 : ℕ) = (x.2.1 : ℕ) then 1 else 0
  let V : Fin 1 × Fin 2 × Fin (Nat.totient 4) → ℚ := fun x =>
    if (x.2.1 : ℕ) = 1 ∧ (x.2.2 : ℕ) = 1 then 1 / 2 else if (x.2.2 : ℕ) = (x.2.1 : ℕ) then 1 else 0
  have hV : Rat.reconstructPi (fun x => (L x : ℤ)) 65 = some V := by decide +kernel
  let E : Matrix (Fin 1) (Fin 2 × Fin (Nat.totient 4)) ℚ := of fun i x => V (i, x)
  have hE : ((E.den : ℚ) • E).height = 2 := by decide +kernel
  unfold cyclotomicMultimodularRREF
  dsimp only
  rw [show Rat.reconstructPi _ _ = Rat.reconstructPi (fun x => (L x : ℤ)) 65 from ?_, hV]
  · have ht : Nat.totient 4 = 2 := by decide
    rw [Option.bind_some, if_pos]
    · congr 1
      ext i j
      fin_cases i; fin_cases j
      · rw [of_apply]
        change AdjoinRoot.mk _ (∑ k : Fin (Nat.totient 4), monomial (k : ℕ)
          (if (0 : ℕ) = 1 ∧ (k : ℕ) = 1 then (1 / 2 : ℚ) else if (k : ℕ) = 0 then 1 else 0)) = _
        rw [Fin.sum_univ_eq_sum_range (fun k => monomial k
          (if (0 : ℕ) = 1 ∧ k = 1 then (1 / 2 : ℚ) else if k = 0 then 1 else 0)), ht]
        simp [Finset.sum_range_succ]
      · rw [of_apply]
        change AdjoinRoot.mk _ (∑ k : Fin (Nat.totient 4), monomial (k : ℕ)
          (if (1 : ℕ) = 1 ∧ (k : ℕ) = 1 then (1 / 2 : ℚ) else if (k : ℕ) = 1 then 1 else 0)) = _
        rw [Fin.sum_univ_eq_sum_range (fun k => monomial k
          (if (1 : ℕ) = 1 ∧ k = 1 then (1 / 2 : ℚ) else if k = 1 then 1 else 0)), ht]
        simp [Finset.sum_range_succ, ← C_mul_X_eq_monomial, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    · rw [hgood, height_cyclotomicCoeff_zetaRow]
      change ((E.den : ℚ) • E).height * 2 * _ < _
      rw [hE]
      decide
  · congr 1
    · funext x
      congr 1
      refine chineseRemainderOfList_eq _ _ (fun i hi => ?_) ?_ ?_
      · rw [hgood] at hi
        obtain ⟨i0, j, k, hk⟩ := x
        have hk2 : k < 2 := hk.trans_eq (by decide)
        fin_cases i0
        rcases List.mem_pair.1 hi with rfl | rfl
        · have h5 : Nat.Prime 5 ∧ 5 ≡ 1 [MOD 4] := ⟨Nat.prime_five, by decide⟩
          rw [dif_pos h5]
          fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, (modByMonic_zetaRow 5 h5.2).1,
            (modByMonic_zetaRow 5 h5.2).2] <;> interval_cases k <;>
            simp [L, coeff_one, coeff_X] <;> decide +kernel
        · have h13 : Nat.Prime 13 ∧ 13 ≡ 1 [MOD 4] := ⟨by decide, by decide⟩
          rw [dif_pos h13]
          fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, (modByMonic_zetaRow 13 h13.2).1,
            (modByMonic_zetaRow 13 h13.2).2] <;> interval_cases k <;>
            simp [L, coeff_one, coeff_X] <;> decide +kernel
      · rw [hgood]
        obtain ⟨i0, j, k, hk⟩ := x
        have hk2 : k < 2 := hk.trans_eq (by decide)
        fin_cases i0; fin_cases j <;> interval_cases k <;> simp [L]
      · rw [hgood]; decide
    · rw [hgood]; decide

/-- The height bounds the numerators and the denominators of the entries. -/
theorem le_height {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℚ) (i : m) (j : n) :
    max (A i j).num.natAbs (A i j).den ≤ A.height :=
  Finset.le_sup (f := fun ij : m × n => max (A ij.1 ij.2).num.natAbs (A ij.1 ij.2).den)
    (Finset.mem_univ (i, j))

/-- A bad prime is not trusted: `!![2]` over `ℤ[ζ_1] = ℤ` has the echelon form `!![1]` but vanishes
modulo `2`. With the prime `2` alone the bound `1 · 2 · 1 · 1² < 2` fails, and the algorithm asks
for more primes. -/
theorem cyclotomicMultimodularRREF_two
    (ech : (p : ℕ) → Matrix (Fin 1) (Fin 1) (ZMod p) → Matrix (Fin 1) (Fin 1) (ZMod p)) :
    (!![2] : Matrix (Fin 1) (Fin 1) (AdjoinRoot (cyclotomic 1 ℤ))).cyclotomicMultimodularRREF ech
      [2] (by decide) = none := by
  classical
  have h0 : AdjoinRoot.modByMonicHom (cyclotomic.monic 1 ℤ) 2 = C 2 := by
    change AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk _ (C 2)) = _
    rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff (cyclotomic.monic 1 ℤ),
      degree_cyclotomic]
    exact degree_C_le.trans_lt (by decide)
  have hA : 2 ≤ (!![2] :
      Matrix (Fin 1) (Fin 1) (AdjoinRoot (cyclotomic 1 ℤ))).cyclotomicCoeff.height := by
    refine le_trans ?_ (le_height _ 0 (0, ⟨0, by decide⟩))
    have h1 : (!![2] : Matrix (Fin 1) (Fin 1) (AdjoinRoot (cyclotomic 1 ℤ))).cyclotomicCoeff 0
        (0, ⟨0, by decide⟩) = 2 := by
      simp only [cyclotomicCoeff, of_apply, cons_val', cons_val_fin_one, h0, coeff_C]
      simp
    rw [h1]
    decide
  unfold cyclotomicMultimodularRREF
  refine Option.bind_eq_none_iff.2 fun E _ => if_neg (not_lt.2 ?_)
  have h2 : ∀ P : ℕ → Bool, ([2].filter P).prod ≤ 2 := fun P => by
    rw [List.filter_cons]
    split_ifs <;> simp
  refine (h2 _).trans (hA.trans ?_)
  rw [mul_right_comm]
  refine Nat.le_mul_of_pos_left _ (Nat.mul_pos ?_ (by decide))
  exact (Rat.den_pos _).trans_le ((le_max_right _ _).trans (le_height _ 0 (0, ⟨0, by decide⟩)))

/-- The `1 × 2` integer matrix `!![2, 3]`, with kernel spanned by `(3, -2)`. -/
def dixonMatrix : Matrix (Fin 1) (Fin 2) ℤ := !![2, 3]

/-- A solver mod `5` for `!![2, 3]`: `y = (3b mod 5, 0)`, as `2 · 3 ≡ 1 (mod 5)`. -/
def dixonSolve (b : Fin 1 → ℤ) : Fin 2 → ℤ := ![3 * b 0 % 5, 0]

/-- From `y₀ = (1, 1)` (`2 + 3 ≡ 0 mod 5`) one lifting step gives `x₁ = (11, 1)` mod `25`,
which reconstructs to the kernel vector `(-3/2, 1)`. -/
theorem dixonKernelVector_example :
    dixonMatrix.dixonKernelVector 5 dixonSolve ![1, 1] 1 = some ![-3 / 2, 1] := by
  decide +kernel

/-- Degenerate case `k = 0`: no lifting step, so `x₀ = y₀ = (1, 1)` and `b₁ = -(A y₀)/5 = -1`.
Reconstruction modulo `p = 5` returns `(1, 1)`, which is below the threshold and not a kernel
vector. -/
theorem dixon_zero :
    dixonMatrix.dixonLift 5 dixonSolve ![1, 1] 0 = (![1, 1], ![-1], ![1, 1]) ∧
      dixonMatrix.dixonKernelVector 5 dixonSolve ![1, 1] 0 = some ![1, 1] := by
  decide +kernel

/-- The source's check: if `A y₀ ≡ 0 (mod p)` and the solver is right mod `p`, then
`A x₁ = A (y₀ + p y₁) ≡ 0 (mod p²)`. -/
theorem dixonLift_one_dvd {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (p : ℕ) (hp : 0 < p)
    (solve : (m → ℤ) → n → ℤ) (y₀ : n → ℤ) (h₀ : ∀ i, (p : ℤ) ∣ (A *ᵥ y₀) i)
    (hs : ∀ b i, (p : ℤ) ∣ (A *ᵥ solve b) i - b i) (i : m) :
    (p : ℤ) ^ 2 ∣ (A *ᵥ (A.dixonLift p solve y₀ 1).2.2) i := by
  show (p : ℤ) ^ 2 ∣ (A *ᵥ (y₀ + (p : ℤ) ^ 1 • solve fun i => -(A *ᵥ y₀) i / p)) i
  obtain ⟨c, hc⟩ := h₀ i
  obtain ⟨d, hd⟩ := hs (fun i => -(A *ᵥ y₀) i / p) i
  have hb : -(A *ᵥ y₀) i / (p : ℤ) = -c := by
    rw [hc, ← mul_neg, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')]
  simp only [hb] at hd
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨d, by linear_combination hc + (p : ℤ) * hd⟩

end Matrix.MultimodularSanity
