/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Cubic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Cover
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The potential on the graph closures of the generators

The potential `Tr (X * a * Y * a')`, `Y` strictly upper triangular and `a'` inverse to `a`,
vanishes where `a' * X * a` has nothing below the diagonal. This holds on the graph closure of a
crossing, which is moreover stable under both Borel groups (`crossing_conj`), and on those of two
adjacent crossings in either order. So the potential lies in the ideals of these equations
(`trace_mem_of_crossing`, `trace_mem_of_twoCrossings`, `trace_mem_of_twoCrossings'`), as the
extension of their Koszul complexes to matrix factorisations needs.
-/

namespace OblomkovRozansky

open Matrix

variable {A : Type*} [CommRing A] {n : Type*} [Fintype n] [LinearOrder n]

/-- The potential vanishes if the conjugate of `X` has nothing below the diagonal. -/
theorem trace_eq_zero_of_upper {X a a' Y : Matrix n n A} (hY : ∀ k l, l ≤ k → Y k l = 0)
    (hZ : ∀ k l, l < k → (a' * X * a) k l = 0) : (X * a * Y * a').trace = 0 := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rcases le_or_gt k l with h | h
  · simp [hY l k h]
  · simp [hZ k l h]

/-- Between upper triangular matrices an entry of `M` with zeros below and to the left of it is
multiplied by the diagonal entries. -/
theorem sandwich_apply {i : n} {M b c : Matrix n n A}
    (hM : ∀ k l, i ≤ k → l ≤ i → ¬(k = i ∧ l = i) → M k l = 0)
    (hb : ∀ k l, l < k → b k l = 0) (hc : ∀ k l, l < k → c k l = 0) :
    (b * (M * c)) i i = b i i * M i i * c i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Matrix.mul_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), mul_assoc]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hM _ _ le_rfl h.le fun e => hl e.2, zero_mul]
    · rw [hc _ _ h, mul_zero]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hb _ _ h, zero_mul]
    rw [Matrix.mul_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => ?_)
    rcases le_or_gt l i with hl | hl
    · rw [hM _ _ h.le hl fun e => hk e.1, zero_mul]
    · rw [hc _ _ hl, mul_zero]

section Crossing

variable {i i' : n}

/-- The index map with one block for two neighbours. -/
def pairBlock (i i' : n) : n → n :=
  fun k => if k = i' then i else k

omit [Fintype n] in
/-- Distinct blocks are in the order of the indices. -/
theorem lt_of_pairBlock_lt (hii : i ⋖ i') {k l : n} (h : pairBlock i i' l < pairBlock i i' k) :
    l < k ∧ (k, l) ≠ (i', i) := by
  unfold pairBlock at h
  refine ⟨?_, fun e => ?_⟩
  · split_ifs at h with hl hk hk <;> subst_vars
    · exact absurd h (lt_irrefl i)
    · exact lt_of_le_of_ne (not_lt.1 fun hlt => hii.2 h hlt) (Ne.symm hk)
    · exact h.trans hii.1
    · exact h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp [hii.1.ne] at h

omit [Fintype n] in
/-- A matrix zero below the diagonal but at `(i', i)` is triangular for the pair block. -/
theorem blockTriangular_pairBlock (hii : i ⋖ i') {M : Matrix n n A}
    (h : ∀ k l, l < k → (k, l) ≠ (i', i) → M k l = 0) : M.BlockTriangular (pairBlock i i') :=
  fun k l hkl => h k l (lt_of_pairBlock_lt hii hkl).1 (lt_of_pairBlock_lt hii hkl).2

omit [Fintype n] in
/-- Triangular matrices for the pair block vanish below the diagonal but at `(i', i)`. -/
theorem apply_eq_zero_of_pairBlock (hii : i ⋖ i') {M : Matrix n n A}
    (h : M.BlockTriangular (pairBlock i i')) {k l : n} (hlk : l < k) (hne : (k, l) ≠ (i', i)) :
    M k l = 0 := by
  refine h ?_
  unfold pairBlock
  split_ifs with hl hk hk <;> subst_vars
  · exact absurd hlk (lt_irrefl _)
  · exact hii.1.trans hlk
  · exact lt_of_le_of_ne (not_lt.1 fun hlt => hii.2 hlt hlk)
      fun e => hne (by rw [e])
  · exact hlk

variable {X a a' : Matrix n n A} (hii : i ⋖ i') (hX : ∀ k l, l < k → X k l = 0)
  (hlow : ∀ k l, l < k → (k, l) ≠ (i', i) → a k l = 0)
  (hf : a i i * (X i i - X i' i') + a i' i * X i i' = 0)

include hii hX hlow in
/-- For upper triangular `X` and `a` in the parabolic, the columns up to `i` of
`(X - x_{i'i'}) * a` have only the equation of the crossing in the rows from `i` on. -/
theorem crossing_mul_apply {k l : n} (hk : i ≤ k) (hl : l ≤ i) :
    ((X - X i' i' • 1) * a) k l =
      if k = i ∧ l = i then a i i * (X i i - X i' i') + a i' i * X i i' else 0 := by
  rw [Matrix.mul_apply]
  by_cases hki : k = i ∧ l = i
  · rw [if_pos hki]
    obtain ⟨rfl, rfl⟩ := hki
    rw [Finset.sum_eq_add_of_mem l i' (Finset.mem_univ _) (Finset.mem_univ _) hii.1.ne]
    · simp [hii.1.ne]
      ring
    · intro c _ hc
      rcases lt_or_gt_of_ne hc.1 with h | h
      · simp [hX _ _ h, Matrix.one_apply_ne (Ne.symm hc.1)]
      · simp [hlow _ _ h fun e => hc.2 (congrArg Prod.fst e)]
  rw [if_neg hki]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hck : c < k
  · simp [hX _ _ hck, Matrix.one_apply_ne hck.ne']
  push Not at hck
  by_cases hcl : (c, l) = (i', i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcl
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact absurd ⟨rfl, rfl⟩ hki
    · have : k = c := le_antisymm hck (not_lt.1 fun h => hii.2 hlt h)
      subst this
      simp
  · rw [hlow c l ?_ hcl, mul_zero]
    rcases eq_or_lt_of_le hl with rfl | hlt
    · exact lt_of_lt_of_le (lt_of_le_of_ne hk fun e => hki ⟨e.symm, rfl⟩) hck
    · exact lt_of_lt_of_le hlt (hk.trans hck)

include hii hX hlow hf in
/-- On the graph closure of a crossing the columns up to `i` of `(X - x_{i'i'}) * a` vanish in
the rows from `i` on. -/
theorem crossing_mul_eq_zero {k l : n} (hk : i ≤ k) (hl : l ≤ i) :
    ((X - X i' i' • 1) * a) k l = 0 := by
  rw [crossing_mul_apply hii hX hlow hk hl, hf, ite_self]

include hii hX hlow hf in
/-- On the graph closure of a crossing the conjugate of `X` has nothing below the diagonal. -/
theorem crossing_conj_apply_eq_zero (ha : a' * a = 1) {k l : n} (hlk : l < k) :
    (a' * X * a) k l = 0 := by
  have : Invertible a := invertibleOfLeftInverse a a' ha
  have hb : a'.BlockTriangular (pairBlock i i') := by
    have := blockTriangular_inv_of_blockTriangular (blockTriangular_pairBlock hii hlow)
    rwa [Matrix.inv_eq_left_inv ha] at this
  have hXb : X.BlockTriangular (pairBlock i i') := fun k l h => hX k l (lt_of_pairBlock_lt hii h).1
  by_cases hne : (k, l) = (i', i)
  swap
  · exact apply_eq_zero_of_pairBlock hii
      ((hb.mul hXb).mul (blockTriangular_pairBlock hii hlow)) hlk hne
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
  have hsplit : a' * X * a = a' * ((X - X k k • 1) * a) + X k k • (a' * a) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul,
      sub_add_cancel, Matrix.mul_assoc]
  rw [hsplit, ha, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hlk.ne', smul_zero,
    add_zero, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge c l with hc | hc
  · rw [apply_eq_zero_of_pairBlock hii hb (hc.trans hlk) fun e => hc.ne (congrArg Prod.snd e),
      zero_mul]
  · rw [crossing_mul_eq_zero hii hX hlow hf hc le_rfl, mul_zero]

include hii hX hlow hf in
/-- The potential vanishes on the graph closure of a crossing. -/
theorem crossing_trace_eq_zero (ha : a' * a = 1) {Y : Matrix n n A}
    (hY : ∀ k l, l ≤ k → Y k l = 0) : (X * a * Y * a').trace = 0 :=
  trace_eq_zero_of_upper hY fun _ _ h => crossing_conj_apply_eq_zero hii hX hlow hf ha h

include hii hlow in
/-- Both Borel groups preserve the parabolic of two neighbours. -/
theorem crossing_conj_low {b c : Matrix n n A} (hb : ∀ k l, l < k → b k l = 0)
    (hc : ∀ k l, l < k → c k l = 0) {k l : n} (h : l < k) (hne : (k, l) ≠ (i', i)) :
    (b * a * c) k l = 0 := by
  have hB : ∀ {M : Matrix n n A}, (∀ k l, l < k → M k l = 0) →
      M.BlockTriangular (pairBlock i i') := fun h k l hkl => h k l (lt_of_pairBlock_lt hii hkl).1
  exact apply_eq_zero_of_pairBlock hii
    (((hB hb).mul (blockTriangular_pairBlock hii hlow)).mul (hB hc)) h hne

include hii hX hlow in
/-- The equation of a crossing is semi-invariant under both Borel groups. -/
theorem crossing_conj_row {b b' c : Matrix n n A} (hb : ∀ k l, l < k → b k l = 0)
    (hb' : ∀ k l, l < k → b' k l = 0) (hbb : b' * b = 1) (hc : ∀ k l, l < k → c k l = 0) :
    (b * a * c) i i * ((b * X * b') i i - (b * X * b') i' i') +
        (b * a * c) i' i * (b * X * b') i i' =
      b i i * (a i i * (X i i - X i' i') + a i' i * X i i') * c i i := by
  have hlow' : ∀ k l, l < k → (k, l) ≠ (i', i) → (b * a * c) k l = 0 := fun _ _ =>
    crossing_conj_low hii hlow hb hc
  have hdiag : ∀ {M M' : Matrix n n A}, (∀ k l, l < k → M k l = 0) →
      (∀ k l, l < k → M' k l = 0) → ∀ k, (M * M') k k = M k k * M' k k := fun hM hM' k => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj => ?_
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hM k j h, zero_mul]
    · rw [hM' j k h, mul_zero]
  have hX' : ∀ k l, l < k → (b * X * b') k l = 0 := fun k l h =>
    ((Matrix.BlockTriangular.mul (b := id) (fun _ _ h => hb _ _ h) (fun _ _ h => hX _ _ h)).mul
      fun _ _ h => hb' _ _ h) h
  have hd : (b * X * b') i' i' = X i' i' := by
    have hbX : ∀ k l, l < k → (b * X) k l = 0 := fun k l h =>
      (Matrix.BlockTriangular.mul (b := id) (fun _ _ h => hb _ _ h) (fun _ _ h => hX _ _ h)) h
    rw [hdiag hbX hb', hdiag hb hX, mul_right_comm, mul_comm (b i' i'), ← hdiag hb' hb, hbb,
      Matrix.one_apply_eq, one_mul]
  have hfac : (b * X * b' - X i' i' • 1) * (b * a * c) = b * (((X - X i' i' • 1) * a) * c) := by
    have e1 : b * X * b' * (b * a * c) = b * X * a * c := by
      rw [Matrix.mul_assoc b a c, ← Matrix.mul_assoc (b * X * b') b,
        Matrix.mul_assoc (b * X) b' b, hbb, Matrix.mul_one, Matrix.mul_assoc (b * X) a c]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul]
    rw [e1]
    simp only [Matrix.mul_assoc]
  have h0 : (b * (((X - X i' i' • 1) * a) * c)) i i =
      b i i * (a i i * (X i i - X i' i') + a i' i * X i i') * c i i := by
    rw [sandwich_apply (fun k l hk hl hne => by
        rw [crossing_mul_apply hii hX hlow hk hl, if_neg hne]) hb hc,
      crossing_mul_apply hii hX hlow le_rfl le_rfl, if_pos ⟨rfl, rfl⟩]
  rw [← hfac, Matrix.mul_apply, Finset.sum_eq_add_of_mem i i' (Finset.mem_univ _)
    (Finset.mem_univ _) hii.1.ne] at h0
  · simp [hii.1.ne] at h0
    rw [hd]
    linear_combination h0
  · intro k _ hk
    rcases lt_or_gt_of_ne hk.1 with h | h
    · simp [hX' _ _ h, Matrix.one_apply_ne (Ne.symm hk.1)]
    · simp [hlow' _ _ h fun e => hk.2 (congrArg Prod.fst e)]

include hii hX hlow hf in
/-- **The graph closure of a crossing is stable under both Borel groups.** -/
theorem crossing_conj {b b' c : Matrix n n A} (hb : ∀ k l, l < k → b k l = 0)
    (hb' : ∀ k l, l < k → b' k l = 0) (hbb : b' * b = 1) (hc : ∀ k l, l < k → c k l = 0) :
    (∀ k l, l < k → (k, l) ≠ (i', i) → (b * a * c) k l = 0) ∧
      (b * a * c) i i * ((b * X * b') i i - (b * X * b') i' i') +
        (b * a * c) i' i * (b * X * b') i i' = 0 :=
  ⟨fun _ _ => crossing_conj_low hii hlow hb hc, by
    rw [crossing_conj_row hii hX hlow hb hb' hbb hc, hf, mul_zero, zero_mul]⟩

end Crossing

section ThreeStrands

variable {X a a' Y : Matrix (Fin 3) (Fin 3) A}

/-- The potential vanishes on the graph closure of two crossings. -/
theorem twoCrossings_trace_eq_zero (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (hY : ∀ k l, l ≤ k → Y k l = 0) (ha' : a' * a = 1) (h1 : a 2 0 = 0)
    (h2 : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0)
    (h3 : a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2 = 0) :
    (X * a * Y * a').trace = 0 := by
  refine trace_eq_zero_of_upper hY fun k l h => ?_
  have hc := twoCrossings_col_zero hX10 hX20 hX21 ha' h1 h2
  have hr := twoCrossings_row_two hX10 hX20 hX21 ha' h1 h2 h3
  fin_cases k <;> fin_cases l <;> first
    | exact absurd h (by decide)
    | exact (hc _).trans (by simp)
    | exact (hr _).trans (by simp)

/-- On the graph closure of two crossings in the other order the conjugate of `X` has nothing
below the diagonal. -/
theorem twoCrossings'_conj_apply_eq_zero (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (ha' : a' * a = 1) (h1 : a' 2 0 = 0) (h2 : a' 2 1 * X 1 2 + a' 2 2 * (X 2 2 - X 1 1) = 0)
    (h3 : a 0 0 * (X 0 0 - X 2 2) + a 1 0 * X 0 1 + a 2 0 * X 0 2 = 0) {k l : Fin 3} (h : l < k) :
    (a' * X * a) k l = 0 := by
  have e : ∀ i j, a' i 0 * a 0 j + a' i 1 * a 1 j + a' i 2 * a 2 j =
      if i = j then (1 : A) else 0 := fun i j => by
    have := congrFun (congrFun ha' i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  have e10 := e 1 0
  simp only [Fin.reduceEq, if_false, if_true, h1, zero_mul, zero_add] at e20 e21 e22 e10
  have hr : a 1 0 * (X 1 1 - X 2 2) + a 2 0 * X 1 2 = 0 := by
    linear_combination orthogonal_transfer (v₁ := a 1 0) (v₂ := a 2 0) (p₁ := a' 2 1)
      (p₂ := a' 2 2) (x := X 1 1 - X 2 2) (d := -X 1 2) (u₁ := a 1 2) (u₂ := a 2 2)
      (by linear_combination e22) (by linear_combination e20) (by linear_combination -h2)
  fin_cases k <;> fin_cases l <;> first
    | exact absurd h (by decide)
    | skip
  · simp [Matrix.mul_apply, Fin.sum_univ_three, hX10, hX20, hX21]
    linear_combination X 2 2 * e10 + a' 1 0 * h3 + a' 1 1 * hr
  · simp [Matrix.mul_apply, Fin.sum_univ_three, hX10, hX20, hX21, h1]
    linear_combination X 1 1 * e20 + a 2 0 * h2
  · simp [Matrix.mul_apply, Fin.sum_univ_three, hX10, hX20, hX21, h1]
    linear_combination X 1 1 * e21 + a 2 1 * h2

/-- The potential vanishes on the graph closure of two crossings in the other order. -/
theorem twoCrossings'_trace_eq_zero (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (hY : ∀ k l, l ≤ k → Y k l = 0) (ha' : a' * a = 1) (h1 : a' 2 0 = 0)
    (h2 : a' 2 1 * X 1 2 + a' 2 2 * (X 2 2 - X 1 1) = 0)
    (h3 : a 0 0 * (X 0 0 - X 2 2) + a 1 0 * X 0 1 + a 2 0 * X 0 2 = 0) :
    (X * a * Y * a').trace = 0 :=
  trace_eq_zero_of_upper hY fun _ _ h =>
    twoCrossings'_conj_apply_eq_zero hX10 hX20 hX21 ha' h1 h2 h3 h

end ThreeStrands

section Ideals

variable {I : Ideal A} {X a a' Y : Matrix n n A}

omit [LinearOrder n] in
/-- The potential is a member of an ideal if it vanishes modulo it. -/
theorem trace_mem_of_map_eq_zero
    (h : (X.map (Ideal.Quotient.mk I) * a.map (Ideal.Quotient.mk I) *
      Y.map (Ideal.Quotient.mk I) * a'.map (Ideal.Quotient.mk I)).trace = 0) :
    (X * a * Y * a').trace ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  exact AddMonoidHom.map_trace (Ideal.Quotient.mk I).toAddMonoidHom _

/-- The potential lies in an ideal containing the equations of a crossing. -/
theorem trace_mem_of_crossing {i i' : n} (hii : i ⋖ i') (hX : ∀ k l, l < k → X k l ∈ I)
    (hY : ∀ k l, l ≤ k → Y k l ∈ I) (ha : a' * a = 1)
    (hlow : ∀ k l, l < k → (k, l) ≠ (i', i) → a k l ∈ I)
    (hf : a i i * (X i i - X i' i') + a i' i * X i i' ∈ I) : (X * a * Y * a').trace ∈ I :=
  trace_mem_of_map_eq_zero <| crossing_trace_eq_zero (a := a.map (Ideal.Quotient.mk I)) hii
    (fun k l h => Ideal.Quotient.eq_zero_iff_mem.2 (hX k l h))
    (fun k l h hne => Ideal.Quotient.eq_zero_iff_mem.2 (hlow k l h hne))
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hf)
    (by rw [← Matrix.map_mul, ha, Matrix.map_one _ (map_zero _) (map_one _)])
    fun k l h => Ideal.Quotient.eq_zero_iff_mem.2 (hY k l h)

variable {X a a' Y : Matrix (Fin 3) (Fin 3) A}

/-- The potential lies in an ideal containing the equations of two crossings. -/
theorem trace_mem_of_twoCrossings (hX : ∀ k l, l < k → X k l ∈ I)
    (hY : ∀ k l, l ≤ k → Y k l ∈ I) (ha : a' * a = 1) (h1 : a 2 0 ∈ I)
    (h2 : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 ∈ I)
    (h3 : a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2 ∈ I) :
    (X * a * Y * a').trace ∈ I :=
  trace_mem_of_map_eq_zero <| twoCrossings_trace_eq_zero
    (Ideal.Quotient.eq_zero_iff_mem.2 (hX 1 0 (by decide)))
    (Ideal.Quotient.eq_zero_iff_mem.2 (hX 2 0 (by decide)))
    (Ideal.Quotient.eq_zero_iff_mem.2 (hX 2 1 (by decide)))
    (fun k l h => Ideal.Quotient.eq_zero_iff_mem.2 (hY k l h))
    (by rw [← Matrix.map_mul, ha, Matrix.map_one _ (map_zero _) (map_one _)])
    (Ideal.Quotient.eq_zero_iff_mem.2 h1) (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 h2)
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 h3)

/-- The potential lies in an ideal containing the equations of two crossings in the other
order. -/
theorem trace_mem_of_twoCrossings' (hX : ∀ k l, l < k → X k l ∈ I)
    (hY : ∀ k l, l ≤ k → Y k l ∈ I) (ha : a' * a = 1) (h1 : a' 2 0 ∈ I)
    (h2 : a' 2 1 * X 1 2 + a' 2 2 * (X 2 2 - X 1 1) ∈ I)
    (h3 : a 0 0 * (X 0 0 - X 2 2) + a 1 0 * X 0 1 + a 2 0 * X 0 2 ∈ I) :
    (X * a * Y * a').trace ∈ I :=
  trace_mem_of_map_eq_zero <| twoCrossings'_trace_eq_zero
    (Ideal.Quotient.eq_zero_iff_mem.2 (hX 1 0 (by decide)))
    (Ideal.Quotient.eq_zero_iff_mem.2 (hX 2 0 (by decide)))
    (Ideal.Quotient.eq_zero_iff_mem.2 (hX 2 1 (by decide)))
    (fun k l h => Ideal.Quotient.eq_zero_iff_mem.2 (hY k l h))
    (by rw [← Matrix.map_mul, ha, Matrix.map_one _ (map_zero _) (map_one _)])
    (Ideal.Quotient.eq_zero_iff_mem.2 h1) (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 h2)
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 h3)

end Ideals

end OblomkovRozansky
