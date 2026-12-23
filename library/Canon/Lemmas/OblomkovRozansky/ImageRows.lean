/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Cubic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The equations of the images of two crossings under upper triangular matrices

Each equation of the image of a convolution of two crossings is an entry of a product of matrices
whose entries further below and to the left vanish on the zeros of the equations before it. So
upper triangular matrices on both sides multiply it there by a product of diagonal entries.

## Main definitions

* `OblomkovRozansky.leftEq`, `OblomkovRozansky.innerEq`, `OblomkovRozansky.outerEq`: the equations
  on three strands besides that of a crossing and the corner of the inverse.

## Main results

* `OblomkovRozansky.crossingValue_mul`, `OblomkovRozansky.leftEq_mul`,
  `OblomkovRozansky.innerEq_mul`, `OblomkovRozansky.outerEq_mul`.
-/

namespace OblomkovRozansky

open Matrix

variable {A : Type*} [CommRing A] {n : ℕ}

/-- An entry of a product with upper triangular matrices vanishes with the entries further below
and to the left. -/
theorem upper_mul_upper_eq_zero {B M C : Matrix (Fin n) (Fin n) A} (hB : B.IsUpperTriangular)
    (hC : C.IsUpperTriangular) {r c : Fin n} (hM : ∀ p q, r ≤ p → q ≤ c → M p q = 0) :
    (B * M * C) r c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rcases le_or_gt q c with hq | hq
  · rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases le_or_gt r p with hp | hp
    · simp [hM p q hp hq]
    · simp [hB hp]
  · simp [hC hq]

/-- A corner entry of a product with upper triangular matrices. -/
theorem upper_mul_upper_apply {B M C : Matrix (Fin n) (Fin n) A} (hB : B.IsUpperTriangular)
    (hC : C.IsUpperTriangular) {r c : Fin n}
    (hM : ∀ p q, r ≤ p → q ≤ c → (p, q) ≠ (r, c) → M p q = 0) :
    (B * M * C) r c = B r r * M r c * C c c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c (fun q _ hq => ?_) (by simp), Matrix.mul_apply,
    Finset.sum_eq_single r (fun p _ hp => ?_) (by simp)]
  · rcases lt_or_gt_of_ne hp with hp' | hp'
    · simp [hB hp']
    · simp [hM p c hp'.le le_rfl (by simp [hp])]
  · rcases lt_or_gt_of_ne hq with hq' | hq'
    · rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases le_or_gt r p with hp | hp
      · simp [hM p q hp hq'.le (by simp [hq])]
      · simp [hB hp]
    · simp [hC hq']

/-- Conjugation by upper triangular matrices keeps the diagonal of an upper triangular matrix. -/
theorem conj_upper_diag {B B' X : Matrix (Fin n) (Fin n) A} (hB : B.IsUpperTriangular)
    (hB' : B'.IsUpperTriangular) (hBB : B * B' = 1) (hX : X.IsUpperTriangular) (c : Fin n) :
    (B * X * B') c c = X c c := by
  have key : ∀ M : Matrix (Fin n) (Fin n) A, M.IsUpperTriangular →
      (B * M * B') c c = B c c * M c c * B' c c := fun M hM => by
    refine upper_mul_upper_apply hB hB' fun p q hp hq hne => hM ?_
    rcases hq.lt_or_eq with h | rfl
    · exact lt_of_lt_of_le h hp
    · rcases hp.lt_or_eq with h' | rfl
      · exact h'
      · exact absurd rfl hne
  have h1 := key 1 blockTriangular_one
  rw [Matrix.mul_one, hBB, one_apply_eq, mul_one] at h1
  rw [key X hX]
  linear_combination -X c c * h1

/-- The conjugate of a translate. -/
theorem smul_conj_sub {B B' X : Matrix (Fin n) (Fin n) A} (hBB : B * B' = 1) (l c : A) :
    l • (B * X * B') - (l * c) • (1 : Matrix (Fin n) (Fin n) A) =
      l • (B * (X - c • 1) * B') := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hBB,
    smul_sub, smul_smul]

/-- The value of the equation of the crossing of the strands `i`, `j`. -/
abbrev crossingValue (i j : Fin n) (X u : Matrix (Fin n) (Fin n) A) : A :=
  u i i * (X i i - X j j) + u j i * X i j

section Crossing

variable {i j : Fin n} {X u : Matrix (Fin n) (Fin n) A} (hij : i ⋖ j) (hX : X.IsUpperTriangular)
  (hu : ∀ p q, i ≤ p → q ≤ i → (p, q) ≠ (i, i) → (p, q) ≠ (j, i) → u p q = 0)
include hij hX hu

/-- Of the entries of `(X - x_jj) u` below and to the left of `(i, i)` only that one is not zero,
and it is the value of the equation of the crossing. -/
theorem crossing_column {p q : Fin n} (hp : i ≤ p) (hq : q ≤ i) :
    ((X - X j j • 1) * u) p q = if (p, q) = (i, i) then crossingValue i j X u else 0 := by
  have hT : ∀ l, l < p → (X - X j j • (1 : Matrix (Fin n) (Fin n) A)) p l = 0 := fun l h => by
    simp [hX h, h.ne']
  rcases hq.lt_or_eq with hq' | rfl
  · rw [if_neg (by simp [hq'.ne]), Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l p with h | h
    · rw [hT l h, zero_mul]
    · rw [hu l q (hp.trans h) hq (by simp [hq'.ne]) (by simp [hq'.ne]), mul_zero]
  rcases hp.lt_or_eq with hp' | rfl
  · rw [if_neg (by simp [hp'.ne']), Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l p with h | h
    · rw [hT l h, zero_mul]
    by_cases hl : l = j
    · subst hl
      obtain rfl : p = l := le_antisymm h (hij.ge_of_gt hp')
      simp
    · rw [hu l q (hp.trans h) le_rfl (by simp [(lt_of_lt_of_le hp' h).ne']) (by simp [hl]),
        mul_zero]
  rw [if_pos rfl, Matrix.mul_apply, Finset.sum_eq_add q j hij.lt.ne]
  · simp [crossingValue, hij.lt.ne]
    ring
  · rintro l - ⟨h, h'⟩
    rcases lt_or_ge l q with hl | hl
    · rw [hT l hl, zero_mul]
    · rw [hu l q hl le_rfl (by simp [h]) (by simp [h']), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The equation of a crossing is multiplied by a product of diagonal entries. -/
theorem crossingValue_mul {B B' C : Matrix (Fin n) (Fin n) A} (hB : B.IsUpperTriangular)
    (hB' : B'.IsUpperTriangular) (hBB : B * B' = 1) (hB'B : B' * B = 1)
    (hC : C.IsUpperTriangular) (l : A) :
    crossingValue i j (l • (B * X * B')) (B * u * C) =
      l * B i i * C i i * crossingValue i j X u := by
  have hX' : (l • (B * X * B')).IsUpperTriangular := fun p q h => by
    simp [((hB.mul hX).mul hB') h]
  have hu' : ∀ p q, i ≤ p → q ≤ i → (p, q) ≠ (i, i) → (p, q) ≠ (j, i) →
      (B * u * C) p q = 0 := fun p q hp hq h h' =>
    upper_mul_upper_eq_zero hB hC fun p' q' hp' hq' => by
      refine hu p' q' (hp.trans hp') (hq'.trans hq) (fun e => h ?_) fun e => ?_
      all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · exact Prod.ext (le_antisymm hp' hp) (le_antisymm hq hq')
      · have hq'' : q = q' := le_antisymm hq hq'
        rcases hp.lt_or_eq with hlt | heq
        · exact h' (Prod.ext (le_antisymm hp' (hij.ge_of_gt hlt)) hq'')
        · exact h (Prod.ext heq.symm hq'')
  have e := crossing_column hij hX' hu' (le_refl i) (le_refl i)
  rw [if_pos rfl] at e
  rw [← e, show (l • (B * X * B')) j j = l * X j j by simp [conj_upper_diag hB hB' hBB hX],
    smul_conj_sub hBB, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    show B * (X - X j j • 1) * B' * (B * u * C) = B * ((X - X j j • 1) * u) * C by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B' B, hB'B, Matrix.one_mul],
    upper_mul_upper_apply hB hC fun p q hp hq hne => by
      rw [crossing_column hij hX hu hp hq, if_neg hne],
    crossing_column hij hX hu le_rfl le_rfl, if_pos rfl]
  ring

end Crossing

section ThreeStrands

variable {X a a' B B' C C' : Matrix (Fin 3) (Fin 3) A}

/-- The equation of the image of two crossings in increasing order that follows that of the first
crossing, in `X` and the inverse `a'` of the product. -/
def leftEq (X a' : Matrix (Fin 3) (Fin 3) A) : A :=
  a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2

/-- The equation of the image of two crossings in decreasing order that follows the vanishing of
the corner of the inverse of the product. -/
def innerEq (X a' : Matrix (Fin 3) (Fin 3) A) : A :=
  a' 2 2 * (X 2 2 - X 1 1) + a' 2 1 * X 1 2

/-- The last equation of the image of two crossings in decreasing order. -/
def outerEq (X a : Matrix (Fin 3) (Fin 3) A) : A :=
  a 0 0 * (X 0 0 - X 2 2) + a 1 0 * X 0 1 + a 2 0 * X 0 2

variable (hX : X.IsUpperTriangular)
include hX

/-- The left eigenvector equations of two crossings in increasing order. -/
theorem leftEq_row (h20 : a 2 0 = 0) (ha : a' * a = 1) (hf : crossingValue 0 1 X a = 0)
    (j : Fin 3) : (a' * (X - X 0 0 • 1)) 2 j = if j = 2 then leftEq X a' else 0 := by
  have h10 : X 1 0 = 0 := hX (by decide)
  have hx20 : X 2 0 = 0 := hX (by decide)
  have h21 : X 2 1 = 0 := hX (by decide)
  match j with
  | 0 => simp [Matrix.mul_apply, Fin.sum_univ_three, h10, hx20]
  | 1 =>
    have e0 := congrFun (congrFun ha 0) 0
    have e2 := congrFun (congrFun ha 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, h20] at e0 e2
    simp [Matrix.mul_apply, Fin.sum_univ_three, h21]
    linear_combination orthogonal_transfer (v₁ := a' 2 0) (v₂ := a' 2 1)
      (p₁ := a 0 0) (p₂ := a 1 0) (d := X 0 0 - X 1 1) (x := X 0 1) e0 e2
      (by simp only [crossingValue] at hf; linear_combination hf)
  | 2 =>
    simp [Matrix.mul_apply, Fin.sum_univ_three, leftEq]
    ring

/-- The middle left eigenvector equations of two crossings in decreasing order. -/
theorem innerEq_row (hm : a' 2 0 = 0) (j : Fin 3) :
    (a' * (X - X 1 1 • 1)) 2 j = if j = 2 then innerEq X a' else 0 := by
  have h10 : X 1 0 = 0 := hX (by decide)
  have hx20 : X 2 0 = 0 := hX (by decide)
  have h21 : X 2 1 = 0 := hX (by decide)
  match j with
  | 0 => simp [Matrix.mul_apply, Fin.sum_univ_three, h10, hx20, hm]
  | 1 => simp [Matrix.mul_apply, Fin.sum_univ_three, h21, hm]
  | 2 =>
    simp [Matrix.mul_apply, Fin.sum_univ_three, innerEq, hm]
    ring

/-- The right eigenvector equations of two crossings in decreasing order. -/
theorem outerEq_column (hm : a' 2 0 = 0) (ha : a' * a = 1) (hq : innerEq X a' = 0) (i : Fin 3) :
    ((X - X 2 2 • 1) * a) i 0 = if i = 0 then outerEq X a else 0 := by
  have h10 : X 1 0 = 0 := hX (by decide)
  have hx20 : X 2 0 = 0 := hX (by decide)
  have h21 : X 2 1 = 0 := hX (by decide)
  match i with
  | 0 =>
    simp [Matrix.mul_apply, Fin.sum_univ_three, outerEq]
    ring
  | 1 =>
    have e0 := congrFun (congrFun ha 2) 0
    have e2 := congrFun (congrFun ha 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hm] at e0 e2
    simp [Matrix.mul_apply, Fin.sum_univ_three, h10]
    linear_combination -(orthogonal_transfer (u₁ := a 1 2) (u₂ := a 2 2)
      (v₁ := a 1 0) (v₂ := a 2 0) (p₁ := a' 2 1) (p₂ := a' 2 2) (d := X 1 2)
      (x := X 2 2 - X 1 1) (by linear_combination e2) (by linear_combination e0)
      (by simp only [innerEq] at hq; linear_combination hq))
  | 2 => simp [Matrix.mul_apply, Fin.sum_univ_three, hx20, h21]

variable (hB : B.IsUpperTriangular) (hB' : B'.IsUpperTriangular) (hBB : B * B' = 1)
  (hB'B : B' * B = 1) (hC : C.IsUpperTriangular) (hC' : C'.IsUpperTriangular)
include hB hB' hBB hB'B

include hC' in
/-- The equation after the crossing, in increasing order, is multiplied by diagonal entries. -/
theorem leftEq_mul (h20 : a 2 0 = 0) (ha : a' * a = 1) (hf : crossingValue 0 1 X a = 0)
    (l : A) :
    leftEq (l • (B * X * B')) (C' * a' * B') = l * C' 2 2 * B' 2 2 * leftEq X a' := by
  have hval : ∀ Y c : Matrix (Fin 3) (Fin 3) A,
      leftEq Y c = (c * (Y - Y 0 0 • 1)) 2 2 := fun Y c => by
    simp [Matrix.mul_apply, Fin.sum_univ_three, leftEq]
    ring
  rw [hval, show (l • (B * X * B')) 0 0 = l * X 0 0 by simp [conj_upper_diag hB hB' hBB hX],
    smul_conj_sub hBB, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    show C' * a' * B' * (B * (X - X 0 0 • 1) * B') = C' * (a' * (X - X 0 0 • 1)) * B' by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B' B, hB'B, Matrix.one_mul],
    upper_mul_upper_apply hC' hB']
  · rw [leftEq_row hX h20 ha hf, if_pos rfl]
    ring
  · intro p q hp _ hne
    obtain rfl : p = 2 := le_antisymm (Fin.le_last p) hp
    rw [leftEq_row hX h20 ha hf, if_neg fun h => hne (by rw [h])]

include hC' in
/-- The equation after the corner, in decreasing order, is multiplied by diagonal entries. -/
theorem innerEq_mul (hm : a' 2 0 = 0) (l : A) :
    innerEq (l • (B * X * B')) (C' * a' * B') = l * C' 2 2 * B' 2 2 * innerEq X a' := by
  have hval : ∀ Y c : Matrix (Fin 3) (Fin 3) A, c 2 0 = 0 →
      innerEq Y c = (c * (Y - Y 1 1 • 1)) 2 2 := fun Y c h => by
    simp [Matrix.mul_apply, Fin.sum_univ_three, innerEq, h]
    ring
  have hm' : (C' * a' * B') 2 0 = 0 := upper_mul_upper_eq_zero hC' hB' fun p q hp hq => by
    rw [le_antisymm (Fin.le_last p) hp, le_antisymm hq (Fin.zero_le q)]
    exact hm
  rw [hval _ _ hm', show (l • (B * X * B')) 1 1 = l * X 1 1 by
      simp [conj_upper_diag hB hB' hBB hX],
    smul_conj_sub hBB, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    show C' * a' * B' * (B * (X - X 1 1 • 1) * B') = C' * (a' * (X - X 1 1 • 1)) * B' by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B' B, hB'B, Matrix.one_mul],
    upper_mul_upper_apply hC' hB']
  · rw [innerEq_row hX hm, if_pos rfl]
    ring
  · intro p q hp _ hne
    obtain rfl : p = 2 := le_antisymm (Fin.le_last p) hp
    rw [innerEq_row hX hm, if_neg fun h => hne (by rw [h])]

include hC in
/-- The last equation in decreasing order is multiplied by diagonal entries. -/
theorem outerEq_mul (hm : a' 2 0 = 0) (ha : a' * a = 1) (hq : innerEq X a' = 0) (l : A) :
    outerEq (l • (B * X * B')) (B * a * C) = l * B 0 0 * C 0 0 * outerEq X a := by
  have hval : ∀ Y c : Matrix (Fin 3) (Fin 3) A,
      outerEq Y c = ((Y - Y 2 2 • 1) * c) 0 0 := fun Y c => by
    simp [Matrix.mul_apply, Fin.sum_univ_three, outerEq]
    ring
  rw [hval, show (l • (B * X * B')) 2 2 = l * X 2 2 by simp [conj_upper_diag hB hB' hBB hX],
    smul_conj_sub hBB, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    show B * (X - X 2 2 • 1) * B' * (B * a * C) = B * ((X - X 2 2 • 1) * a) * C by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B' B, hB'B, Matrix.one_mul],
    upper_mul_upper_apply hB hC]
  · rw [outerEq_column hX hm ha hq, if_pos rfl]
    ring
  · intro p q _ hq' hne
    obtain rfl : q = 0 := le_antisymm hq' (Fin.zero_le q)
    rw [outerEq_column hX hm ha hq, if_neg fun h => hne (by rw [h])]

end ThreeStrands

end OblomkovRozansky
