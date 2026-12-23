/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorDegrees
import Canon.Lemmas.OblomkovRozansky.ImageBottom
import Canon.Lemmas.OblomkovRozansky.ImageFamily
import Canon.Lemmas.OblomkovRozansky.ImageRows
import Canon.Lemmas.OblomkovRozansky.PairLoci
import Canon.Lemmas.OblomkovRozansky.PairPresentations
import Canon.Lemmas.OblomkovRozansky.PathImages

/-!
# Stabilisations of the images of two crossings

The equations of the image of two crossings, with the characters of their generators, have a
Koszul stabilisation with the bottom of the product.

## Main definitions

* `OblomkovRozansky.farPairCharacter`, `OblomkovRozansky.ascendingPairCharacter`,
  `OblomkovRozansky.descendingPairCharacter`: the characters of the generators.

## Main results

* `OblomkovRozansky.isImageFamily_farPairRow`, `OblomkovRozansky.isImageFamily_ascendingPairRow`,
  `OblomkovRozansky.isImageFamily_descendingPairRow`.
* `OblomkovRozansky.exists_isKoszulStabilisation_farPairRow`,
  `OblomkovRozansky.exists_isKoszulStabilisation_ascendingPairRow`,
  `OblomkovRozansky.exists_isKoszulStabilisation_descendingPairRow`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ} {A : Type*} [CommRing A]

section Hom

variable {P : List (Root n 2)} {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
  {mem : ∀ a, row a ∈ (configurationSpace n 2).leftInvariants}
  {ψ : (configurationSpace n 2).leftInvariants →+* A}

/-- Where the equations of the unit outside `P` vanish, `X̃` is upper triangular. -/
theorem map_invariantX_isUpperTriangular (hcopy : ∀ a ∈ P, a.copy = 1)
    (hrow : ∀ a ∉ P, row a = unitRow a) (h : ∀ a ∈ otherRoots P, ψ ⟨row a, mem a⟩ = 0) :
    ((invariantX n).map ψ).IsUpperTriangular := fun k l hlk => by
  have hne : (⟨0, l, k, hlk⟩ : Root n 2) ∉ P := fun e => absurd (hcopy _ e) (by simp)
  rw [Matrix.map_apply, ← h _ (mem_otherRoots.2 hne)]
  exact congrArg ψ (Subtype.ext (_root_.funext fun z => by
    simp [hrow _ hne, unitRow, invariantX]))

/-- Where the equations of the unit outside `P` vanish, so do the entries of `u` below the
diagonal outside `P`. -/
theorem map_invariantU_eq_zero (hrow : ∀ a ∉ P, row a = unitRow a)
    (h : ∀ a ∈ otherRoots P, ψ ⟨row a, mem a⟩ = 0) {k l : Fin n} (hlk : l < k)
    (hne : (⟨1, l, k, hlk⟩ : Root n 2) ∉ P) : (invariantU n).map ψ k l = 0 := by
  rw [Matrix.map_apply, ← h _ (mem_otherRoots.2 hne)]
  exact congrArg ψ (Subtype.ext (_root_.funext fun z => by
    simp [hrow _ hne, unitRow, invariantU]))

theorem map_invariantU_mul_map_invariantUInv
    (ψ : (configurationSpace n 2).leftInvariants →+* A) :
    (invariantU n).map ψ * (invariantUInv n).map ψ = 1 ∧
      (invariantUInv n).map ψ * (invariantU n).map ψ = 1 := by
  constructor <;> rw [← Matrix.map_mul]
  · rw [mul_eq_one_comm.1 (invariantUInv_mul_invariantU n),
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [invariantUInv_mul_invariantU, Matrix.map_one _ (map_zero _) (map_one _)]

theorem map_crossingRow_crossingRoot (i : Fin (n - 1))
    (ψ : (configurationSpace n 2).leftInvariants →+* A)
    {f : (configurationSpace n 2).leftInvariants}
    (hf : (f : (configurationSpace n 2).Point → ℂ) = crossingRow i (crossingRoot i)) :
    ψ f = crossingValue (leftStrand i) (rightStrand i) ((invariantX n).map ψ)
      ((invariantU n).map ψ) := by
  rw [show f = invariantU n (leftStrand i) (leftStrand i) *
      (invariantX n (leftStrand i) (leftStrand i) - invariantX n (rightStrand i) (rightStrand i)) +
      invariantU n (rightStrand i) (leftStrand i) * invariantX n (leftStrand i) (rightStrand i) from
    Subtype.ext (by rw [hf, crossingRow_crossingRoot]; rfl)]
  simp [crossingValue]

variable {φ : (configurationSpace n 2).leftInvariants →+* A}
  {B B' C C' : Matrix (Fin n) (Fin n) A}

/-- Where the equations of the unit outside `P` vanish, unipotent changes of the frames keep the
equation of a crossing whose strand `i` no other root of `P` spans. -/
theorem map_crossingRow_eq {i : Fin (n - 1)} (hcopy : ∀ a ∈ P, a.copy = 1)
    (hrow : ∀ a ∉ P, row a = unitRow a)
    (hspan : ∀ a ∈ P, a ≠ crossingRoot i → ¬(a.row ≤ leftStrand i ∧ leftStrand i ≤ a.col))
    (hB : IsUnipotentPair B B') (hC : IsUnipotentPair C C')
    (hX : (invariantX n).map φ = B * (invariantX n).map ψ * B')
    (hU : (invariantU n).map φ = B * (invariantU n).map ψ * C)
    (h : ∀ a ∈ otherRoots P, ψ ⟨row a, mem a⟩ = 0)
    {f : (configurationSpace n 2).leftInvariants}
    (hf : (f : (configurationSpace n 2).Point → ℂ) = crossingRow i (crossingRoot i)) :
    φ f = ψ f := by
  have hu : ∀ p q, leftStrand i ≤ p → q ≤ leftStrand i → (p, q) ≠ (leftStrand i, leftStrand i) →
      (p, q) ≠ (rightStrand i, leftStrand i) → (invariantU n).map ψ p q = 0 := by
    intro p q hp hq h₁ h₂
    have hlt : q < p := lt_of_le_of_ne (hq.trans hp) fun e => h₁ (by
      subst e
      rw [le_antisymm hq hp])
    refine map_invariantU_eq_zero hrow h hlt fun e => ?_
    by_cases he : (⟨1, q, p, hlt⟩ : Root n 2) = crossingRoot i
    · obtain ⟨-, rfl, rfl⟩ := Root.ext_iff.1 he
      exact h₂ rfl
    · exact hspan _ e he ⟨hq, hp⟩
  have key := crossingValue_mul (leftStrand_covBy_rightStrand i)
    (map_invariantX_isUpperTriangular hcopy hrow h) hu hB.upper hB.upper' hB.mul hB.mul'
    hC.upper 1
  rw [one_smul, hB.diag, hC.diag, one_mul, one_mul, one_mul] at key
  rw [map_crossingRow_crossingRoot i φ hf, map_crossingRow_crossingRoot i ψ hf, hX, hU]
  exact key

end Hom

/-- The roots of two crossings are distinct for distinct crossings. -/
theorem crossingRoot_ne {i j : Fin (n - 1)} (h : i ≠ j) : crossingRoot i ≠ crossingRoot j :=
  fun e => h (Fin.ext (by
    simpa [crossingRoot, leftStrand] using congrArg (fun a : Root n 2 => a.row.val) e))

variable {i j : Fin (n - 1)}

/-! ### Two crossings of disjoint pairs of strands -/

/-- The equations of the image of two crossings of disjoint pairs of strands are an image
family. -/
theorem isImageFamily_farPairRow (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    IsImageFamily [crossingRoot i, crossingRoot j] (farPairRow i j) := by
  have hne : crossingRoot i ≠ crossingRoot j := crossingRoot_ne fun e => by omega
  have hrow : ∀ a ∉ [crossingRoot i, crossingRoot j], farPairRow i j a = unitRow a := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    exact farPairRow_of_ne ha.1 ha.2
  have hcopy : ∀ a ∈ [crossingRoot i, crossingRoot j], a.copy = 1 := by simp [crossingRoot]
  refine ⟨by simpa using hne, hcopy, ?_, hrow, farPairRow_mem i j, ?_⟩
  · intro a ha l k hlk h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    have : (l : ℕ) < k := hlk
    rw [Fin.le_def] at h₁ h₂
    rcases ha with rfl | rfl <;> [left; right] <;>
      refine Root.ext rfl (Fin.ext ?_) (Fin.ext ?_) <;>
      simp [crossingRoot, leftStrand, rightStrand] at h₁ h₂ ⊢ <;> omega
  intro m hm A _ ψ φ B B' C C' hB hC hX hU _ hz
  have hz' : ∀ a ∈ otherRoots [crossingRoot i, crossingRoot j],
      ψ ⟨farPairRow i j a, farPairRow_mem i j a⟩ = 0 :=
    fun a ha => hz a (List.mem_append_left _ ha)
  match m, hm with
  | 0, _ =>
    refine map_crossingRow_eq (i := i) hcopy hrow ?_ hB hC hX hU hz' (funext fun z => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ne_eq,
        not_true, IsEmpty.forall_iff, true_and]
      intro _
      simp only [crossingRoot, leftStrand, rightStrand, Fin.mk_le_mk]
      omega
    · simp [farPairRow, hne]
  | 1, _ =>
    refine map_crossingRow_eq (i := j) hcopy hrow ?_ hB hC hX hU hz' (funext fun z => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ne_eq,
        not_true, IsEmpty.forall_iff, and_true]
      intro _
      simp only [crossingRoot, leftStrand, rightStrand, Fin.mk_le_mk]
      omega
    · simp [farPairRow]

/-- Where the equations of two crossings of disjoint pairs of strands vanish, the conjugate of
`X̃` is upper triangular. -/
theorem farPair_conj (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) (A : Type) [CommRing A]
    (ψ : (configurationSpace n 2).leftInvariants →+* A)
    (h : ∀ a, ψ ⟨farPairRow i j a, farPairRow_mem i j a⟩ = 0) :
    ((invariantUInv n).map ψ * (invariantX n).map ψ *
      (invariantU n).map ψ).IsUpperTriangular := by
  have hI := isImageFamily_farPairRow hij
  have hne : crossingRoot i ≠ crossingRoot j := crossingRoot_ne fun e => by omega
  have hi : i.val + 2 ≤ n := by omega
  have hj : j.val + 2 ≤ n := by omega
  obtain ⟨hu, hu'⟩ := map_invariantU_mul_map_invariantUInv ψ
  refine ((isPath_far_iff hi hj hij).2 ⟨map_invariantX_isUpperTriangular (mem := hI.mem) hI.copy
    hI.row_of_notMem fun a _ => h a, (blockTriangular_pair_iff hij).2 fun k l hlk h₁ h₂ =>
      map_invariantU_eq_zero (mem := hI.mem) hI.row_of_notMem (fun a _ => h a) hlk fun e => ?_,
    hu, hu', ?_, ?_⟩).conj_isUpperTriangular
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e <;>
    · obtain ⟨-, rfl, rfl⟩ := Root.ext_iff.1 e
      simp [crossingRoot, leftStrand, rightStrand] at h₁ h₂
  · have e := map_crossingRow_crossingRoot i ψ
      (f := ⟨farPairRow i j (crossingRoot i), farPairRow_mem _ _ _⟩) (by simp [farPairRow, hne])
    rw [h] at e
    simp only [crossingValue] at e
    simp only [crossingEq, block, Matrix.submatrix, Matrix.of_apply]
    simp only [windowIdx, leftStrand, rightStrand, Fin.val_zero, Fin.val_one, add_zero] at e ⊢
    linear_combination -e
  · have e := map_crossingRow_crossingRoot j ψ
      (f := ⟨farPairRow i j (crossingRoot j), farPairRow_mem _ _ _⟩) (by simp [farPairRow])
    rw [h] at e
    simp only [crossingValue] at e
    simp only [crossingEq, block, Matrix.submatrix, Matrix.of_apply]
    simp only [windowIdx, leftStrand, rightStrand, Fin.val_zero, Fin.val_one, add_zero] at e ⊢
    linear_combination -e

/-- The characters of the generators of the image of two crossings of disjoint pairs of strands. -/
def farPairCharacter (i j : Fin (n - 1)) (a : Root n 2) :
    StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  if a = crossingRoot j then crossingRowCharacter j a else crossingRowCharacter i a

theorem farPairCharacter_mem (i j : Fin (n - 1)) (a : Root n 2) :
    farPairCharacter i j a ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := by
  unfold farPairCharacter
  split_ifs <;> exact crossingRowCharacter_mem _ _

theorem hasWeight_farPairRow (i j : Fin (n - 1)) (a : Root n 2) :
    (configurationSpace n 2).HasWeight
      (muCharacter _ n 2 * (farPairCharacter i j a)⁻¹) (farPairRow i j a) := by
  unfold farPairCharacter farPairRow
  split_ifs <;> exact hasWeight_crossingRow _ _

theorem crossingRowCharacter_scalingElement (i : Fin (n - 1)) (a : Root n 2) (μ : ℂˣ) :
    crossingRowCharacter i a (scalingElement n 2 μ) = μ := by
  unfold crossingRowCharacter unitRowCharacter
  split_ifs <;> simp [scalingElement]

/-- The image of two crossings of disjoint pairs of strands has a stabilisation with the bottom of
their product. -/
theorem exists_isKoszulStabilisation_farPairRow (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsKoszulStabilisation (farPairRow i j) (fun a s => farPairCharacter i j a s)
        (fun s => farBottomCharacter i j s) (lowerCount n + 2) X :=
  let ⟨_, hP⟩ := exists_isInvariantPresentation_farPairRow hij
  (isImageFamily_farPairRow hij).exists_isKoszulStabilisation (farPairCharacter_mem i j)
    (hasWeight_farPairRow i j) (farPair_conj hij) hP (farBottomCharacter_mem i j) _

/-! ### Two adjacent crossings -/

section Window

variable (h : i.val + 1 = j.val)
include h

theorem add_three_le : i.val + 3 ≤ n := by omega

/-- The strands of the window of two adjacent crossings. -/
theorem windowIdx_three :
    windowIdx (add_three_le h) 0 = leftStrand i ∧ windowIdx (add_three_le h) 1 = leftStrand j ∧
      windowIdx (add_three_le h) 1 = rightStrand i ∧
        windowIdx (add_three_le h) 2 = rightStrand j :=
  ⟨Fin.ext rfl, Fin.ext (by simp [windowIdx, leftStrand, h]),
    Fin.ext (by simp [windowIdx, rightStrand]),
    Fin.ext (by simp [windowIdx, rightStrand, ← h, add_assoc])⟩

theorem crossingRoot_ne_outerRoot :
    crossingRoot i ≠ outerRoot h ∧ crossingRoot j ≠ outerRoot h :=
  ⟨fun e => by
    have := congrArg (fun a : Root n 2 => a.col.val) e
    simp [crossingRoot, outerRoot, rightStrand] at this
    omega,
  fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, outerRoot, leftStrand] at this
    omega⟩

omit h in
/-- A root of the window of three strands at `i`. -/
theorem mem_window_roots {P : List (Root n 2)} (h : i.val + 1 = j.val)
    (hP : ∀ a ∈ P, a = crossingRoot i ∨ a = crossingRoot j ∨ a = outerRoot h) {a : Root n 2}
    (ha : a ∈ P) : i.val ≤ a.row ∧ a.col.val < i.val + 3 := by
  rcases hP a ha with rfl | rfl | rfl <;>
    simp [crossingRoot, outerRoot, leftStrand, rightStrand] <;> omega

variable {P : List (Root n 2)} {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
  {mem : ∀ a, row a ∈ (configurationSpace n 2).leftInvariants} {A : Type*} [CommRing A]
  {ψ φ : (configurationSpace n 2).leftInvariants →+* A} {B B' C C' : Matrix (Fin n) (Fin n) A}
  (hP : ∀ a ∈ P, a = crossingRoot i ∨ a = crossingRoot j ∨ a = outerRoot h)
include hP

/-- Where the equations of the unit outside the window vanish, `u` and `u⁻¹` are parabolic for
it. -/
theorem map_invariantU_isParabolic (hrow : ∀ a ∉ P, row a = unitRow a)
    (hz : ∀ a ∈ otherRoots P, ψ ⟨row a, mem a⟩ = 0) :
    IsParabolic i.val 3 ((invariantU n).map ψ) ∧
      IsParabolic i.val 3 ((invariantUInv n).map ψ) := by
  have hU : IsParabolic i.val 3 ((invariantU n).map ψ) :=
    isParabolic_three_iff.2 fun k l hlk h₁ h₂ h₃ =>
      map_invariantU_eq_zero hrow hz hlk fun e => by
        obtain ⟨h₄, h₅⟩ := mem_window_roots h hP e
        have : (l : ℕ) < k := hlk
        simp only at h₄ h₅
        omega
  exact ⟨hU, blockTriangular_of_mul_eq_one hU (map_invariantU_mul_map_invariantUInv ψ).2⟩

/-- Where the equations of the unit outside the window vanish, unipotent changes of the frames act
on its blocks. -/
theorem map_block_eq (hcopy : ∀ a ∈ P, a.copy = 1) (hrow : ∀ a ∉ P, row a = unitRow a)
    (hz : ∀ a ∈ otherRoots P, ψ ⟨row a, mem a⟩ = 0)
    (hB : IsUnipotentPair B B') (hC : IsUnipotentPair C C')
    (hX : (invariantX n).map φ = B * (invariantX n).map ψ * B')
    (hU : (invariantU n).map φ = B * (invariantU n).map ψ * C)
    (hU' : (invariantUInv n).map φ = C' * (invariantUInv n).map ψ * B') :
    block (add_three_le h) ((invariantX n).map φ) =
        block (add_three_le h) B * block (add_three_le h) ((invariantX n).map ψ) *
          block (add_three_le h) B' ∧
      block (add_three_le h) ((invariantU n).map φ) =
        block (add_three_le h) B * block (add_three_le h) ((invariantU n).map ψ) *
          block (add_three_le h) C ∧
      block (add_three_le h) ((invariantUInv n).map φ) =
        block (add_three_le h) C' * block (add_three_le h) ((invariantUInv n).map ψ) *
          block (add_three_le h) B' := by
  obtain ⟨hu, hu'⟩ := map_invariantU_isParabolic h hP hrow hz
  have up := fun {M : Matrix (Fin n) (Fin n) A} (hM : M.IsUpperTriangular) =>
    isParabolic_of_isUpperTriangular hM i.val 3
  have hx := up (map_invariantX_isUpperTriangular hcopy hrow hz)
  refine ⟨?_, ?_, ?_⟩
  · rw [hX, block_mul _ ((up hB.upper).mul hx) (up hB.upper'), block_mul _ (up hB.upper) hx]
  · rw [hU, block_mul _ ((up hB.upper).mul hu) (up hC.upper), block_mul _ (up hB.upper) hu]
  · rw [hU', block_mul _ ((up hC.upper').mul hu') (up hB.upper'), block_mul _ (up hC.upper') hu']

/-- The blocks of `u⁻¹` and `u` are inverse where the equations outside the window vanish. -/
theorem map_block_mul_eq_one (hrow : ∀ a ∉ P, row a = unitRow a)
    (hz : ∀ a ∈ otherRoots P, ψ ⟨row a, mem a⟩ = 0) :
    block (add_three_le h) ((invariantUInv n).map ψ) *
        block (add_three_le h) ((invariantU n).map ψ) = 1 := by
  obtain ⟨hu, hu'⟩ := map_invariantU_isParabolic h hP hrow hz
  rw [← block_mul _ hu' hu, (map_invariantU_mul_map_invariantUInv ψ).2, block_one]

end Window

theorem IsUnipotentPair.block {B B' : Matrix (Fin n) (Fin n) A} (hB : IsUnipotentPair B B')
    {k m : ℕ} (h : k + m ≤ n) :
    IsUnipotentPair (OblomkovRozansky.block h B) (OblomkovRozansky.block h B') where
  upper := block_isUpperTriangular h hB.upper
  upper' := block_isUpperTriangular h hB.upper'
  mul := by
    rw [← block_mul h (isParabolic_of_isUpperTriangular hB.upper k m)
      (isParabolic_of_isUpperTriangular hB.upper' k m), hB.mul, block_one]
  mul' := by
    rw [← block_mul h (isParabolic_of_isUpperTriangular hB.upper' k m)
      (isParabolic_of_isUpperTriangular hB.upper k m), hB.mul', block_one]
  diag a := hB.diag _
  diag' a := hB.diag' _

/-- The second equation of two ascending crossings is that of the block. -/
theorem map_ascendingPairRow_crossingRoot (h : i.val + 1 = j.val)
    (ψ : (configurationSpace n 2).leftInvariants →+* A) :
    ψ ⟨ascendingPairRow i j (crossingRoot j), ascendingPairRow_mem i j _⟩ =
      leftEq (block (add_three_le h) ((invariantX n).map ψ))
        (block (add_three_le h) ((invariantUInv n).map ψ)) := by
  obtain ⟨e0, e1, -, e2⟩ := windowIdx_three h
  rw [show (⟨ascendingPairRow i j (crossingRoot j), ascendingPairRow_mem i j _⟩ :
      (configurationSpace n 2).leftInvariants) =
      invariantUInv n (rightStrand j) (rightStrand j) *
          (invariantX n (rightStrand j) (rightStrand j) -
            invariantX n (leftStrand i) (leftStrand i)) +
        invariantUInv n (rightStrand j) (leftStrand j) *
          invariantX n (leftStrand j) (rightStrand j) +
        invariantUInv n (rightStrand j) (leftStrand i) *
          invariantX n (leftStrand i) (rightStrand j) from
    Subtype.ext (_root_.funext fun z => if_pos rfl)]
  simp [leftEq, block_apply, e0, e1, e2]

/-- The equations of the image of two ascending crossings are an image family. -/
theorem isImageFamily_ascendingPairRow (h : i.val + 1 = j.val) :
    IsImageFamily [crossingRoot i, crossingRoot j] (ascendingPairRow i j) := by
  have hne : crossingRoot i ≠ crossingRoot j := crossingRoot_ne fun e => by omega
  have hrow : ∀ a ∉ [crossingRoot i, crossingRoot j], ascendingPairRow i j a = unitRow a :=
    fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
      exact (_root_.funext fun z => if_neg ha.2).trans (crossingRow_of_ne i ha.1)
  have hcopy : ∀ a ∈ [crossingRoot i, crossingRoot j], a.copy = 1 := by simp [crossingRoot]
  have hP : ∀ a ∈ [crossingRoot i, crossingRoot j],
      a = crossingRoot i ∨ a = crossingRoot j ∨ a = outerRoot h := by simp
  refine ⟨by simpa using hne, hcopy, ?_, hrow, ascendingPairRow_mem i j, ?_⟩
  · intro a ha l k hlk h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    have : (l : ℕ) < k := hlk
    rw [Fin.le_def] at h₁ h₂
    rcases ha with rfl | rfl <;> [left; right] <;>
      refine Root.ext rfl (Fin.ext ?_) (Fin.ext ?_) <;>
      simp [crossingRoot, leftStrand, rightStrand] at h₁ h₂ ⊢ <;> omega
  intro m hm A _ ψ φ B B' C C' hB hC hX hU hU' hz
  have hz' : ∀ a ∈ otherRoots [crossingRoot i, crossingRoot j],
      ψ ⟨ascendingPairRow i j a, ascendingPairRow_mem i j a⟩ = 0 :=
    fun a ha => hz a (List.mem_append_left _ ha)
  match m, hm with
  | 0, _ =>
    refine map_crossingRow_eq (i := i) hcopy hrow ?_ hB hC hX hU hz' (funext fun z => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ne_eq,
        not_true, IsEmpty.forall_iff, true_and]
      intro _
      simp only [crossingRoot, leftStrand, rightStrand, Fin.mk_le_mk]
      omega
    · exact if_neg hne
  | 1, _ =>
    obtain ⟨e0, e1, e1', e2⟩ := windowIdx_three h
    have hf : crossingValue 0 1 (block (add_three_le h) ((invariantX n).map ψ))
        (block (add_three_le h) ((invariantU n).map ψ)) = 0 := by
      have e := map_crossingRow_crossingRoot i ψ
        (f := ⟨ascendingPairRow i j (crossingRoot i), ascendingPairRow_mem i j _⟩)
        (_root_.funext fun z => if_neg hne)
      rw [hz _ (List.mem_append_right _ (by simp))] at e
      simpa [crossingValue, block_apply, e0, e1'] using e.symm
    have h20 : block (add_three_le h) ((invariantU n).map ψ) 2 0 = 0 := by
      rw [block_apply, e0, e2]
      refine map_invariantU_eq_zero hrow hz' (Fin.mk_lt_mk.2 (by omega)) fun e => ?_
      obtain ⟨hn₁, hn₂⟩ := crossingRoot_ne_outerRoot h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      exact e.elim (fun e => hn₁ e.symm) fun e => hn₂ e.symm
    obtain ⟨eX, -, eU'⟩ := map_block_eq h hP hcopy hrow hz' hB hC hX hU hU'
    have hB3 := hB.block (add_three_le h)
    have hC3 := hC.block (add_three_le h)
    have key := leftEq_mul (block_isUpperTriangular (add_three_le h)
      (map_invariantX_isUpperTriangular hcopy hrow hz')) hB3.upper hB3.upper' hB3.mul hB3.mul'
      hC3.upper' h20 (map_block_mul_eq_one h hP hrow hz') hf 1
    rw [one_smul, hB3.diag', hC3.diag', one_mul, one_mul, one_mul] at key
    show φ ⟨ascendingPairRow i j (crossingRoot j), _⟩ =
      ψ ⟨ascendingPairRow i j (crossingRoot j), _⟩
    rw [map_ascendingPairRow_crossingRoot h φ, map_ascendingPairRow_crossingRoot h ψ, eX, eU']
    exact key

/-- Where the equations of two ascending crossings vanish, the conjugate of `X̃` is upper
triangular. -/
theorem ascendingPair_conj (h : i.val + 1 = j.val) (A : Type) [CommRing A]
    (ψ : (configurationSpace n 2).leftInvariants →+* A)
    (hz : ∀ a, ψ ⟨ascendingPairRow i j a, ascendingPairRow_mem i j a⟩ = 0) :
    ((invariantUInv n).map ψ * (invariantX n).map ψ *
      (invariantU n).map ψ).IsUpperTriangular := by
  have hI := isImageFamily_ascendingPairRow h
  have hne : crossingRoot i ≠ crossingRoot j := crossingRoot_ne fun e => by omega
  have hP : ∀ a ∈ [crossingRoot i, crossingRoot j],
      a = crossingRoot i ∨ a = crossingRoot j ∨ a = outerRoot h := by simp
  obtain ⟨e0, e1, e1', e2⟩ := windowIdx_three h
  obtain ⟨hu, hu'⟩ := map_invariantU_mul_map_invariantUInv ψ
  obtain ⟨hpu, hpu'⟩ := map_invariantU_isParabolic (mem := hI.mem) h hP hI.row_of_notMem
    fun a _ => hz a
  have hX := map_invariantX_isUpperTriangular (mem := hI.mem) hI.copy hI.row_of_notMem
    fun a _ => hz a
  have hb' := map_block_mul_eq_one (mem := hI.mem) h hP hI.row_of_notMem fun a _ => hz a
  refine ((isPath_map_iff (add_three_le h) (w := [0, 1]) (by simp) (by simp)).2
    ⟨hX, hpu, hu, hu', isPath_zero_one_iff.2 ⟨block_isUpperTriangular _ hX, mul_eq_one_comm.1 hb',
      hb', ?_, ?_, ?_⟩⟩).conj_isUpperTriangular
  · rw [block_apply, e0, e2]
    refine map_invariantU_eq_zero (mem := hI.mem) hI.row_of_notMem (fun a _ => hz a)
      (Fin.mk_lt_mk.2 (by omega)) fun e => ?_
    obtain ⟨hn₁, hn₂⟩ := crossingRoot_ne_outerRoot h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    exact e.elim (fun e => hn₁ e.symm) fun e => hn₂ e.symm
  · have e := map_crossingRow_crossingRoot i ψ
      (f := ⟨ascendingPairRow i j (crossingRoot i), ascendingPairRow_mem i j _⟩)
      (_root_.funext fun z => if_neg hne)
    rw [hz] at e
    simp only [crossingValue] at e
    simp only [block_apply, e0, e1']
    linear_combination -e
  · exact (map_ascendingPairRow_crossingRoot h ψ).symm.trans (hz _)

/-- The character of the equation of two adjacent crossings at the last strand `k`. -/
def lastStrandCharacter (k : Fin n) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  muCharacter _ n 2 * scaleCharacter _ n 2 ^ 2 * torusEntry _ 0 k * (torusEntry _ 1 k)⁻¹

theorem lastStrandCharacter_mem (k : Fin n) :
    lastStrandCharacter k ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
  mul_mem (mul_mem (mul_mem muCharacter_mem (pow_mem scaleCharacter_mem 2)) (torusEntry_mem _ _))
    (inv_mem (torusEntry_mem _ _))

/-- The torus on `u⁻¹`. -/
theorem transitionInv_strongIncl (s : StrongGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) (k l : Fin n) :
    transitionInv (strongIncl _ n 2 s • z) k l =
      ((s.2.1 1 k * (s.2.1 0 l)⁻¹ : ℂˣ) : ℂ) * transitionInv z k l := by
  have hg : ∀ q, (strongIncl (GL (Fin n) ℂ) n 2 s • z).g q =
      s.1 * z.g q * ((borelDiag (s.2.1 q) : borelSubgroup n) : GL (Fin n) ℂ)⁻¹ := smul_g _ z
  simp only [transitionInv, hg, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
    Units.val_mul]
  rw [← mul_assoc ((z.g 1)⁻¹).val, ← mul_assoc, ← mul_assoc]
  simp only [coe_borelDiag, coe_inv_borelDiag, mul_diagonal, diagonal_mul,
    Matrix.mul_assoc]
  ring

/-- The characters of the generators of the image of two ascending crossings. -/
def ascendingPairCharacter (i j : Fin (n - 1)) (a : Root n 2) :
    StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  if a = crossingRoot j then lastStrandCharacter (rightStrand j) else crossingRowCharacter i a

theorem ascendingPairCharacter_mem (i j : Fin (n - 1)) (a : Root n 2) :
    ascendingPairCharacter i j a ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := by
  unfold ascendingPairCharacter
  split_ifs
  · exact lastStrandCharacter_mem _
  · exact crossingRowCharacter_mem _ _

theorem ascendingPairCharacter_scalingElement (i j : Fin (n - 1)) (a : Root n 2) (μ : ℂˣ) :
    ascendingPairCharacter i j a (scalingElement n 2 μ) = μ := by
  unfold ascendingPairCharacter
  split_ifs
  · simp [lastStrandCharacter, scalingElement]
  · exact crossingRowCharacter_scalingElement _ _ _

theorem hasWeight_ascendingPairRow (i j : Fin (n - 1)) (a : Root n 2) :
    (configurationSpace n 2).HasWeight
      (muCharacter _ n 2 * (ascendingPairCharacter i j a)⁻¹) (ascendingPairRow i j a) := by
  by_cases ha : a = crossingRoot j
  · intro s z
    simp only [ascendingPairCharacter, ascendingPairRow, ha, if_true, lastStrandCharacter,
      framedX_strongIncl, transitionInv_strongIncl, MonoidHom.mul_apply, MonoidHom.inv_apply,
      MonoidHom.pow_apply, muCharacter_apply, scaleCharacter_apply, torusEntry_apply, mul_inv,
      inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
  · rw [show ascendingPairRow i j a = crossingRow i a from _root_.funext fun z => if_neg ha,
      ascendingPairCharacter, if_neg ha]
    exact hasWeight_crossingRow i a

/-- The image of two ascending crossings has a stabilisation with the bottom of their product. -/
theorem exists_isKoszulStabilisation_ascendingPairRow (h : i.val + 1 = j.val) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsKoszulStabilisation (ascendingPairRow i j) (fun a s => ascendingPairCharacter i j a s)
        (fun s => adjacentBottomCharacter i s) (lowerCount n + 2) X :=
  let ⟨_, hP⟩ := exists_isInvariantPresentation_ascendingPairRow h
  (isImageFamily_ascendingPairRow h).exists_isKoszulStabilisation (ascendingPairCharacter_mem i j)
    (hasWeight_ascendingPairRow i j) (ascendingPair_conj h) hP (adjacentBottomCharacter_mem i) _

/-- The corner of `u⁻¹` in the block. -/
theorem map_descendingPairRow (h : i.val + 1 = j.val)
    (ψ : (configurationSpace n 2).leftInvariants →+* A) :
    ψ ⟨descendingPairRow h (outerRoot h), descendingPairRow_mem h _⟩ =
        block (add_three_le h) ((invariantUInv n).map ψ) 2 0 ∧
      ψ ⟨descendingPairRow h (crossingRoot j), descendingPairRow_mem h _⟩ =
        innerEq (block (add_three_le h) ((invariantX n).map ψ))
          (block (add_three_le h) ((invariantUInv n).map ψ)) ∧
      ψ ⟨descendingPairRow h (crossingRoot i), descendingPairRow_mem h _⟩ =
        outerEq (block (add_three_le h) ((invariantX n).map ψ))
          (block (add_three_le h) ((invariantU n).map ψ)) := by
  obtain ⟨e0, e1, -, e2⟩ := windowIdx_three h
  obtain ⟨hio, hjo⟩ := crossingRoot_ne_outerRoot h
  have hij : crossingRoot i ≠ crossingRoot j := crossingRoot_ne fun e => by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show (⟨descendingPairRow h (outerRoot h), descendingPairRow_mem h _⟩ :
        (configurationSpace n 2).leftInvariants) =
        invariantUInv n (rightStrand j) (leftStrand i) from
      Subtype.ext (_root_.funext fun z => by
        simp [descendingPairRow, hio.symm, hjo.symm, invariantUInv])]
    simp [block_apply, e0, e2]
  · rw [show (⟨descendingPairRow h (crossingRoot j), descendingPairRow_mem h _⟩ :
        (configurationSpace n 2).leftInvariants) =
        invariantUInv n (rightStrand j) (rightStrand j) *
            (invariantX n (rightStrand j) (rightStrand j) -
              invariantX n (leftStrand j) (leftStrand j)) +
          invariantUInv n (rightStrand j) (leftStrand j) *
            invariantX n (leftStrand j) (rightStrand j) from
      Subtype.ext (_root_.funext fun z => by
        simp [descendingPairRow, hij.symm, invariantUInv, invariantX])]
    simp [innerEq, block_apply, e1, e2]
  · rw [show (⟨descendingPairRow h (crossingRoot i), descendingPairRow_mem h _⟩ :
        (configurationSpace n 2).leftInvariants) =
        invariantU n (leftStrand i) (leftStrand i) *
            (invariantX n (leftStrand i) (leftStrand i) -
              invariantX n (rightStrand j) (rightStrand j)) +
          invariantU n (leftStrand j) (leftStrand i) *
            invariantX n (leftStrand i) (leftStrand j) +
          invariantU n (rightStrand j) (leftStrand i) *
            invariantX n (leftStrand i) (rightStrand j) from
      Subtype.ext (_root_.funext fun z => by
        simp [descendingPairRow, invariantU, invariantX])]
    simp [outerEq, block_apply, e0, e1, e2]

/-- The equations of the image of two descending crossings are an image family. -/
theorem isImageFamily_descendingPairRow (h : i.val + 1 = j.val) :
    IsImageFamily [outerRoot h, crossingRoot j, crossingRoot i] (descendingPairRow h) := by
  obtain ⟨hio, hjo⟩ := crossingRoot_ne_outerRoot h
  have hij : crossingRoot i ≠ crossingRoot j := crossingRoot_ne fun e => by omega
  have hrow : ∀ a ∉ [outerRoot h, crossingRoot j, crossingRoot i],
      descendingPairRow h a = unitRow a := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    funext z
    simp [descendingPairRow, ha.1, ha.2.1, ha.2.2]
  have hcopy : ∀ a ∈ [outerRoot h, crossingRoot j, crossingRoot i], a.copy = 1 := by
    simp [crossingRoot, outerRoot]
  have hP : ∀ a ∈ [outerRoot h, crossingRoot j, crossingRoot i],
      a = crossingRoot i ∨ a = crossingRoot j ∨ a = outerRoot h := by simp
  refine ⟨by simp [hio.symm, hjo.symm, hij.symm], hcopy, ?_, hrow, descendingPairRow_mem h, ?_⟩
  · intro a ha l k hlk h₁ h₂
    obtain ⟨h₃, h₄⟩ := mem_window_roots h hP ha
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have : (l : ℕ) < k := hlk
    rw [Fin.le_def] at h₁ h₂
    have hl : (l : ℕ) = i.val ∧ (k : ℕ) = i.val + 2 ∨ (l : ℕ) = i.val + 1 ∧ (k : ℕ) = i.val + 2 ∨
        (l : ℕ) = i.val ∧ (k : ℕ) = i.val + 1 := by omega
    rcases hl with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩
    · exact .inl (Root.ext rfl (Fin.ext h₅) (Fin.ext (by simp [outerRoot, rightStrand]; omega)))
    · exact .inr (.inl (Root.ext rfl (Fin.ext (by simp [crossingRoot, leftStrand]; omega))
        (Fin.ext (by simp [crossingRoot, rightStrand]; omega))))
    · exact .inr (.inr (Root.ext rfl (Fin.ext h₅) (Fin.ext h₆)))
  intro m hm A _ ψ φ B B' C C' hB hC hX hU hU' hz
  have hz' : ∀ a ∈ otherRoots [outerRoot h, crossingRoot j, crossingRoot i],
      ψ ⟨descendingPairRow h a, descendingPairRow_mem h a⟩ = 0 :=
    fun a ha => hz a (List.mem_append_left _ ha)
  obtain ⟨eX, eU, eU'⟩ := map_block_eq h hP hcopy hrow hz' hB hC hX hU hU'
  have hB3 := hB.block (add_three_le h)
  have hC3 := hC.block (add_three_le h)
  have hX3 := block_isUpperTriangular (add_three_le h)
    (map_invariantX_isUpperTriangular hcopy hrow hz')
  obtain ⟨r₀, r₁, r₂⟩ := map_descendingPairRow h φ
  obtain ⟨s₀, s₁, s₂⟩ := map_descendingPairRow h ψ
  match m, hm with
  | 0, _ =>
    show φ ⟨descendingPairRow h (outerRoot h), _⟩ = ψ ⟨descendingPairRow h (outerRoot h), _⟩
    rw [r₀, s₀, eU', upper_mul_upper_apply hC3.upper' hB3.upper', hC3.diag', hB3.diag', one_mul,
      mul_one]
    exact fun p q hp hq hne =>
      absurd (Prod.ext (le_antisymm (Fin.le_last p) hp) (le_antisymm hq (Fin.zero_le q))) hne
  | 1, _ =>
    show φ ⟨descendingPairRow h (crossingRoot j), _⟩ = ψ ⟨descendingPairRow h (crossingRoot j), _⟩
    have hm := s₀.symm.trans (hz _ (List.mem_append_right _ (by simp)))
    have key := innerEq_mul hX3 hB3.upper hB3.upper' hB3.mul hB3.mul' hC3.upper' hm 1
    rw [one_smul, hB3.diag', hC3.diag', one_mul, one_mul, one_mul] at key
    rw [r₁, s₁, eX, eU', key]
  | 2, _ =>
    show φ ⟨descendingPairRow h (crossingRoot i), _⟩ = ψ ⟨descendingPairRow h (crossingRoot i), _⟩
    have hm := s₀.symm.trans (hz _ (List.mem_append_right _ (by simp)))
    have hq := s₁.symm.trans (hz _ (List.mem_append_right _ (by simp)))
    have key := outerEq_mul hX3 hB3.upper hB3.upper' hB3.mul hB3.mul' hC3.upper hm
      (map_block_mul_eq_one h hP hrow hz') hq 1
    rw [one_smul, hB3.diag, hC3.diag, one_mul, one_mul, one_mul] at key
    rw [r₂, s₂, eX, eU, key]

/-- Where the equations of two descending crossings vanish, the conjugate of `X̃` is upper
triangular. -/
theorem descendingPair_conj (h : i.val + 1 = j.val) (A : Type) [CommRing A]
    (ψ : (configurationSpace n 2).leftInvariants →+* A)
    (hz : ∀ a, ψ ⟨descendingPairRow h a, descendingPairRow_mem h a⟩ = 0) :
    ((invariantUInv n).map ψ * (invariantX n).map ψ *
      (invariantU n).map ψ).IsUpperTriangular := by
  have hI := isImageFamily_descendingPairRow h
  have hP : ∀ a ∈ [outerRoot h, crossingRoot j, crossingRoot i],
      a = crossingRoot i ∨ a = crossingRoot j ∨ a = outerRoot h := by simp
  obtain ⟨hu, hu'⟩ := map_invariantU_mul_map_invariantUInv ψ
  obtain ⟨hpu, hpu'⟩ := map_invariantU_isParabolic (mem := hI.mem) h hP hI.row_of_notMem
    fun a _ => hz a
  have hX := map_invariantX_isUpperTriangular (mem := hI.mem) hI.copy hI.row_of_notMem
    fun a _ => hz a
  have hb' := map_block_mul_eq_one (mem := hI.mem) h hP hI.row_of_notMem fun a _ => hz a
  obtain ⟨s₀, s₁, s₂⟩ := map_descendingPairRow h ψ
  exact ((isPath_map_iff (add_three_le h) (w := [1, 0]) (by simp) (by simp)).2
    ⟨hX, hpu, hu, hu', isPath_one_zero_iff.2 ⟨block_isUpperTriangular _ hX, mul_eq_one_comm.1 hb',
      hb', s₀.symm.trans (hz _), s₁.symm.trans (hz _), s₂.symm.trans (hz _)⟩⟩).conj_isUpperTriangular

/-- The characters of the generators of the image of two descending crossings. -/
def descendingPairCharacter (h : i.val + 1 = j.val) (a : Root n 2) :
    StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  if a = crossingRoot i then crossingRowCharacter i a
  else if a = crossingRoot j then lastStrandCharacter (rightStrand j)
  else if a = outerRoot h then
    muCharacter _ n 2 * torusEntry _ 0 (leftStrand i) * (torusEntry _ 1 (rightStrand j))⁻¹
  else unitRowCharacter a

theorem descendingPairCharacter_mem (h : i.val + 1 = j.val) (a : Root n 2) :
    descendingPairCharacter h a ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := by
  unfold descendingPairCharacter
  split_ifs
  · exact crossingRowCharacter_mem _ _
  · exact lastStrandCharacter_mem _
  · exact mul_mem (mul_mem muCharacter_mem (torusEntry_mem _ _)) (inv_mem (torusEntry_mem _ _))
  · exact unitRowCharacter_mem a

theorem descendingPairCharacter_scalingElement (h : i.val + 1 = j.val) (a : Root n 2) (μ : ℂˣ) :
    descendingPairCharacter h a (scalingElement n 2 μ) = μ := by
  unfold descendingPairCharacter
  split_ifs
  · exact crossingRowCharacter_scalingElement _ _ _
  · simp [lastStrandCharacter, scalingElement]
  · simp [scalingElement]
  · unfold unitRowCharacter
    split_ifs <;> simp [scalingElement]

theorem hasWeight_descendingPairRow (h : i.val + 1 = j.val) (a : Root n 2) :
    (configurationSpace n 2).HasWeight
      (muCharacter _ n 2 * (descendingPairCharacter h a)⁻¹) (descendingPairRow h a) := by
  intro s z
  unfold descendingPairCharacter descendingPairRow
  split_ifs with h₁ h₂ h₃
  · simp only [h₁, crossingRowCharacter, if_true, transition_strongIncl, framedX_strongIncl,
      MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, muCharacter_apply,
      scaleCharacter_apply, torusEntry_apply, mul_inv, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
  · simp only [lastStrandCharacter, framedX_strongIncl, transitionInv_strongIncl,
      MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, muCharacter_apply,
      scaleCharacter_apply, torusEntry_apply, mul_inv, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
  · simp only [transitionInv_strongIncl, MonoidHom.mul_apply, MonoidHom.inv_apply,
      muCharacter_apply, torusEntry_apply, mul_inv, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp
  · exact hasWeight_unitRow a s z

/-- The image of two descending crossings has a stabilisation with the bottom of their product. -/
theorem exists_isKoszulStabilisation_descendingPairRow (h : i.val + 1 = j.val) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsKoszulStabilisation (descendingPairRow h) (fun a s => descendingPairCharacter h a s)
        (fun s => adjacentBottomCharacter i s) (lowerCount n + 2) X :=
  let ⟨_, hP⟩ := exists_isInvariantPresentation_descendingPairRow h
  (isImageFamily_descendingPairRow h).exists_isKoszulStabilisation (descendingPairCharacter_mem h)
    (hasWeight_descendingPairRow h) (descendingPair_conj h) hP (adjacentBottomCharacter_mem i) _

end OblomkovRozansky
