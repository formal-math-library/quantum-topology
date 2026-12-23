/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ParabolicCubic
import Canon.Lemmas.OblomkovRozansky.PathLocus

/-!
# The equations of the images of two crossings

On any number of strands the paths of two crossings are the upper triangular matrices and the
invertible ones that are parabolic for the strands involved with two equations, one for each
crossing, and for adjacent crossings the last one first a third equation.  So the image of two
crossings is the common zeros of the equations of `OblomkovRozansky.farPairRow`,
`OblomkovRozansky.ascendingPairRow`, `OblomkovRozansky.descendingPairRow`, which are invariant
functions.

## Main results

* `OblomkovRozansky.isPath_far_iff`, `OblomkovRozansky.isPath_one_zero_iff`: the paths of two
  crossings.
* `OblomkovRozansky.mem_pathLocus_iff_farPairRow`,
  `OblomkovRozansky.mem_pathLocus_iff_ascendingPairRow`,
  `OblomkovRozansky.mem_pathLocus_iff_descendingPairRow`: the loci.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The paths along `1 0` on three strands are the solutions of three equations. -/
theorem isPath_one_zero_iff {X c c' : Matrix (Fin 3) (Fin 3) A} :
    IsPath [1, 0] X c c' ↔ X.IsUpperTriangular ∧ c * c' = 1 ∧ c' * c = 1 ∧ c' 2 0 = 0 ∧
      c' 2 2 * (X 2 2 - X 1 1) + c' 2 1 * X 1 2 = 0 ∧
      c 0 0 * (X 0 0 - X 2 2) + c 1 0 * X 0 1 + c 2 0 * X 0 2 = 0 := by
  constructor
  · intro h
    have h' : IsPath [0, 1] (reflect X) (reflect c') (reflect c) := by simpa using h.reflect_three
    obtain ⟨-, -, -, h₁, h₂, h₃⟩ := isPath_zero_one_iff.1 h'
    refine ⟨h.upper, h.mul_eq_one.1, h.mul_eq_one.2, by simpa [reflect] using h₁, ?_, ?_⟩
    · simp [reflect] at h₂
      linear_combination h₂
    · simp [reflect] at h₃
      linear_combination h₃
  · rintro ⟨hX, hc, hc', h₁, h₂, h₃⟩
    obtain ⟨X10, X20, X21⟩ := isUpperTriangular_iff_three.1 hX
    have h : IsPath [0, 1] (reflect X) (reflect c') (reflect c) := by
      refine isPath_zero_one_iff.2 ⟨isUpperTriangular_iff_three.2 ⟨X21, X20, X10⟩, ?_, ?_,
        by simpa [reflect] using h₁, ?_, ?_⟩
      · rw [← reflect_mul, hc, reflect_one]
      · rw [← reflect_mul, hc', reflect_one]
      · simp [reflect]
        linear_combination h₂
      · simp [reflect]
        linear_combination h₃
    simpa [reflect_reflect] using h.reflect_three

section Far

variable {i j : ℕ}

/-- Being block triangular for two disjoint windows of two strands. -/
theorem blockTriangular_pair_iff (hij : i + 2 ≤ j ∨ j + 2 ≤ i) {M : Matrix (Fin n) (Fin n) A} :
    (M.BlockTriangular fun k : Fin n => window i 2 (window j 2 k)) ↔ ∀ k l : Fin n, l < k →
      ¬(k.val = i + 1 ∧ l.val = i) → ¬(k.val = j + 1 ∧ l.val = j) → M k l = 0 := by
  refine ⟨fun h k l hlk hi hj => h ?_, fun h k l hkl => h k l ?_ ?_ ?_⟩
  · have : (l : ℕ) < k := hlk
    simp only [window]
    split_ifs <;> omega
  all_goals
    simp only [window, Fin.lt_def] at hkl ⊢
    split_ifs at hkl <;> omega

/-- The windows of the two crossings separate the blocks. -/
theorem pairWindow_separated (hij : i + 2 ≤ j ∨ j + 2 ≤ i) {l : ℕ} (hl : l + 2 ≤ n)
    (hl' : l = i ∨ l = j) (x : Fin n) (a : Fin 2) :
    ((x : ℕ) < l → window i 2 (window j 2 x) < window i 2 (window j 2 (windowIdx hl a))) ∧
      (l + 2 ≤ x → window i 2 (window j 2 (windowIdx hl a)) < window i 2 (window j 2 x)) := by
  have := a.2
  have hval : ((windowIdx hl a : Fin n) : ℕ) = l + a := rfl
  have key : window i 2 (window j 2 (windowIdx hl a)) = l := by
    rw [hval]
    rcases hl' with rfl | rfl
    · rw [show window j 2 (l + a) = l + a from if_neg (by omega)]
      exact if_pos (by omega)
    · rw [show window l 2 (l + a) = l from if_pos (by omega)]
      exact if_neg (by omega)
  rw [key]
  unfold window
  constructor <;> intro hx <;> split_ifs <;> omega

/-- The crossing parabolic for one window is block triangular for two. -/
theorem IsParabolic.blockTriangular_pair (hij : i + 2 ≤ j ∨ j + 2 ≤ i) {l : ℕ} (hl : l = i ∨ l = j)
    {M : Matrix (Fin n) (Fin n) A} (hM : IsParabolic l 2 M) :
    M.BlockTriangular fun k : Fin n => window i 2 (window j 2 k) :=
  (blockTriangular_pair_iff hij).2 fun k x hxk hi hj => hM (window_lt_window hxk (by
    have : (x : ℕ) < k := hxk
    rcases hl with rfl | rfl <;> omega))

/-- The first crossing of a path of two crossings in disjoint windows satisfies its equation with
the product. -/
theorem crossingEq_block_of_isPath {X c c' : Matrix (Fin n) (Fin n) A}
    (hij : i + 2 ≤ j ∨ j + 2 ≤ i) (h : IsPath [i, j] X c c') (hi : i + 2 ≤ n) :
    c.BlockTriangular (fun k : Fin n => window i 2 (window j 2 k)) ∧
      crossingEq (block hi X) (block hi c) = 0 := by
  cases h with
  | @cons _ _ _ g g' d d' hg hrest =>
  cases hrest with
  | @cons _ _ _ k k' e e' hk hnil =>
  cases hnil
  rw [Matrix.mul_one]
  have hg₂ := hg.parabolic.blockTriangular_pair hij (.inl rfl)
  have hk₂ := hk.parabolic.blockTriangular_pair hij (.inr rfl)
  refine ⟨hg₂.mul hk₂, ?_⟩
  have hoff : block hi k 1 0 = 0 := by
    refine hk.parabolic (window_lt_window (by simp [windowIdx]) ?_)
    simp [windowIdx]
    omega
  rw [block_mul_of_blockTriangular hi (pairWindow_separated hij hi (.inl rfl)) hg₂ hk₂,
    crossingEq_mul_right _ _ _ hoff, hg.eqn, mul_zero]

/-- **The paths of two crossings of disjoint pairs of strands**: one equation for each. -/
theorem isPath_far_iff {X c c' : Matrix (Fin n) (Fin n) A} (hi : i + 2 ≤ n) (hj : j + 2 ≤ n)
    (hij : i + 2 ≤ j ∨ j + 2 ≤ i) :
    IsPath [i, j] X c c' ↔ X.IsUpperTriangular ∧
      (c.BlockTriangular fun k : Fin n => window i 2 (window j 2 k)) ∧ c * c' = 1 ∧ c' * c = 1 ∧
      crossingEq (block hi X) (block hi c) = 0 ∧ crossingEq (block hj X) (block hj c) = 0 := by
  constructor
  · intro h
    exact ⟨h.upper, (crossingEq_block_of_isPath hij h hi).1, h.mul_eq_one.1, h.mul_eq_one.2,
      (crossingEq_block_of_isPath hij h hi).2,
      (crossingEq_block_of_isPath hij.symm (h.far_comm hij) hj).2⟩
  rintro ⟨hX, hc, hcc, hcc', he₁, he₂⟩
  have bi := fun {M N : Matrix (Fin n) (Fin n) A} => block_mul_of_blockTriangular (M := M)
    (N := N) hi (pairWindow_separated hij hi (.inl rfl))
  have bj := fun {M N : Matrix (Fin n) (Fin n) A} => block_mul_of_blockTriangular (M := M)
    (N := N) hj (pairWindow_separated hij hj (.inr rfl))
  have hc' := blockTriangular_of_mul_eq_one hc hcc'
  set p : Matrix (Fin n) (Fin n) A := embedWindow i (block hi c)
  set p' : Matrix (Fin n) (Fin n) A := embedWindow i (block hi c')
  have hb : block hi c * block hi c' = 1 := by rw [← bi hc hc', hcc, block_one]
  have hpp : p * p' = 1 := embedWindow_mul_eq_one hi hb
  have hpp' : p' * p = 1 := mul_eq_one_comm.1 hpp
  have hfirst : IsCrossing i X p p' :=
    ⟨hi, hX, hpp, hpp', isParabolic_embedWindow _, by rw [block_embedWindow]; exact he₁⟩
  have hp' : p'.BlockTriangular fun k : Fin n => window i 2 (window j 2 k) :=
    hfirst.parabolic'.blockTriangular_pair hij (.inl rfl)
  have hp : p.BlockTriangular fun k : Fin n => window i 2 (window j 2 k) :=
    hfirst.parabolic.blockTriangular_pair hij (.inl rfl)
  have hq := hp'.mul hc
  have hqi : block hi (p' * c) = 1 := by
    rw [bi hp' hc, block_embedWindow, mul_eq_one_comm.1 hb]
  have hsecond : IsCrossing j (p' * X * p) (p' * c) (c' * p) := by
    have hXu : X.BlockTriangular fun k : Fin n => window i 2 (window j 2 k) :=
      (isParabolic_of_isUpperTriangular hX i 2).blockTriangular_pair hij (.inl rfl)
    refine ⟨hj, hfirst.conj_isUpperTriangular, ?_, ?_, fun x y hxy => ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c, hcc, Matrix.one_mul, hpp']
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc p, hpp, Matrix.one_mul, hcc']
    · have hlt : (y : ℕ) < x := lt_of_not_ge fun h => (window_monotone j 2 h).not_gt hxy
      by_cases h : x.val = i + 1 ∧ y.val = i
      · obtain ⟨rfl, rfl⟩ : x = windowIdx hi 1 ∧ y = windowIdx hi 0 :=
          ⟨Fin.ext (by simp [windowIdx, h.1]), Fin.ext (by simp [windowIdx, h.2])⟩
        exact congrFun (congrFun hqi 1) 0
      · exact (blockTriangular_pair_iff hij).1 hq x y hlt h fun h' => by
          simp [window, h'.1, h'.2] at hxy
    · rw [bj (hp'.mul hXu) hp, bj hp' hXu, bj hp' hc,
        block_embedWindow_of_disjoint hj hij.symm, block_embedWindow_of_disjoint hj hij.symm,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      exact he₂
  have := IsPath.cons hfirst (.cons hsecond (.nil hsecond.conj_isUpperTriangular))
  simp only [Matrix.mul_one, Matrix.one_mul] at this
  rwa [← Matrix.mul_assoc p, hpp, Matrix.one_mul, Matrix.mul_assoc c', hpp, Matrix.mul_one] at this

end Far

/-! ### The loci in `𝒳_2` -/

variable {i j : Fin (n - 1)}

theorem transition_mul_transitionInv (z : (configurationSpace n 2).Point) :
    transition z * transitionInv z = 1 :=
  mul_eq_one_comm.1 (transitionInv_mul_transition z)

theorem farPairRow_mem (i j : Fin (n - 1)) (a : Root n 2) :
    farPairRow i j a ∈ (configurationSpace n 2).leftInvariants := by
  by_cases h : a = crossingRoot j <;> simp only [farPairRow, h, if_true, if_false] <;>
    exact crossingRow_mem _ _

theorem ascendingPairRow_mem (i j : Fin (n - 1)) (a : Root n 2) :
    ascendingPairRow i j a ∈ (configurationSpace n 2).leftInvariants := by
  by_cases h : a = crossingRoot j
  · rw [show ascendingPairRow i j a = _ from _root_.funext fun z => if_pos h]
    exact add_mem (add_mem (mul_mem (transitionInv_mem _ _)
      (sub_mem (framedX_mem _ _) (framedX_mem _ _)))
      (mul_mem (transitionInv_mem _ _) (framedX_mem _ _)))
      (mul_mem (transitionInv_mem _ _) (framedX_mem _ _))
  · rw [show ascendingPairRow i j a = crossingRow i a from _root_.funext fun z => if_neg h]
    exact crossingRow_mem i a

theorem descendingPairRow_mem (h : i.val + 1 = j.val) (a : Root n 2) :
    descendingPairRow h a ∈ (configurationSpace n 2).leftInvariants := by
  unfold descendingPairRow
  split_ifs
  · exact add_mem (add_mem (mul_mem (transition_mem _ _)
      (sub_mem (framedX_mem _ _) (framedX_mem _ _)))
      (mul_mem (transition_mem _ _) (framedX_mem _ _)))
      (mul_mem (transition_mem _ _) (framedX_mem _ _))
  · exact add_mem (mul_mem (transitionInv_mem _ _) (sub_mem (framedX_mem _ _) (framedX_mem _ _)))
      (mul_mem (transitionInv_mem _ _) (framedX_mem _ _))
  · exact transitionInv_mem _ _
  · exact unitRow_mem a

/-- Rows that are equations of the unit outside the second copy say that `X̃` is upper
triangular. -/
theorem framedX_isUpperTriangular {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
    (hrow : ∀ a : Root n 2, a.copy = 0 → row a = unitRow a) {z : (configurationSpace n 2).Point}
    (hz : ∀ a, row a z = 0) : (framedX z).IsUpperTriangular := fun k l hlk => by
  simpa [hrow ⟨0, l, k, hlk⟩ rfl, unitRow] using hz ⟨0, l, k, hlk⟩

/-- The window of three strands at `i` is zero below the diagonal outside its three entries. -/
theorem isParabolic_three_iff {i : ℕ} {M : Matrix (Fin n) (Fin n) A} :
    IsParabolic i 3 M ↔ ∀ k l : Fin n, l < k → ¬(k.val = i + 1 ∧ l.val = i) →
      ¬(k.val = i + 2 ∧ l.val = i + 1) → ¬(k.val = i + 2 ∧ l.val = i) → M k l = 0 := by
  refine ⟨fun h k l hlk h₁ h₂ h₃ => h ?_, fun h k l hkl => h k l ?_ ?_ ?_ ?_⟩
  · have : (l : ℕ) < k := hlk
    simp only [window]
    split_ifs <;> omega
  all_goals
    simp only [window, Fin.lt_def] at hkl ⊢
    split_ifs at hkl <;> omega

theorem farPairRow_of_ne {a : Root n 2} (h₁ : a ≠ crossingRoot i) (h₂ : a ≠ crossingRoot j) :
    farPairRow i j a = unitRow a :=
  _root_.funext fun z => by rw [farPairRow, if_neg h₂, crossingRow_of_ne i h₁]

/-- The image of two crossings of disjoint pairs of strands is cut out by their equations. -/
theorem mem_pathLocus_iff_farPairRow (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    {z : (configurationSpace n 2).Point} :
    z ∈ pathLocus i.val [j.val] ↔ ∀ a, farPairRow i j a z = 0 := by
  have hi : i.val + 2 ≤ n := by omega
  have hj : j.val + 2 ≤ n := by omega
  have hne : crossingRoot i ≠ crossingRoot j := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, leftStrand] at this
    omega
  have he : ∀ l : Fin (n - 1), ∀ hl : l.val + 2 ≤ n, crossingEq (block hl (framedX z))
      (block hl (transition z)) = crossingRow l (crossingRoot l) z := fun l hl => by
    rw [crossingRow_crossingRoot]
    show (framedX z (leftStrand l) (leftStrand l) - framedX z (rightStrand l) (rightStrand l)) *
        transition z (leftStrand l) (leftStrand l) +
      framedX z (leftStrand l) (rightStrand l) * transition z (rightStrand l) (leftStrand l) = _
    ring
  rw [mem_pathLocus, isPath_far_iff hi hj hij, blockTriangular_pair_iff hij, he, he]
  constructor
  · rintro ⟨hX, hu, -, -, h₁, h₂⟩ a
    by_cases hai : a = crossingRoot i
    · subst hai
      rw [farPairRow, if_neg hne]
      exact h₁
    by_cases haj : a = crossingRoot j
    · subst haj
      rw [farPairRow, if_pos rfl]
      exact h₂
    rw [farPairRow_of_ne hai haj, unitRow]
    split_ifs with hc
    · exact hX a.row_lt_col
    · refine hu _ _ a.row_lt_col (fun e => hai ?_) fun e => haj ?_ <;>
        exact Root.ext (Fin.eq_one_of_ne_zero _ hc) (Fin.ext e.2) (Fin.ext e.1)
  · intro h
    refine ⟨framedX_isUpperTriangular (fun a ha => farPairRow_of_ne (fun e => ?_) fun e => ?_) h,
      fun k l hlk h₁ h₂ => ?_, transition_mul_transitionInv z, transitionInv_mul_transition z,
      by simpa [farPairRow, hne] using h (crossingRoot i),
      by simpa [farPairRow] using h (crossingRoot j)⟩
    · simp [e, crossingRoot] at ha
    · simp [e, crossingRoot] at ha
    · have := h ⟨1, l, k, hlk⟩
      rw [farPairRow_of_ne (fun e => h₁ ?_) (fun e => h₂ ?_), unitRow] at this
      · simpa using this
      all_goals
        obtain ⟨-, e₁, e₂⟩ := Root.ext_iff.1 e
        exact ⟨congrArg Fin.val e₂, congrArg Fin.val e₁⟩

/-- The image of the crossings of `i, i + 1` and then of `i + 1, i + 2` is cut out by its
equations. -/
theorem mem_pathLocus_iff_ascendingPairRow (h : i.val + 1 = j.val)
    {z : (configurationSpace n 2).Point} :
    z ∈ pathLocus i.val [j.val] ↔ ∀ a, ascendingPairRow i j a z = 0 := by
  have h3 : i.val + 3 ≤ n := by omega
  have hw : [i.val, j.val] = [0, 1].map (i.val + ·) := by simp [h]
  have e0 : windowIdx h3 0 = leftStrand i := Fin.ext rfl
  have e1 : windowIdx h3 1 = leftStrand j := Fin.ext (by simp [windowIdx, leftStrand, h])
  have e1' : windowIdx h3 1 = rightStrand i := Fin.ext (by simp [windowIdx, rightStrand])
  have e2 : windowIdx h3 2 = rightStrand j :=
    Fin.ext (by simp [windowIdx, rightStrand, ← h, add_assoc])
  have hne : crossingRoot i ≠ crossingRoot j := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, leftStrand] at this
    omega
  rw [mem_pathLocus, hw, isPath_map_iff h3 (by simp) (by simp), isPath_zero_one_iff,
    isParabolic_three_iff]
  have hf : (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand i) (rightStrand i)) *
      transition z (leftStrand i) (leftStrand i) +
      framedX z (leftStrand i) (rightStrand i) * transition z (rightStrand i) (leftStrand i) =
        ascendingPairRow i j (crossingRoot i) z := by
    rw [ascendingPairRow, if_neg hne, crossingRow_crossingRoot]
    ring
  have hg : transitionInv z (rightStrand j) (rightStrand j) *
      (framedX z (rightStrand j) (rightStrand j) - framedX z (leftStrand i) (leftStrand i)) +
      transitionInv z (rightStrand j) (leftStrand j) * framedX z (leftStrand j) (rightStrand j) +
      transitionInv z (rightStrand j) (leftStrand i) * framedX z (leftStrand i) (rightStrand j) =
        ascendingPairRow i j (crossingRoot j) z := by
    rw [ascendingPairRow, if_pos rfl]
  constructor
  · rintro ⟨hX, hu, -, -, -, -, -, h20, hfz, hgz⟩ a
    by_cases hai : a = crossingRoot i
    · subst hai
      simp only [block_apply, e0, e1'] at hfz
      rw [← hf]
      exact hfz
    by_cases haj : a = crossingRoot j
    · subst haj
      simp only [block_apply, e0, e1, e2] at hgz
      rw [← hg]
      exact hgz
    rw [ascendingPairRow, if_neg haj, crossingRow_of_ne i hai, unitRow]
    split_ifs with hc
    · exact hX a.row_lt_col
    by_cases hout : a.col.val = i.val + 2 ∧ a.row.val = i.val
    · obtain ⟨hcol, hrow⟩ : a.col = rightStrand j ∧ a.row = leftStrand i :=
        ⟨Fin.ext (by simp [rightStrand]; omega), Fin.ext hout.2⟩
      rw [hcol, hrow]
      simpa [block_apply, e0, e2] using h20
    · refine hu _ _ a.row_lt_col (fun e => hai ?_) (fun e => haj ?_) hout <;>
        refine Root.ext (Fin.eq_one_of_ne_zero _ hc) (Fin.ext ?_) (Fin.ext ?_) <;>
        simp [crossingRoot, leftStrand, rightStrand] <;> omega
  · intro hz
    have hX := framedX_isUpperTriangular (fun a (ha : a.copy = 0) => by
      funext w
      rw [ascendingPairRow, if_neg (fun e => by simp [e, crossingRoot] at ha),
        crossingRow_of_ne i fun e => by simp [e, crossingRoot] at ha]) hz
    have hu : ∀ k l : Fin n, l < k → ¬(k.val = i.val + 1 ∧ l.val = i.val) →
        ¬(k.val = i.val + 2 ∧ l.val = i.val + 1) → transition z k l = 0 := by
      intro k l hlk h₁ h₂
      have := hz ⟨1, l, k, hlk⟩
      rw [ascendingPairRow, if_neg (fun e => h₂ ?_), crossingRow_of_ne i (fun e => h₁ ?_),
        unitRow, if_neg (by simp)] at this
      · exact this
      all_goals
        obtain ⟨-, rfl, rfl⟩ := Root.ext_iff.1 e
        simp [crossingRoot, leftStrand, rightStrand] <;> omega
    have hu3 : IsParabolic i.val 3 (transition z) :=
      isParabolic_three_iff.2 fun k l hlk h₁ h₂ _ => hu k l hlk h₁ h₂
    have hv3 : IsParabolic i.val 3 (transitionInv z) :=
      blockTriangular_of_mul_eq_one hu3 (transitionInv_mul_transition z)
    refine ⟨hX, fun k l hlk h₁ h₂ _ => hu k l hlk h₁ h₂, transition_mul_transitionInv z,
      transitionInv_mul_transition z, block_isUpperTriangular h3 hX, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← block_mul h3 hu3 hv3, transition_mul_transitionInv, block_one]
    · rw [← block_mul h3 hv3 hu3, transitionInv_mul_transition, block_one]
    · simp only [block_apply, e0, e2]
      exact hu _ _ (Fin.mk_lt_mk.2 (by omega)) (by simp [rightStrand]; omega)
        (by simp [leftStrand])
    · simp only [block_apply, e0, e1']
      rw [hf]
      exact hz _
    · simp only [block_apply, e0, e1, e2]
      rw [hg]
      exact hz _

/-- The image of the crossings of `i, i + 1` and then of `i + 1, i + 2` is closed. -/
theorem isClosedLocus_ascendingPair (h : i.val + 1 = j.val) :
    (configurationSpace n 2).IsClosedLocus (pathLocus i.val [j.val]) := fun _ hz =>
  (mem_pathLocus_iff_ascendingPairRow h).2 fun a => hz _ (ascendingPairRow_mem i j a).1
    fun _ hy => (mem_pathLocus_iff_ascendingPairRow h).1 hy a

/-- The image of the crossings of `i + 1, i + 2` and then of `i, i + 1` is cut out by its
equations. -/
theorem mem_pathLocus_iff_descendingPairRow (h : i.val + 1 = j.val)
    {z : (configurationSpace n 2).Point} :
    z ∈ pathLocus j.val [i.val] ↔ ∀ a, descendingPairRow h a z = 0 := by
  have h3 : i.val + 3 ≤ n := by omega
  have hw : [j.val, i.val] = [1, 0].map (i.val + ·) := by simp [h]
  have e0 : windowIdx h3 0 = leftStrand i := Fin.ext rfl
  have e1 : windowIdx h3 1 = leftStrand j := Fin.ext (by simp [windowIdx, leftStrand, h])
  have e2 : windowIdx h3 2 = rightStrand j :=
    Fin.ext (by simp [windowIdx, rightStrand, ← h, add_assoc])
  have hij : crossingRoot i ≠ crossingRoot j := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, leftStrand] at this
    omega
  have hio : crossingRoot i ≠ outerRoot h := fun e => by
    have := congrArg (fun a : Root n 2 => a.col.val) e
    simp [crossingRoot, outerRoot, rightStrand] at this
    omega
  have hjo : crossingRoot j ≠ outerRoot h := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, outerRoot, leftStrand] at this
    omega
  rw [mem_pathLocus, hw, isPath_map_iff h3 (by simp) (by simp), isPath_one_zero_iff,
    isParabolic_three_iff]
  constructor
  · rintro ⟨hX, hu, -, -, -, -, -, h20, hq, hf⟩ a
    simp only [block_apply, e0, e1, e2] at h20 hq hf
    by_cases hai : a = crossingRoot i
    · rw [descendingPairRow, if_pos hai]
      exact hf
    by_cases haj : a = crossingRoot j
    · rw [descendingPairRow, if_neg hai, if_pos haj]
      exact hq
    by_cases hao : a = outerRoot h
    · rw [descendingPairRow, if_neg hai, if_neg haj, if_pos hao]
      exact h20
    rw [descendingPairRow, if_neg hai, if_neg haj, if_neg hao, unitRow]
    split_ifs with hc
    · exact hX a.row_lt_col
    · refine hu _ _ a.row_lt_col (fun e => hai ?_) (fun e => haj ?_) fun e => hao ?_ <;>
        refine Root.ext (Fin.eq_one_of_ne_zero _ hc) (Fin.ext ?_) (Fin.ext ?_) <;>
        simp [crossingRoot, outerRoot, leftStrand, rightStrand] <;> omega
  · intro hz
    have hX := framedX_isUpperTriangular (fun a (ha : a.copy = 0) => by
      funext w
      rw [descendingPairRow, if_neg (fun e => by simp [e, crossingRoot] at ha),
        if_neg (fun e => by simp [e, crossingRoot] at ha),
        if_neg fun e => by simp [e, outerRoot] at ha]) hz
    have hu : IsParabolic i.val 3 (transition z) :=
      isParabolic_three_iff.2 fun k l hlk h₁ h₂ h₃ => by
        have := hz ⟨1, l, k, hlk⟩
        rw [descendingPairRow, if_neg (fun e => h₁ ?_), if_neg (fun e => h₂ ?_),
          if_neg (fun e => h₃ ?_), unitRow, if_neg (by simp)] at this
        · exact this
        all_goals
          obtain ⟨-, rfl, rfl⟩ := Root.ext_iff.1 e
          simp [crossingRoot, outerRoot, leftStrand, rightStrand] <;> omega
    have hv := blockTriangular_of_mul_eq_one hu (transitionInv_mul_transition z)
    refine ⟨hX, isParabolic_three_iff.1 hu, transition_mul_transitionInv z,
      transitionInv_mul_transition z, block_isUpperTriangular h3 hX, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← block_mul h3 hu hv, transition_mul_transitionInv, block_one]
    · rw [← block_mul h3 hv hu, transitionInv_mul_transition, block_one]
    · simpa [block_apply, e0, e2, descendingPairRow, hio.symm, hjo.symm] using hz (outerRoot h)
    · simpa [block_apply, e1, e2, descendingPairRow, hij.symm] using hz (crossingRoot j)
    · simpa [block_apply, e0, e1, e2, descendingPairRow] using hz (crossingRoot i)

/-- The image of the crossings of `i + 1, i + 2` and then of `i, i + 1` is closed. -/
theorem isClosedLocus_descendingPair (h : i.val + 1 = j.val) :
    (configurationSpace n 2).IsClosedLocus (pathLocus j.val [i.val]) := fun _ hz =>
  (mem_pathLocus_iff_descendingPairRow h).2 fun a => hz _ (descendingPairRow_mem h a).1
    fun _ hy => (mem_pathLocus_iff_descendingPairRow h).1 hy a

end OblomkovRozansky
