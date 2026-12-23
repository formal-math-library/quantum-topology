/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.LocusPresentations
import Canon.Lemmas.OblomkovRozansky.Parabolic

/-!
# The section of a crossing

On the graph closure of a crossing the part `(x̃_ii - x̃_jj, x̃_ij)` of `X̃` on the two strands is a
multiple `(-u_ji, u_ii)` of the first column of the block of `u`, and the multiple `σ` is a regular
semi-invariant function. Conjugation by `u` exchanges the diagonal entries and makes the entry above
them `σ u_jj`, so the equation of a second crossing of the same strands is `σ` times the entry below
the diagonal of the product.

## Main definitions

* `OblomkovRozansky.strandBlock`: the block of two adjacent strands.
* `OblomkovRozansky.crossingSection`: the multiple `σ`.

## Main results

* `OblomkovRozansky.framedX_eq_crossingSection_mul`: the two entries are multiples.
* `OblomkovRozansky.crossingSection_smul`: the weight of `σ`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

section Block

variable {A : Type*} [CommRing A] {n : ℕ} (i : Fin (n - 1))

theorem crossing_add_two_le : (i : ℕ) + 2 ≤ n := by omega

/-- The block of the strands `i` and `i + 1`. -/
def strandBlock (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin 2) (Fin 2) A :=
  block (crossing_add_two_le i) M

variable {i}

omit [CommRing A] in
theorem strandBlock_apply (M : Matrix (Fin n) (Fin n) A) (a b : Fin 2) :
    strandBlock i M a b =
      M (![leftStrand i, rightStrand i] a) (![leftStrand i, rightStrand i] b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The parabolic of the two strands, entry by entry. -/
theorem isParabolic_two_iff {M : Matrix (Fin n) (Fin n) A} :
    IsParabolic i 2 M ↔
      ∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) → M k l = 0 := by
  refine ⟨fun h k l hlk hne => h (window_lt_window hlk fun e => hne ?_), fun h k l hlk => ?_⟩
  · have hlk' : (l : ℕ) < k := hlk
    exact Prod.ext (Fin.ext (show (k : ℕ) = i + 1 by omega)) (Fin.ext (show (l : ℕ) = i by omega))
  · refine h k l (lt_of_not_ge fun hge => (window_monotone (i : ℕ) 2 hge).not_gt hlk) fun e => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp [window, leftStrand, rightStrand] at hlk

theorem strandBlock_mul {M N : Matrix (Fin n) (Fin n) A} (hM : IsParabolic i 2 M)
    (hN : IsParabolic i 2 N) : strandBlock i (M * N) = strandBlock i M * strandBlock i N :=
  block_mul _ hM hN

theorem strandBlock_mul_eq_one {M N : Matrix (Fin n) (Fin n) A} (hM : IsParabolic i 2 M)
    (hN : IsParabolic i 2 N) (h : M * N = 1) : strandBlock i M * strandBlock i N = 1 := by
  rw [← strandBlock_mul hM hN, h]
  exact block_one _

theorem det_strandBlock (M : Matrix (Fin n) (Fin n) A) :
    (strandBlock i M).det = blockMinor i M := by
  simp [Matrix.det_fin_two, blockMinor, strandBlock_apply]

/-- The multiple, from the inverse of the block and the block of `X̃`. -/
def blockSection (a' x : Matrix (Fin 2) (Fin 2) A) : A :=
  a' 0 0 * x 0 1 - a' 0 1 * (x 0 0 - x 1 1)

variable {a a' x : Matrix (Fin 2) (Fin 2) A}

theorem eq_blockSection_mul (ha : a' * a = 1) (he : crossingEq x a = 0) :
    x 0 1 = blockSection a' x * a 0 0 ∧ x 0 0 - x 1 1 = -(blockSection a' x * a 1 0) := by
  have e := congrFun (congrFun ha 0) 0
  simp [mul_apply, Fin.sum_univ_two] at e
  simp only [crossingEq] at he
  constructor <;> rw [blockSection]
  · linear_combination -x 0 1 * e + a' 0 1 * he
  · linear_combination -(x 0 0 - x 1 1) * e + a' 0 0 * he

theorem blockSection_eq (ha : a' * a = 1) {t : A} (h₁ : x 0 1 = t * a 0 0)
    (h₂ : x 0 0 - x 1 1 = -(t * a 1 0)) : blockSection a' x = t := by
  have e := congrFun (congrFun ha 0) 0
  simp [mul_apply, Fin.sum_univ_two] at e
  rw [blockSection, h₁, h₂]
  linear_combination t * e

theorem det_mul_blockSection (ha : a' * a = 1) :
    a.det * blockSection a' x = a 1 1 * x 0 1 + a 0 1 * (x 0 0 - x 1 1) := by
  have e₀ := congrFun (congrFun ha 0) 0
  have e₁ := congrFun (congrFun ha 0) 1
  simp [mul_apply, Fin.sum_univ_two] at e₀ e₁
  rw [Matrix.det_fin_two, blockSection]
  linear_combination (a 1 1 * x 0 1 + a 0 1 * (x 0 0 - x 1 1)) * e₀ -
    (a 1 0 * x 0 1 + a 0 0 * (x 0 0 - x 1 1)) * e₁

/-- The equation of a second crossing after the conjugation. -/
theorem crossingEq_conj (ha : a' * a = 1) (hx : x 1 0 = 0) (he : crossingEq x a = 0)
    (b : Matrix (Fin 2) (Fin 2) A) :
    crossingEq (a' * x * a) b = blockSection a' x * (a * b) 1 0 := by
  obtain ⟨h₁, h₂⟩ := eq_blockSection_mul ha he
  have e00 := congrFun (congrFun ha 0) 0
  have e01 := congrFun (congrFun ha 0) 1
  have e10 := congrFun (congrFun ha 1) 0
  have e11 := congrFun (congrFun ha 1) 1
  simp [mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hx00 : x 0 0 = x 1 1 - blockSection a' x * a 1 0 := by linear_combination h₂
  simp only [crossingEq, mul_apply, Fin.sum_univ_two, hx, h₁, hx00, mul_zero, add_zero]
  set t := blockSection a' x
  linear_combination (x 1 1 * b 0 0) * e00 + (x 1 1 * b 1 0) * e01
    - (x 1 1 * b 0 0) * e11 + (t * a 1 0 * b 0 0) * e11
    + (t * b 1 0 * a 1 1) * e00 - (t * b 1 0 * a 1 0) * e01 - (t * a 1 1 * b 0 0) * e10

end Block

variable {n : ℕ} {i : Fin (n - 1)}

variable (i) in
/-- The multiple `σ` of the first column of the block of `u` that gives the two entries of `X̃`. -/
def crossingSection (w : (configurationSpace n 2).Point) : ℂ :=
  blockSection (strandBlock i (transitionInv w)) (strandBlock i (framedX w))

theorem crossingSection_eq (w : (configurationSpace n 2).Point) :
    crossingSection i w =
      transitionInv w (leftStrand i) (leftStrand i) * framedX w (leftStrand i) (rightStrand i) -
        transitionInv w (leftStrand i) (rightStrand i) *
          (framedX w (leftStrand i) (leftStrand i) -
            framedX w (rightStrand i) (rightStrand i)) := by
  simp [crossingSection, blockSection, strandBlock_apply]

theorem crossingSection_mem (i : Fin (n - 1)) :
    crossingSection i ∈ (configurationSpace n 2).leftInvariants := by
  rw [funext crossingSection_eq]
  exact sub_mem (mul_mem (transitionInv_mem _ _) (framedX_mem _ _))
    (mul_mem (transitionInv_mem _ _) (sub_mem (framedX_mem _ _) (framedX_mem _ _)))

theorem isParabolic_transition {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) : IsParabolic i 2 (transition w) :=
  isParabolic_two_iff.2 (mem_parabolicLocus.1 hw)

theorem isParabolic_transitionInv {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) : IsParabolic i 2 (transitionInv w) :=
  blockTriangular_of_mul_eq_one (isParabolic_transition hw) (transitionInv_mul_transition w)

theorem strandBlock_transitionInv_mul {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) :
    strandBlock i (transitionInv w) * strandBlock i (transition w) = 1 :=
  strandBlock_mul_eq_one (isParabolic_transitionInv hw) (isParabolic_transition hw)
    (transitionInv_mul_transition w)

theorem strandBlock_transition_mul {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) :
    strandBlock i (transition w) * strandBlock i (transitionInv w) = 1 :=
  mul_eq_one_comm.1 (strandBlock_transitionInv_mul hw)

theorem blockMinor_transition_ne_zero {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) : blockMinor i (transition w) ≠ 0 := by
  rw [← det_strandBlock]
  exact fun h => by
    simpa [Matrix.det_mul, h] using congrArg Matrix.det (strandBlock_transition_mul hw)

/-- On the parabolic locus the minor times `σ` is a polynomial. -/
theorem blockMinor_mul_crossingSection {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) :
    blockMinor i (transition w) * crossingSection i w =
      transition w (rightStrand i) (rightStrand i) * framedX w (leftStrand i) (rightStrand i) +
        transition w (leftStrand i) (rightStrand i) *
          (framedX w (leftStrand i) (leftStrand i) -
            framedX w (rightStrand i) (rightStrand i)) := by
  rw [← det_strandBlock, crossingSection, det_mul_blockSection (strandBlock_transitionInv_mul hw)]
  simp [strandBlock_apply]

theorem crossingEq_of_mem {w : (configurationSpace n 2).Point} (hw : w ∈ crossingLocus i) :
    crossingEq (strandBlock i (framedX w)) (strandBlock i (transition w)) = 0 := by
  have h := (forall_crossingRow_eq_zero_iff.1 hw).2.2
  simp [crossingEq, strandBlock_apply]
  linear_combination h

/-- **On the graph closure the two entries of `X̃` are multiples of the first column of the block.**
-/
theorem framedX_eq_crossingSection_mul {w : (configurationSpace n 2).Point}
    (hw : w ∈ crossingLocus i) :
    framedX w (leftStrand i) (rightStrand i) =
        crossingSection i w * transition w (leftStrand i) (leftStrand i) ∧
      framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i) =
        -(crossingSection i w * transition w (rightStrand i) (leftStrand i)) := by
  simpa [strandBlock_apply, crossingSection] using eq_blockSection_mul
    (strandBlock_transitionInv_mul (crossingLocus_le_parabolicLocus hw)) (crossingEq_of_mem hw)

/-- A multiple giving the two entries is `σ`. -/
theorem crossingSection_unique {w : (configurationSpace n 2).Point} (hw : w ∈ parabolicLocus i)
    {t : ℂ}
    (h₁ : framedX w (leftStrand i) (rightStrand i) = t * transition w (leftStrand i) (leftStrand i))
    (h₂ : framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i) =
      -(t * transition w (rightStrand i) (leftStrand i))) :
    crossingSection i w = t :=
  blockSection_eq (strandBlock_transitionInv_mul hw) (by simpa [strandBlock_apply] using h₁)
    (by simpa [strandBlock_apply] using h₂)

/-- The block of an upper triangular product, at the strands. -/
theorem mul_upper_apply_strands {M N : Matrix (Fin n) (Fin n) ℂ} (hM : IsParabolic i 2 M)
    (hN : IsParabolic i 2 N) (a b : Fin n) (ha : a = leftStrand i ∨ a = rightStrand i)
    (hb : b = leftStrand i ∨ b = rightStrand i) :
    (M * N) a b =
      M a (leftStrand i) * N (leftStrand i) b + M a (rightStrand i) * N (rightStrand i) b := by
  have h : ∀ p q : Fin 2, (M * N) (![leftStrand i, rightStrand i] p)
      (![leftStrand i, rightStrand i] q) =
        M (![leftStrand i, rightStrand i] p) (leftStrand i) *
            N (leftStrand i) (![leftStrand i, rightStrand i] q) +
          M (![leftStrand i, rightStrand i] p) (rightStrand i) *
            N (rightStrand i) (![leftStrand i, rightStrand i] q) := fun p q => by
    rw [← strandBlock_apply (M * N), strandBlock_mul hM hN]
    simp [Matrix.mul_apply, Fin.sum_univ_two, strandBlock_apply]
  obtain ⟨p, rfl⟩ : ∃ p : Fin 2, ![leftStrand i, rightStrand i] p = a :=
    ha.elim (fun e => ⟨0, e.symm⟩) fun e => ⟨1, e.symm⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 2, ![leftStrand i, rightStrand i] q = b :=
    hb.elim (fun e => ⟨0, e.symm⟩) fun e => ⟨1, e.symm⟩
  exact h p q

theorem isParabolic_borel (b : borelSubgroup n) :
    IsParabolic i 2 (b : GL (Fin n) ℂ).val ∧ IsParabolic i 2 ((b : GL (Fin n) ℂ)⁻¹).val :=
  ⟨isParabolic_of_isUpperTriangular (fun _ _ h => (borel_apply_eq_zero b).1 _ _ h) _ _,
    isParabolic_of_isUpperTriangular (fun _ _ h => (borel_apply_eq_zero b).2 _ _ h) _ _⟩

/-- The minor of the block is multiplicative for both Borel groups. -/
theorem blockMinor_transition_smul {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) (s : EquivGroup (GL (Fin n) ℂ) n 2) :
    blockMinor i (transition (s • w)) =
      (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        (s.2.1 0 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i) *
        (((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val (leftStrand i) (leftStrand i) *
          ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val (rightStrand i) (rightStrand i)) *
        blockMinor i (transition w) := by
  rw [transition_smul, ← det_strandBlock, strandBlock_mul
      ((isParabolic_borel _).1.mul (isParabolic_transition hw)) (isParabolic_borel _).2,
    strandBlock_mul (isParabolic_borel _).1 (isParabolic_transition hw), Matrix.det_mul,
    Matrix.det_mul, det_strandBlock, det_strandBlock, det_strandBlock]
  have hne := leftStrand_lt_rightStrand i
  simp only [blockMinor, (borel_apply_eq_zero (s.2.1 0)).1 _ _ hne,
    (borel_apply_eq_zero (s.2.1 1)).2 _ _ hne]
  ring

/-- **The weight of `σ`.** -/
theorem crossingSection_smul {w : (configurationSpace n 2).Point} (hw : w ∈ crossingLocus i)
    (s : EquivGroup (GL (Fin n) ℂ) n 2) :
    crossingSection i (s • w) = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) *
      ((s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val (rightStrand i) (rightStrand i)) *
      crossingSection i w := by
  have hP := crossingLocus_le_parabolicLocus hw
  obtain ⟨hX, -, -⟩ := forall_crossingRow_eq_zero_iff.1 hw
  obtain ⟨h₁, h₂⟩ := framedX_eq_crossingSection_mul hw
  have hne := leftStrand_lt_rightStrand i
  obtain ⟨hb, hb'⟩ := isParabolic_borel (i := i) (s.2.1 0)
  obtain ⟨-, hc'⟩ := isParabolic_borel (i := i) (s.2.1 1)
  have hXp : IsParabolic i 2 (framedX w) :=
    isParabolic_of_isUpperTriangular (fun _ _ h => hX _ _ h) _ _
  have hu := isParabolic_transition hP
  have hbu := hb.mul hu
  have hbX := hb.mul hXp
  have eb := borel_diag_mul_inv (s.2.1 0) (leftStrand i)
  have eb' := borel_diag_mul_inv (s.2.1 0) (rightStrand i)
  have ec := borel_diag_mul_inv (s.2.1 1) (leftStrand i)
  have ebb := congrFun (congrFun (Units.mul_inv (s.2.1 0 : GL (Fin n) ℂ)) (leftStrand i))
    (rightStrand i)
  rw [mul_upper_apply_strands hb hb' _ _ (.inl rfl) (.inr rfl), Matrix.one_apply_ne hne.ne] at ebb
  have z₁ := (borel_apply_eq_zero (s.2.1 0)).1 _ _ hne
  have z₂ := (borel_apply_eq_zero (s.2.1 0)).2 _ _ hne
  have z₃ := (borel_apply_eq_zero (s.2.1 1)).2 _ _ hne
  have z₄ : framedX w (rightStrand i) (leftStrand i) = 0 := hX _ _ hne
  refine crossingSection_unique ((parabolicLocus i).smul_mem s hP) ?_ ?_ <;>
    simp only [transition_smul, framedX_smul, Matrix.smul_apply, smul_eq_mul,
      mul_upper_apply_strands hbu hc' _ _ (.inl rfl) (.inl rfl),
      mul_upper_apply_strands hbu hc' _ _ (.inr rfl) (.inl rfl),
      mul_upper_apply_strands hbX hb' _ _ (.inl rfl) (.inl rfl),
      mul_upper_apply_strands hbX hb' _ _ (.inl rfl) (.inr rfl),
      mul_upper_apply_strands hbX hb' _ _ (.inr rfl) (.inr rfl),
      mul_upper_apply_strands hb hu _ _ (.inl rfl) (.inl rfl),
      mul_upper_apply_strands hb hu _ _ (.inr rfl) (.inl rfl),
      mul_upper_apply_strands hb hXp _ _ (.inl rfl) (.inl rfl),
      mul_upper_apply_strands hb hXp _ _ (.inl rfl) (.inr rfl),
      mul_upper_apply_strands hb hXp _ _ (.inr rfl) (.inl rfl),
      mul_upper_apply_strands hb hXp _ _ (.inr rfl) (.inr rfl), z₁, z₂, z₃, z₄]
  all_goals
    set α := (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i)
    set c := (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (rightStrand i)
    set β := (s.2.1 0 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i)
    set α' := ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val (leftStrand i) (leftStrand i)
    set c' := ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val (leftStrand i) (rightStrand i)
    set β' := ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val (rightStrand i) (rightStrand i)
    set l := ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ)
    set A := framedX w (leftStrand i) (leftStrand i)
    set B := framedX w (leftStrand i) (rightStrand i)
    set D := framedX w (rightStrand i) (rightStrand i)
    set t := crossingSection i w
    set p := transition w (leftStrand i) (leftStrand i)
    set q := transition w (rightStrand i) (leftStrand i)
    set k := (s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i)
    set k' := ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val (leftStrand i) (leftStrand i)
  · linear_combination (l * α * β') * h₁ - (l * t * β' * (α * p + c * q)) * ec +
      (l * A) * ebb + (-(l * c * β')) * h₂
  · linear_combination (l * A) * eb - (l * D) * eb' + l * h₂ + (l * t * q) * ec +
      (l * t * q * k * k') * eb'

end OblomkovRozansky
