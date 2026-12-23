/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ImageRows
import Canon.Lemmas.OblomkovRozansky.RegularPairs

/-!
# Regular pairs on the images of two adjacent crossings

The equations of the image of two adjacent crossings are, besides entries, the corner minor of the
window of `u` when the last crossing comes first, and two polynomials linear in entries of `X̃`
with coefficients in the window. Each of the pairs that a third crossing asks for avoids one entry
whose coefficient is regular, so it is regular.

## Main definitions

* `OblomkovRozansky.windowCofactor`: the last row of the adjugate of the window of `u`.

## Main results

* `OblomkovRozansky.isRegularPair_ascending`, `OblomkovRozansky.isRegularPair_descending`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

section LinearPair

variable {σ : Type*} {D c c' g : MvPolynomial σ ℂ} {s : Set (MvPolynomial σ ℂ)} {v v' : σ}
  (hsv : s ⊆ (freeOf ℂ v : Set (MvPolynomial σ ℂ)))
  (hsv' : s ⊆ (freeOf ℂ v' : Set (MvPolynomial σ ℂ)))
  (hc : c ∈ freeOf ℂ v) (hc' : c' ∈ freeOf ℂ v')
  (hr : g - c * X v ∈ freeOf ℂ v) (hr' : g - c' * X v' ∈ freeOf ℂ v')
  (hrad : D ∈ (Ideal.span (insert c (insert c' s))).radical)
include hsv hsv' hc hc' hr hr' hrad

/-- A polynomial linear in two variables free of the others, with `D` in the radical of the
coefficients, is regular after them. -/
theorem isRegularUpTo_of_linear_pair : IsRegularUpTo D s g := by
  refine isRegularUpTo_of_family ![v, v'] ![c, c'] (Fin.forall_fin_two.2 ⟨hsv, hsv'⟩)
    (Fin.forall_fin_two.2 ⟨hc, hc'⟩) (Fin.forall_fin_two.2 ⟨hr, hr'⟩) ?_
  rw [← Ideal.span_union]
  exact Ideal.radical_mono (Ideal.span_mono (Set.insert_subset (.inr ⟨0, rfl⟩)
    (Set.insert_subset (.inr ⟨1, rfl⟩) Set.subset_union_left))) hrad

/-- Appending such a polynomial keeps generating. -/
theorem CutsOutIdeal.insert_linear_pair (hs : CutsOutIdeal D s) (hDv : D ∈ freeOf ℂ v)
    (hDv' : D ∈ freeOf ℂ v') : CutsOutIdeal D (insert g s) := by
  refine hs.insert_linear ![v, v'] ![c, c'] (Fin.forall_fin_two.2 ⟨hsv, hsv'⟩)
    (Fin.forall_fin_two.2 ⟨hc, hc'⟩) (Fin.forall_fin_two.2 ⟨hr, hr'⟩)
    (Fin.forall_fin_two.2 ⟨hDv, hDv'⟩) ?_
  rw [← Ideal.span_union]
  exact Ideal.radical_mono (Ideal.span_mono (Set.insert_subset (.inr ⟨0, rfl⟩)
    (Set.insert_subset (.inr ⟨1, rfl⟩) Set.subset_union_left))) hrad

end LinearPair

variable {n i : ℕ} (h3 : i + 3 ≤ n)

theorem windowIdx_ne {a b : Fin 3} (h : a ≠ b) : windowIdx h3 a ≠ windowIdx h3 b := fun e =>
  h (Fin.ext (by simpa [windowIdx] using e))

theorem windowIdx_le {a b : Fin 3} (h : a ≤ b) : windowIdx h3 a ≤ windowIdx h3 b :=
  Fin.le_def.2 (Nat.add_le_add_left h _)

theorem windowIdx_lt {a b : Fin 3} (h : a < b) : windowIdx h3 a < windowIdx h3 b :=
  Fin.lt_def.2 (Nat.add_lt_add_left h _)

/-- The variable of an entry of the window of `u`. -/
abbrev windowU (a b : Fin 3) : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  X (startU (windowIdx h3 a) (windowIdx h3 b))

/-- The variable of an entry of the window of `X̃`. -/
abbrev windowX (a b : Fin 3) : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  X (startX (windowIdx h3 a) (windowIdx h3 b))

/-- The entries of the last row of the adjugate of the window of `u`. -/
def windowCofactor : Fin 3 → MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  ![windowU h3 1 0 * windowU h3 2 1 - windowU h3 1 1 * windowU h3 2 0,
    windowU h3 2 0 * windowU h3 0 1 - windowU h3 0 0 * windowU h3 2 1,
    windowU h3 0 0 * windowU h3 1 1 - windowU h3 0 1 * windowU h3 1 0]

theorem frameHom_windowCofactor (z : (configurationSpace n 2).Point) (k : Fin 3) :
    (frameHom n (0 : Fin 2) (windowCofactor h3 k)).1 z = (block h3 (transition z)).adjugate 2 k := by
  rw [adjugate_fin_three]
  have e : ∀ a b, (frameHom n (0 : Fin 2) (windowU h3 a b)).1 z = block h3 (transition z) a b :=
    fun a b => frameHom_startU _ _ z
  fin_cases k
  all_goals simp [windowCofactor, map_sub, map_mul, AddSubgroupClass.coe_sub, e]
  all_goals ring

/-- The minors are free of the entries of `X̃`. -/
theorem windowCofactor_free (k : Fin 3) (p q : Fin n) :
    windowCofactor h3 k ∈ freeOf ℂ (startX p q) := by
  fin_cases k <;>
    exact sub_mem (mul_mem (X_mem_freeOf (by simp)) (X_mem_freeOf (by simp)))
      (mul_mem (X_mem_freeOf (by simp)) (X_mem_freeOf (by simp)))

/-- The places below the diagonal of the window. -/
def windowPlaces : Set (Fin n × Fin n) :=
  {p | p = (windowIdx h3 1, windowIdx h3 0) ∨ p = (windowIdx h3 2, windowIdx h3 0) ∨
    p = (windowIdx h3 2, windowIdx h3 1)}

/-- The two places of two crossings in ascending order. -/
def ascendingPlaces : Set (Fin n × Fin n) :=
  {p | p = (windowIdx h3 1, windowIdx h3 0) ∨ p = (windowIdx h3 2, windowIdx h3 1)}

theorem isParabolic_three_iff_windowPlaces {M : Matrix (Fin n) (Fin n) ℂ} :
    IsParabolic i 3 M ↔ ∀ k l : Fin n, l < k → (k, l) ∉ windowPlaces h3 → M k l = 0 := by
  rw [isParabolic_three_iff]
  refine forall₃_congr fun k l _ => ?_
  simp only [windowPlaces, Set.mem_ofPred_eq, Prod.ext_iff, Fin.ext_iff, windowIdx, not_or,
    Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  tauto

theorem forall_ascendingPlaces_iff {M : Matrix (Fin n) (Fin n) ℂ} :
    (∀ k l : Fin n, l < k → (k, l) ∉ ascendingPlaces h3 → M k l = 0) ↔
      IsParabolic i 3 M ∧ block h3 M 2 0 = 0 := by
  rw [isParabolic_three_iff_windowPlaces h3]
  refine ⟨fun h => ⟨fun k l hlk hp => h k l hlk fun ha => hp (ha.imp_right Or.inr),
    h _ _ (windowIdx_lt h3 (by decide)) ?_⟩, fun h k l hlk hp => ?_⟩
  · rintro (e | e)
    · exact windowIdx_ne h3 (by decide) (congrArg Prod.fst e)
    · exact windowIdx_ne h3 (by decide) (congrArg Prod.snd e)
  · by_cases e : (k, l) = (windowIdx h3 2, windowIdx h3 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact h.2
    · refine h.1 k l hlk ?_
      rintro (h' | h' | h')
      exacts [hp (.inl h'), e h', hp (.inr h')]

/-- The blocks of a window of `u` and `u⁻¹` are inverse. -/
theorem block_transition_mul {z : (configurationSpace n 2).Point}
    (hu : IsParabolic i 3 (transition z)) :
    block h3 (transition z) * block h3 (transitionInv z) = 1 ∧
      block h3 (transitionInv z) * block h3 (transition z) = 1 := by
  have hv : IsParabolic i 3 (transitionInv z) :=
    blockTriangular_of_mul_eq_one hu (transitionInv_mul_transition z)
  constructor
  · rw [← block_mul h3 hu hv, transition_mul_transitionInv, block_one]
  · rw [← block_mul h3 hv hu, transitionInv_mul_transition, block_one]

/-- The minors are a multiple, not zero, of the last row of the window of `u⁻¹`. -/
theorem exists_frameHom_windowCofactor_eq {z : (configurationSpace n 2).Point}
    (hu : IsParabolic i 3 (transition z)) : ∃ δ : ℂ, δ ≠ 0 ∧ ∀ k,
      (frameHom n (0 : Fin 2) (windowCofactor h3 k)).1 z = δ * block h3 (transitionInv z) 2 k := by
  obtain ⟨h₁, -⟩ := block_transition_mul h3 hu
  refine ⟨(block h3 (transition z)).det, fun h => ?_, fun k => ?_⟩
  · have := congrArg Matrix.det h₁
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  · rw [frameHom_windowCofactor, ← Matrix.mul_one (block h3 (transition z)).adjugate, ← h₁,
      ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rfl

/-- The minors do not vanish together. -/
theorem not_forall_windowCofactor {z : (configurationSpace n 2).Point}
    (hu : IsParabolic i 3 (transition z))
    (h : ∀ k, (frameHom n (0 : Fin 2) (windowCofactor h3 k)).1 z = 0) : False := by
  obtain ⟨δ, hδ, he⟩ := exists_frameHom_windowCofactor_eq h3 hu
  have hrow : ∀ k, block h3 (transitionInv z) 2 k = 0 := fun k =>
    (mul_eq_zero.1 ((he k).symm.trans (h k))).resolve_left hδ
  have := congrFun (congrFun (block_transition_mul h3 hu).2 2) 2
  simp [Matrix.mul_apply, hrow] at this

/-- The first column of the window does not vanish. -/
theorem not_forall_window_column {z : (configurationSpace n 2).Point}
    (hu : IsParabolic i 3 (transition z)) (h : ∀ a, block h3 (transition z) a 0 = 0) : False := by
  have := congrFun (congrFun (block_transition_mul h3 hu).2 0) 0
  simp [Matrix.mul_apply, h] at this

/-- The corner minor is the product of the two crossing entries modulo the outer one. -/
theorem windowCofactor_zero_sub_mem {T : Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)}
    (h : windowU h3 2 0 ∈ Ideal.span T ∨ windowU h3 1 1 ∈ Ideal.span T) :
    windowCofactor h3 0 - windowU h3 1 0 * windowU h3 2 1 ∈ Ideal.span T := by
  rw [show windowCofactor h3 0 - windowU h3 1 0 * windowU h3 2 1 =
    -(windowU h3 1 1 * windowU h3 2 0) by simp [windowCofactor]]
  exact neg_mem (h.elim (Ideal.mul_mem_left _ _) (Ideal.mul_mem_right _ _))

theorem windowX_free {a b c d : Fin 3} (h : a ≠ c ∨ b ≠ d) :
    windowX h3 a b ∈ freeOf ℂ (startX (windowIdx h3 c) (windowIdx h3 d)) :=
  X_mem_freeOf (startX_ne (h.imp (windowIdx_ne h3) (windowIdx_ne h3)))

theorem windowU_free {a b c d : Fin 3} (h : a ≠ c ∨ b ≠ d) :
    windowU h3 a b ∈ freeOf ℂ (startU (windowIdx h3 c) (windowIdx h3 d)) :=
  X_mem_freeOf fun e => by
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
    exact h.elim (fun h => windowIdx_ne h3 h e.2.1) fun h => windowIdx_ne h3 h e.2.2

theorem windowU_free_startX (a b : Fin 3) (p q : Fin n) :
    windowU h3 a b ∈ freeOf ℂ (startX p q) :=
  X_mem_freeOf (by simp)

/-- The window of an upper triangular `X̃` is upper triangular. -/
theorem block_framedX_upper {z : (configurationSpace n 2).Point}
    (hX : ∀ k l : Fin n, l < k → framedX z k l = 0) :
    (block h3 (framedX z)).IsUpperTriangular :=
  block_isUpperTriangular h3 fun k l h => hX k l h

/-! ### Ascending order -/

/-- The equation of the first crossing. -/
def ascendingFirst : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  windowU h3 0 0 * (windowX h3 0 0 - windowX h3 1 1) + windowU h3 1 0 * windowX h3 0 1

/-- The equation of the second crossing, times a unit. -/
def ascendingSecond : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  windowCofactor h3 2 * (windowX h3 2 2 - windowX h3 0 0) + windowCofactor h3 1 * windowX h3 1 2 +
    windowCofactor h3 0 * windowX h3 0 2

theorem isPath_ascending_iff {z : (configurationSpace n 2).Point} :
    z ∈ pathLocus i [i + 1] ↔ ∀ q ∈ insert (ascendingSecond h3)
      (insert (ascendingFirst h3) (X '' lowerVars (ascendingPlaces h3))),
        (frameHom n (0 : Fin 2) q).1 z = 0 := by
  have hw : [i, i + 1] = [0, 1].map (i + ·) := by simp
  have hU : ∀ a b, (frameHom n (0 : Fin 2) (windowU h3 a b)).1 z = block h3 (transition z) a b :=
    fun a b => frameHom_startU _ _ z
  have hXv : ∀ a b, (frameHom n (0 : Fin 2) (windowX h3 a b)).1 z = block h3 (framedX z) a b :=
    fun a b => frameHom_startX _ _ z
  simp only [Set.forall_mem_insert, forall_lowerVars_iff, forall_ascendingPlaces_iff h3]
  rw [mem_pathLocus, hw, isPath_map_iff h3 (by simp) (by simp), isPath_zero_one_iff]
  simp only [ascendingFirst, ascendingSecond, map_add, map_mul, map_sub, AddMemClass.coe_add,
    MulMemClass.coe_mul, AddSubgroupClass.coe_sub, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hU,
    hXv]
  constructor
  · rintro ⟨hX, hu, -, -, -, -, -, h20, hf, hg⟩
    obtain ⟨δ, -, he⟩ := exists_frameHom_windowCofactor_eq h3 hu
    refine ⟨?_, by linear_combination hf, fun k l h => hX h, hu, h20⟩
    rw [he, he, he]
    linear_combination δ * hg
  · rintro ⟨hg, hf, hX, hu, h20⟩
    obtain ⟨δ, hδ, he⟩ := exists_frameHom_windowCofactor_eq h3 hu
    rw [he, he, he] at hg
    obtain ⟨h₁, h₂⟩ := block_transition_mul h3 hu
    refine ⟨fun k l h => hX k l h, hu, transition_mul_transitionInv z,
      transitionInv_mul_transition z, block_framedX_upper h3 hX, h₁, h₂, h20,
      by linear_combination hf, ?_⟩
    exact (mul_eq_zero.1 (by linear_combination hg : δ * _ = 0)).resolve_left hδ

theorem windowU_two_zero_mem :
    windowU h3 2 0 ∈ X '' lowerVars (ascendingPlaces h3) := by
  refine ⟨_, .inr ⟨windowIdx h3 2, windowIdx h3 0, windowIdx_lt h3 (by decide), ?_, rfl⟩, rfl⟩
  rintro (e | e)
  · exact windowIdx_ne h3 (by decide) (congrArg Prod.fst e)
  · exact windowIdx_ne h3 (by decide) (congrArg Prod.snd e)

theorem ascendingFirst_free {a b : Fin 3} (h₁ : 0 ≠ a ∨ 0 ≠ b) (h₂ : 1 ≠ a ∨ 1 ≠ b)
    (h₃ : 0 ≠ a ∨ 1 ≠ b) :
    ascendingFirst h3 ∈ freeOf ℂ (startX (windowIdx h3 a) (windowIdx h3 b)) :=
  add_mem (mul_mem (windowU_free_startX h3 _ _ _ _)
    (sub_mem (windowX_free h3 h₁) (windowX_free h3 h₂)))
    (mul_mem (windowU_free_startX h3 _ _ _ _) (windowX_free h3 h₃))

/-- The first equation is linear in two entries. -/
theorem ascendingFirst_sub_mem :
    ascendingFirst h3 - windowU h3 0 0 * windowX h3 0 0 ∈
        freeOf ℂ (startX (windowIdx h3 0) (windowIdx h3 0)) ∧
      ascendingFirst h3 - windowU h3 1 0 * windowX h3 0 1 ∈
        freeOf ℂ (startX (windowIdx h3 0) (windowIdx h3 1)) := by
  constructor
  · rw [show ascendingFirst h3 - windowU h3 0 0 * windowX h3 0 0 =
      -(windowU h3 0 0 * windowX h3 1 1) + windowU h3 1 0 * windowX h3 0 1 by
        rw [ascendingFirst]; ring]
    exact add_mem (neg_mem (mul_mem (windowU_free_startX h3 _ _ _ _)
      (windowX_free h3 (by decide))))
      (mul_mem (windowU_free_startX h3 _ _ _ _) (windowX_free h3 (by decide)))
  · rw [ascendingFirst, add_sub_cancel_right]
    exact mul_mem (windowU_free_startX h3 _ _ _ _)
      (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide)))

theorem frameDet_mem_radical_ascendingFirst :
    frameDet n (0 : Fin 2) ∈ (Ideal.span (insert (windowU h3 0 0) (insert (windowU h3 1 0)
      (X '' lowerVars (ascendingPlaces h3))))).radical := by
  refine (isInvariantCoordinates_frameHom n (0 : Fin 2)).mem_radical fun z hz => ?_
  simp only [Set.forall_mem_insert, forall_lowerVars_iff, forall_ascendingPlaces_iff h3] at hz
  obtain ⟨h00, h10, -, hu, h20⟩ := hz
  refine not_forall_window_column h3 hu fun a => ?_
  fin_cases a
  · exact (frameHom_startU _ _ z).symm.trans h00
  · exact (frameHom_startU _ _ z).symm.trans h10
  · exact h20

theorem cutsOutIdeal_ascendingFirst :
    CutsOutIdeal (frameDet n (0 : Fin 2))
      (insert (ascendingFirst h3) (X '' lowerVars (ascendingPlaces h3))) :=
  CutsOutIdeal.insert_linear_pair (lowerVars_free_startX (windowIdx_le h3 (by decide)))
    (lowerVars_free_startX (windowIdx_le h3 (by decide))) (windowU_free_startX h3 _ _ _ _)
    (windowU_free_startX h3 _ _ _ _) (ascendingFirst_sub_mem h3).1 (ascendingFirst_sub_mem h3).2
    (frameDet_mem_radical_ascendingFirst h3) cutsOutIdeal_lowerVars (frameDet_free_startX _ _)
    (frameDet_free_startX _ _)

/-- The corner minor is regular after the first equation. -/
theorem isRegularUpTo_windowCofactor_ascending :
    IsRegularUpTo (frameDet n (0 : Fin 2))
      (insert (ascendingFirst h3) (X '' lowerVars (ascendingPlaces h3))) (windowCofactor h3 0) :=
  (((isRegularUpTo_X (v := startU (windowIdx h3 1) (windowIdx h3 0))
      (lowerVars_free_startU fun _ => .inl rfl)).mul
    (isRegularUpTo_X (v := startU (windowIdx h3 2) (windowIdx h3 1))
      (lowerVars_free_startU fun _ => .inr rfl))).congr
    (windowCofactor_zero_sub_mem h3 (.inl (Ideal.subset_span (windowU_two_zero_mem h3))))).swap
    (isRegularUpTo_of_linear_pair
      (Set.insert_subset (windowCofactor_free h3 _ _ _)
        (lowerVars_free_startX (windowIdx_le h3 (by decide))))
      (Set.insert_subset (windowCofactor_free h3 _ _ _)
        (lowerVars_free_startX (windowIdx_le h3 (by decide))))
      (windowU_free_startX h3 _ _ _ _) (windowU_free_startX h3 _ _ _ _)
      (ascendingFirst_sub_mem h3).1 (ascendingFirst_sub_mem h3).2
      (Ideal.radical_mono (Ideal.span_mono (Set.insert_subset_insert (Set.insert_subset_insert
        (Set.subset_insert _ _)))) (frameDet_mem_radical_ascendingFirst h3)))

/-- The second equation is linear in three entries. -/
theorem ascendingSecond_sub_mem :
    ascendingSecond h3 - windowCofactor h3 2 * windowX h3 2 2 ∈
        freeOf ℂ (startX (windowIdx h3 2) (windowIdx h3 2)) ∧
      ascendingSecond h3 - windowCofactor h3 1 * windowX h3 1 2 ∈
        freeOf ℂ (startX (windowIdx h3 1) (windowIdx h3 2)) ∧
      ascendingSecond h3 - windowCofactor h3 0 * windowX h3 0 2 ∈
        freeOf ℂ (startX (windowIdx h3 0) (windowIdx h3 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show ascendingSecond h3 - windowCofactor h3 2 * windowX h3 2 2 =
      -(windowCofactor h3 2 * windowX h3 0 0) + windowCofactor h3 1 * windowX h3 1 2 +
        windowCofactor h3 0 * windowX h3 0 2 by rw [ascendingSecond]; ring]
    exact add_mem (add_mem (neg_mem (mul_mem (windowCofactor_free h3 _ _ _)
      (windowX_free h3 (by decide))))
      (mul_mem (windowCofactor_free h3 _ _ _) (windowX_free h3 (by decide))))
      (mul_mem (windowCofactor_free h3 _ _ _) (windowX_free h3 (by decide)))
  · rw [show ascendingSecond h3 - windowCofactor h3 1 * windowX h3 1 2 =
      windowCofactor h3 2 * (windowX h3 2 2 - windowX h3 0 0) +
        windowCofactor h3 0 * windowX h3 0 2 by rw [ascendingSecond]; ring]
    exact add_mem (mul_mem (windowCofactor_free h3 _ _ _)
      (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide))))
      (mul_mem (windowCofactor_free h3 _ _ _) (windowX_free h3 (by decide)))
  · rw [ascendingSecond, add_sub_cancel_right]
    exact add_mem (mul_mem (windowCofactor_free h3 _ _ _)
      (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide))))
      (mul_mem (windowCofactor_free h3 _ _ _) (windowX_free h3 (by decide)))

theorem ascendingFirst_insert_free {a b : Fin 3} (hab : a ≤ b) (h₁ : 0 ≠ a ∨ 0 ≠ b)
    (h₂ : 1 ≠ a ∨ 1 ≠ b) (h₃ : 0 ≠ a ∨ 1 ≠ b) :
    insert (ascendingFirst h3) (X '' lowerVars (ascendingPlaces h3)) ⊆
      (freeOf ℂ (startX (windowIdx h3 a) (windowIdx h3 b)) :
        Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)) :=
  Set.insert_subset (ascendingFirst_free h3 h₁ h₂ h₃)
    (lowerVars_free_startX (windowIdx_le h3 hab))

theorem cutsOutIdeal_ascendingSecond :
    CutsOutIdeal (frameDet n (0 : Fin 2)) (insert (ascendingSecond h3)
      (insert (ascendingFirst h3) (X '' lowerVars (ascendingPlaces h3)))) := by
  refine (cutsOutIdeal_ascendingFirst h3).insert_linear_of_regular
    (ascendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowCofactor_free h3 _ _ _) (ascendingSecond_sub_mem h3).2.2 (frameDet_free_startX _ _)
    ((isRegularUpTo_windowCofactor_ascending h3).swap (isRegularUpTo_of_linear_pair
      (Set.insert_subset (windowCofactor_free h3 _ _ _)
        (ascendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide)))
      (Set.insert_subset (windowCofactor_free h3 _ _ _)
        (ascendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide)))
      (windowCofactor_free h3 _ _ _) (windowCofactor_free h3 _ _ _)
      (ascendingSecond_sub_mem h3).1 (ascendingSecond_sub_mem h3).2.1 ?_))
  refine (isInvariantCoordinates_frameHom n (0 : Fin 2)).mem_radical fun z hz => ?_
  simp only [Set.forall_mem_insert, forall_lowerVars_iff, forall_ascendingPlaces_iff h3] at hz
  obtain ⟨hm2, hm1, hm0, -, -, hu, -⟩ := hz
  refine not_forall_windowCofactor h3 hu fun k => ?_
  fin_cases k
  exacts [hm0, hm1, hm2]

/-- **The pair of the second crossing is regular on the image of the descending order.** -/
theorem isRegularPair_descending {j j' : Fin (n - 1)} (hjj : j.val + 1 = j'.val) :
    IsRegularPair j' (pathLocus j'.val [j.val]) := by
  have h3 : j.val + 3 ≤ n := by omega
  have hl : leftStrand j' = windowIdx h3 1 := Fin.ext (by simp [windowIdx, leftStrand, hjj])
  have hr : rightStrand j' = windowIdx h3 2 :=
    Fin.ext (by simp [windowIdx, rightStrand, ← hjj, add_assoc])
  obtain ⟨hd, he⟩ := isRegularUpTo_after_linear (F := ascendingSecond h3)
    (d := windowX h3 1 1 - windowX h3 2 2) (w := startX (windowIdx h3 2) (windowIdx h3 2))
    (w' := startX (windowIdx h3 1) (windowIdx h3 2)) (cd := -1)
    (ascendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowCofactor_free h3 _ _ _) (ascendingSecond_sub_mem h3).2.2
    (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide)))
    (startX_ne (.inl (windowIdx_ne h3 (by decide)))) (isRegularUpTo_windowCofactor_ascending h3)
    isUnit_one.neg (neg_mem (one_mem _))
    (by rw [neg_one_mul, sub_neg_eq_add, sub_add_cancel]; exact windowX_free h3 (by decide))
    (ascendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowCofactor_free h3 _ _ _) (startX_ne (.inl (windowIdx_ne h3 (by decide))))
    (ascendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowCofactor_free h3 _ _ _)
  refine IsRegularPair.of_polynomials (Z' := pathLocus j.val [j'.val])
    (fun w => swapPoint_mem_pathLocus_iff) (cutsOutIdeal_ascendingSecond h3)
    (fun z => by rw [← hjj]; exact isPath_ascending_iff h3) ?_ ?_
  · rw [hl, hr]
    exact hd
  · rw [hl, hr]
    exact he

/-! ### Descending order -/

/-- The equation of the first crossing, times a unit. -/
def descendingFirst : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  windowCofactor h3 2 * (windowX h3 2 2 - windowX h3 1 1) + windowCofactor h3 1 * windowX h3 1 2

/-- The equation of the second crossing. -/
def descendingSecond : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  windowU h3 0 0 * (windowX h3 0 0 - windowX h3 2 2) + windowU h3 1 0 * windowX h3 0 1 +
    windowU h3 2 0 * windowX h3 0 2

theorem isPath_descending_iff {z : (configurationSpace n 2).Point} :
    z ∈ pathLocus (i + 1) [i] ↔ ∀ q ∈ insert (descendingSecond h3) (insert (descendingFirst h3)
      (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3)))),
        (frameHom n (0 : Fin 2) q).1 z = 0 := by
  have hw : [i + 1, i] = [1, 0].map (i + ·) := by simp
  have hU : ∀ a b, (frameHom n (0 : Fin 2) (windowU h3 a b)).1 z = block h3 (transition z) a b :=
    fun a b => frameHom_startU _ _ z
  have hXv : ∀ a b, (frameHom n (0 : Fin 2) (windowX h3 a b)).1 z = block h3 (framedX z) a b :=
    fun a b => frameHom_startX _ _ z
  simp only [Set.forall_mem_insert, forall_lowerVars_iff, ← isParabolic_three_iff_windowPlaces h3]
  rw [mem_pathLocus, hw, isPath_map_iff h3 (by simp) (by simp), isPath_one_zero_iff]
  simp only [descendingFirst, descendingSecond, map_add, map_mul, map_sub, AddMemClass.coe_add,
    MulMemClass.coe_mul, AddSubgroupClass.coe_sub, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hU,
    hXv]
  constructor
  · rintro ⟨hX, hu, -, -, -, -, -, h20, hq, hf⟩
    obtain ⟨δ, -, he⟩ := exists_frameHom_windowCofactor_eq h3 hu
    refine ⟨by linear_combination hf, ?_, by rw [he, h20, mul_zero], fun k l h => hX h, hu⟩
    rw [he, he]
    linear_combination δ * hq
  · rintro ⟨hf, hq, h20, hX, hu⟩
    obtain ⟨δ, hδ, he⟩ := exists_frameHom_windowCofactor_eq h3 hu
    rw [he, he] at hq
    rw [he] at h20
    obtain ⟨h₁, h₂⟩ := block_transition_mul h3 hu
    refine ⟨fun k l h => hX k l h, hu, transition_mul_transitionInv z,
      transitionInv_mul_transition z, block_framedX_upper h3 hX, h₁, h₂,
      (mul_eq_zero.1 h20).resolve_left hδ, ?_, by linear_combination hf⟩
    exact (mul_eq_zero.1 (by linear_combination hq : δ * _ = 0)).resolve_left hδ

theorem isRegularUpTo_crossingEntries {a b : Fin 3} (h₁ : 1 ≠ a ∨ 0 ≠ b)
    (h₂ : 2 ≠ a ∨ 1 ≠ b) {D : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ} :
    IsRegularUpTo D (insert (windowU h3 a b) (X '' lowerVars (windowPlaces h3)))
      (windowU h3 1 0 * windowU h3 2 1) :=
  (isRegularUpTo_X (Set.insert_subset (windowU_free h3 (h₁.imp Ne.symm Ne.symm))
      (lowerVars_free_startU fun _ => .inl rfl))).mul
    (isRegularUpTo_X (Set.insert_subset (windowU_free h3 (h₂.imp Ne.symm Ne.symm))
      (lowerVars_free_startU fun _ => .inr (.inr rfl))))

/-- An entry modulo which the corner minor is the product of the crossing entries is regular
after the minor. -/
theorem isRegularUpTo_after_windowCofactor {a b : Fin 3} (h₁ : 1 ≠ a ∨ 0 ≠ b) (h₂ : 2 ≠ a ∨ 1 ≠ b)
    (hfree : X '' lowerVars (windowPlaces h3) ⊆
      (freeOf ℂ (startU (windowIdx h3 a) (windowIdx h3 b)) :
        Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)))
    (hmem : windowCofactor h3 0 - windowU h3 1 0 * windowU h3 2 1 ∈
      Ideal.span (insert (windowU h3 a b) (X '' lowerVars (windowPlaces h3))))
    {D : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ} :
    IsRegularUpTo D (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3)))
      (windowU h3 a b) :=
  (isRegularUpTo_X hfree).swap ((isRegularUpTo_crossingEntries h3 h₁ h₂).congr hmem)

theorem isRegularUpTo_windowU_two_zero {D : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ} :
    IsRegularUpTo D (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3)))
      (windowU h3 2 0) :=
  isRegularUpTo_after_windowCofactor h3 (by decide) (by decide)
    (lowerVars_free_startU fun _ => .inr (.inl rfl))
    (windowCofactor_zero_sub_mem h3 (.inl (Ideal.subset_span (Set.mem_insert _ _))))

theorem cutsOutIdeal_windowCofactor :
    CutsOutIdeal (frameDet n (0 : Fin 2))
      (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3))) := by
  have hr₀ : windowCofactor h3 0 - -windowU h3 1 1 * windowU h3 2 0 ∈
      freeOf ℂ (startU (windowIdx h3 2) (windowIdx h3 0)) := by
    rw [show windowCofactor h3 0 - -windowU h3 1 1 * windowU h3 2 0 =
      windowU h3 1 0 * windowU h3 2 1 by simp [windowCofactor]]
    exact mul_mem (windowU_free h3 (by decide)) (windowU_free h3 (by decide))
  have h11 : IsRegularUpTo (1 : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)
      (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3))) (windowU h3 1 1) :=
    isRegularUpTo_after_windowCofactor h3 (by decide) (by decide)
      (lowerVars_free_startU fun h => absurd h (lt_irrefl _))
      (windowCofactor_zero_sub_mem h3 (.inr (Ideal.subset_span (Set.mem_insert _ _))))
  have h := CutsOutIdeal.insert_linear_of_regular (cutsOutIdeal_variables
      (K := lowerVars (windowPlaces h3)) (D := 1) (by simp))
    (lowerVars_free_startU fun _ => .inr (.inl rfl)) (neg_mem (windowU_free h3 (by decide))) hr₀
    (one_mem _) fun f hf => h11 f (by
      rw [← neg_neg (windowU h3 1 1 * f), ← neg_mul]
      exact neg_mem hf)
  simpa using h.mul_left (frameDet n (0 : Fin 2))

theorem windowCofactor_insert_free {a b : Fin 3} (hab : a ≤ b) :
    insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3)) ⊆
      (freeOf ℂ (startX (windowIdx h3 a) (windowIdx h3 b)) :
        Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)) :=
  Set.insert_subset (windowCofactor_free h3 _ _ _) (lowerVars_free_startX (windowIdx_le h3 hab))

/-- The first equation is linear in two entries. -/
theorem descendingFirst_sub_mem :
    descendingFirst h3 - windowCofactor h3 2 * windowX h3 2 2 ∈
        freeOf ℂ (startX (windowIdx h3 2) (windowIdx h3 2)) ∧
      descendingFirst h3 - windowCofactor h3 1 * windowX h3 1 2 ∈
        freeOf ℂ (startX (windowIdx h3 1) (windowIdx h3 2)) := by
  constructor
  · rw [show descendingFirst h3 - windowCofactor h3 2 * windowX h3 2 2 =
      -(windowCofactor h3 2 * windowX h3 1 1) + windowCofactor h3 1 * windowX h3 1 2 by
        rw [descendingFirst]; ring]
    exact add_mem (neg_mem (mul_mem (windowCofactor_free h3 _ _ _)
      (windowX_free h3 (by decide))))
      (mul_mem (windowCofactor_free h3 _ _ _) (windowX_free h3 (by decide)))
  · rw [descendingFirst, add_sub_cancel_right]
    exact mul_mem (windowCofactor_free h3 _ _ _)
      (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide)))

theorem frameDet_mem_radical_descendingFirst :
    frameDet n (0 : Fin 2) ∈ (Ideal.span (insert (windowCofactor h3 2) (insert (windowCofactor h3 1)
      (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3)))))).radical := by
  refine (isInvariantCoordinates_frameHom n (0 : Fin 2)).mem_radical fun z hz => ?_
  simp only [Set.forall_mem_insert, forall_lowerVars_iff,
    ← isParabolic_three_iff_windowPlaces h3] at hz
  obtain ⟨hm2, hm1, hm0, -, hu⟩ := hz
  refine not_forall_windowCofactor h3 hu fun k => ?_
  fin_cases k
  exacts [hm0, hm1, hm2]

theorem cutsOutIdeal_descendingFirst :
    CutsOutIdeal (frameDet n (0 : Fin 2)) (insert (descendingFirst h3)
      (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3)))) :=
  CutsOutIdeal.insert_linear_pair (windowCofactor_insert_free h3 (by decide))
    (windowCofactor_insert_free h3 (by decide)) (windowCofactor_free h3 _ _ _)
    (windowCofactor_free h3 _ _ _) (descendingFirst_sub_mem h3).1 (descendingFirst_sub_mem h3).2
    (frameDet_mem_radical_descendingFirst h3) (cutsOutIdeal_windowCofactor h3)
    (frameDet_free_startX _ _) (frameDet_free_startX _ _)

/-- The outer entry is regular after the first equation. -/
theorem isRegularUpTo_windowU_descending :
    IsRegularUpTo (frameDet n (0 : Fin 2)) (insert (descendingFirst h3)
      (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3)))) (windowU h3 2 0) :=
  (isRegularUpTo_windowU_two_zero h3).swap (isRegularUpTo_of_linear_pair
    (Set.insert_subset (windowU_free_startX h3 _ _ _ _)
      (windowCofactor_insert_free h3 (by decide)))
    (Set.insert_subset (windowU_free_startX h3 _ _ _ _)
      (windowCofactor_insert_free h3 (by decide)))
    (windowCofactor_free h3 _ _ _) (windowCofactor_free h3 _ _ _)
    (descendingFirst_sub_mem h3).1 (descendingFirst_sub_mem h3).2
    (Ideal.radical_mono (Ideal.span_mono (Set.insert_subset_insert (Set.insert_subset_insert
      (Set.subset_insert _ _)))) (frameDet_mem_radical_descendingFirst h3)))

/-- The second equation is linear in three entries. -/
theorem descendingSecond_sub_mem :
    descendingSecond h3 - windowU h3 0 0 * windowX h3 0 0 ∈
        freeOf ℂ (startX (windowIdx h3 0) (windowIdx h3 0)) ∧
      descendingSecond h3 - windowU h3 1 0 * windowX h3 0 1 ∈
        freeOf ℂ (startX (windowIdx h3 0) (windowIdx h3 1)) ∧
      descendingSecond h3 - windowU h3 2 0 * windowX h3 0 2 ∈
        freeOf ℂ (startX (windowIdx h3 0) (windowIdx h3 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show descendingSecond h3 - windowU h3 0 0 * windowX h3 0 0 =
      -(windowU h3 0 0 * windowX h3 2 2) + windowU h3 1 0 * windowX h3 0 1 +
        windowU h3 2 0 * windowX h3 0 2 by rw [descendingSecond]; ring]
    exact add_mem (add_mem (neg_mem (mul_mem (windowU_free_startX h3 _ _ _ _)
      (windowX_free h3 (by decide))))
      (mul_mem (windowU_free_startX h3 _ _ _ _) (windowX_free h3 (by decide))))
      (mul_mem (windowU_free_startX h3 _ _ _ _) (windowX_free h3 (by decide)))
  · rw [show descendingSecond h3 - windowU h3 1 0 * windowX h3 0 1 =
      windowU h3 0 0 * (windowX h3 0 0 - windowX h3 2 2) +
        windowU h3 2 0 * windowX h3 0 2 by rw [descendingSecond]; ring]
    exact add_mem (mul_mem (windowU_free_startX h3 _ _ _ _)
      (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide))))
      (mul_mem (windowU_free_startX h3 _ _ _ _) (windowX_free h3 (by decide)))
  · rw [descendingSecond, add_sub_cancel_right]
    exact add_mem (mul_mem (windowU_free_startX h3 _ _ _ _)
      (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide))))
      (mul_mem (windowU_free_startX h3 _ _ _ _) (windowX_free h3 (by decide)))

theorem descendingFirst_insert_free {a b : Fin 3} (hab : a ≤ b) (h₁ : 1 ≠ a ∨ 1 ≠ b)
    (h₂ : 2 ≠ a ∨ 2 ≠ b) (h₃ : 1 ≠ a ∨ 2 ≠ b) :
    insert (descendingFirst h3)
        (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3))) ⊆
      (freeOf ℂ (startX (windowIdx h3 a) (windowIdx h3 b)) :
        Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)) :=
  Set.insert_subset (add_mem (mul_mem (windowCofactor_free h3 _ _ _)
    (sub_mem (windowX_free h3 h₂) (windowX_free h3 h₁)))
    (mul_mem (windowCofactor_free h3 _ _ _) (windowX_free h3 h₃))) (windowCofactor_insert_free h3 hab)

theorem cutsOutIdeal_descendingSecond :
    CutsOutIdeal (frameDet n (0 : Fin 2)) (insert (descendingSecond h3) (insert
      (descendingFirst h3) (insert (windowCofactor h3 0) (X '' lowerVars (windowPlaces h3))))) := by
  refine (cutsOutIdeal_descendingFirst h3).insert_linear_of_regular
    (descendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowU_free_startX h3 _ _ _ _) (descendingSecond_sub_mem h3).2.2 (frameDet_free_startX _ _)
    ((isRegularUpTo_windowU_descending h3).swap (isRegularUpTo_of_linear_pair
      (Set.insert_subset (windowU_free_startX h3 _ _ _ _)
        (descendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide)))
      (Set.insert_subset (windowU_free_startX h3 _ _ _ _)
        (descendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide)))
      (windowU_free_startX h3 _ _ _ _) (windowU_free_startX h3 _ _ _ _)
      (descendingSecond_sub_mem h3).1 (descendingSecond_sub_mem h3).2.1 ?_))
  refine (isInvariantCoordinates_frameHom n (0 : Fin 2)).mem_radical fun z hz => ?_
  simp only [Set.forall_mem_insert, forall_lowerVars_iff,
    ← isParabolic_three_iff_windowPlaces h3] at hz
  obtain ⟨h00, h10, h20, -, -, -, hu⟩ := hz
  refine not_forall_window_column h3 hu fun a => ?_
  fin_cases a
  exacts [(frameHom_startU _ _ z).symm.trans h00, (frameHom_startU _ _ z).symm.trans h10,
    (frameHom_startU _ _ z).symm.trans h20]

/-- **The pair of the first crossing is regular on the image of the ascending order.** -/
theorem isRegularPair_ascending {j j' : Fin (n - 1)} (hjj : j.val + 1 = j'.val) :
    IsRegularPair j (pathLocus j.val [j'.val]) := by
  have h3 : j.val + 3 ≤ n := by omega
  have hl : leftStrand j = windowIdx h3 0 := Fin.ext rfl
  have hr : rightStrand j = windowIdx h3 1 := Fin.ext (by simp [windowIdx, rightStrand])
  obtain ⟨hd, he⟩ := isRegularUpTo_after_linear (F := descendingSecond h3)
    (d := windowX h3 0 0 - windowX h3 1 1) (w := startX (windowIdx h3 0) (windowIdx h3 0))
    (w' := startX (windowIdx h3 0) (windowIdx h3 1)) (cd := 1)
    (descendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowU_free_startX h3 _ _ _ _) (descendingSecond_sub_mem h3).2.2
    (sub_mem (windowX_free h3 (by decide)) (windowX_free h3 (by decide)))
    (startX_ne (.inr (windowIdx_ne h3 (by decide)))) (isRegularUpTo_windowU_descending h3)
    isUnit_one (one_mem _)
    (by rw [one_mul, sub_sub_cancel_left]; exact neg_mem (windowX_free h3 (by decide)))
    (descendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowU_free_startX h3 _ _ _ _) (startX_ne (.inr (windowIdx_ne h3 (by decide))))
    (descendingFirst_insert_free h3 (by decide) (by decide) (by decide) (by decide))
    (windowU_free_startX h3 _ _ _ _)
  refine IsRegularPair.of_polynomials (Z' := pathLocus j'.val [j.val])
    (fun w => swapPoint_mem_pathLocus_iff) (cutsOutIdeal_descendingSecond h3)
    (fun z => by rw [← hjj]; exact isPath_descending_iff h3) ?_ ?_
  · rw [hl, hr]
    exact hd
  · rw [hl, hr]
    exact he

end OblomkovRozansky
