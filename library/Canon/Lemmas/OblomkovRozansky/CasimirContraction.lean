/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.RootForms

/-!
# The Casimir operator on forms, for one copy of the unipotent radical

Let the operators of the roots of one copy extend to an action of all matrix units that commutes
with those of the other copies.  On the forms of a fixed weight for that copy the Casimir
operator `∑ E_ij E_ji` is, up to twice the anticommutator of the differential with the contraction
by the opposite roots, triangular for the height of the forms with a scalar on the diagonal.  So a
fixed polynomial in it is null-homotopic on these forms.

## Main definitions

* `OblomkovRozansky.casimirOperator`, `OblomkovRozansky.weightForms`,
  `OblomkovRozansky.casimirTriangular`, `OblomkovRozansky.casimirPolynomial`.

## Main results

* `OblomkovRozansky.aeval_casimirTriangular_eq_zero`: the polynomial kills the forms of a weight.
-/

noncomputable section

open MatrixFactorization Polynomial

namespace OblomkovRozansky

variable {n ℓ : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A root in the copy `k`. -/
def copyRoot (k : Fin ℓ) : Root n 1 ↪ Root n ℓ :=
  ⟨fun a => a.moveTo k, fun _ _ e =>
    Root.ext (Subsingleton.elim _ _) (congrArg Root.row e :) (congrArg Root.col e :)⟩

theorem copyRoot_apply (k : Fin ℓ) (a : Root n 1) : copyRoot k a = a.moveTo k :=
  rfl

/-- Operators with the brackets of the matrix units that give the operators of the roots of the
copy `k` and commute with the others. -/
structure IsMatrixUnitAction (L : Root n ℓ → Module.End ℂ W) (k : Fin ℓ)
    (E : Fin n → Fin n → Module.End ℂ W) : Prop where
  operator_eq : ∀ a : Root n ℓ, a.copy = k → L a = E a.row a.col
  commute : ∀ a : Root n ℓ, a.copy ≠ k → ∀ i j, Commute (L a) (E i j)
  commutator : ∀ i j p q, E i j * E p q - E p q * E i j =
    (if j = p then E i q else 0) - if q = i then E p j else 0

variable (E : Fin n → Fin n → Module.End ℂ W)

/-- The Casimir operator `∑ E_ij E_ji`. -/
def casimirOperator : Module.End ℂ W :=
  ∑ i, ∑ j, E i j * E j i

/-- The weight of a root for the copy `k`. -/
def rootShift (k : Fin ℓ) (a : Root n ℓ) : Fin n → ℂ :=
  if a.copy = k then Pi.single a.row 1 - Pi.single a.col 1 else 0

/-- The weight of the coefficient of `ξ^T` in a form of weight `μ` for the copy `k`. -/
def formWeight (k : Fin ℓ) (μ : Fin n → ℂ) (T : Finset (Root n ℓ)) : Fin n → ℂ :=
  μ + ∑ a ∈ T, rootShift k a

/-- The forms of weight `μ` for the copy `k`. -/
def weightForms (k : Fin ℓ) (μ : Fin n → ℂ) : Submodule ℂ (Finset (Root n ℓ) → W) where
  carrier := {x | ∀ T i, E i i (x T) = formWeight k μ T i • x T}
  add_mem' {x y} hx hy T i := by simp [hx T i, hy T i]
  zero_mem' T i := by simp
  smul_mem' c x hx T i := by simp [hx T i, smul_comm c]

/-- The height of a root. -/
def rootHeight (a : Root n 1) : ℕ :=
  (a.col : ℕ) - a.row

/-- The height of a monomial in the copy `k`. -/
def formHeight (k : Fin ℓ) (T : Finset (Root n ℓ)) : ℕ :=
  ∑ a : Root n 1, if copyRoot k a ∈ T then rootHeight a else 0

/-- The diagonal of the Casimir operator on the forms of weight `μ`, up to the anticommutator. -/
def casimirValue (k : Fin ℓ) (μ : Fin n → ℂ) (T : Finset (Root n ℓ)) : ℂ :=
  ∑ i, formWeight k μ T i ^ 2 +
    ∑ a : Root n 1, (if copyRoot k a ∈ T then (-1 : ℂ) else 1) *
      (formWeight k μ T a.row - formWeight k μ T a.col)

/-- The polynomial that is null-homotopic on the forms of weight `μ`. -/
def casimirPolynomial (k : Fin ℓ) (μ : Fin n → ℂ) : ℂ[X] :=
  (∏ T : Finset (Root n ℓ), (X - C (casimirValue k μ T))) ^
    (formHeight k (Finset.univ : Finset (Root n ℓ)) + 1)

theorem casimirPolynomial_ne_zero (k : Fin ℓ) (μ : Fin n → ℂ) : casimirPolynomial k μ ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun _ _ => X_sub_C_ne_zero _)

/-- The operators opposite to those of the roots of the copy `k`. -/
def lowerRoot (k : Fin ℓ) (a : Root n ℓ) : Module.End ℂ W :=
  if a.copy = k then E a.col a.row else 0

/-- The difference of the two diagonal entries of a root. -/
abbrev diagonalRoot (a : Root n 1) : Module.End ℂ W :=
  E a.row a.row - E a.col a.col

/-- The Casimir operator less twice the anticommutator of the differential with the contraction
by the opposite roots. -/
def casimirTriangular (L : Root n ℓ → Module.End ℂ W) (k : Fin ℓ) :
    Module.End ℂ (Finset (Root n ℓ) → W) :=
  formsMap (Root n ℓ) (casimirOperator E) - (2 : ℂ) •
    (rootDifferential L * contractForms (lowerRoot E k) +
      contractForms (lowerRoot E k) * rootDifferential L)

variable {E} {L : Root n ℓ → Module.End ℂ W} {k₀ k : Fin ℓ}

/-- A generator lowers the weight by its root. -/
theorem formsExt_mem_weightForms (a : Root n ℓ) {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k μ) : formsExt a x ∈ weightForms E k (μ - rootShift k a) :=
  fun T i => by
    show E i i (if a ∈ T then _ else _) = _ • (if a ∈ T then _ else _)
    split_ifs with h
    · rw [map_smul, hx, smul_comm]
      congr 1
      unfold formWeight
      rw [← Finset.add_sum_erase _ _ h]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · simp

/-- Removing a generator raises the weight by its root. -/
theorem formsInt_mem_weightForms (a : Root n ℓ) {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k μ) : formsInt a x ∈ weightForms E k (μ + rootShift k a) :=
  fun T i => by
    show E i i (if a ∈ T then 0 else _) = _ • (if a ∈ T then 0 else _)
    split_ifs with h
    · simp
    · rw [map_smul, hx, smul_comm]
      congr 1
      unfold formWeight
      rw [Finset.sum_insert h]
      simp only [Pi.add_apply]
      ring

/-- The height of a monomial with a root exchanged. -/
theorem formHeight_exchange {b c : Root n 1} {T : Finset (Root n ℓ)} (hb : copyRoot k b ∈ T)
    (hc : copyRoot k c ∉ T.erase (copyRoot k b)) :
    formHeight k (insert (copyRoot k c) (T.erase (copyRoot k b))) + rootHeight b =
      formHeight k T + rootHeight c := by
  classical
  simp only [formHeight, ← Finset.sum_filter]
  have he : ({a | copyRoot k a ∈ insert (copyRoot k c) (T.erase (copyRoot k b))} : Finset _) =
      insert c (({a | copyRoot k a ∈ T} : Finset (Root n 1)).erase b) := by
    ext a
    simp
  rw [he, Finset.sum_insert (by simpa using hc),
    ← Finset.add_sum_erase _ _ (show b ∈ ({a | copyRoot k a ∈ T} : Finset _) by simpa using hb)]
  ring

theorem rootHeight_lt_of_col_eq {b c : Root n 1} (h : b.col = c.col) :
    rootHeight b < rootHeight c ↔ c.row < b.row := by
  have h1 : (c.row : ℕ) < c.col := c.row_lt_col
  have h2 : (b.row : ℕ) < c.col := h ▸ b.row_lt_col
  rw [Fin.lt_def, rootHeight, rootHeight, h]
  omega

theorem rootHeight_lt_of_row_eq {b c : Root n 1} (h : b.row = c.row) :
    rootHeight b < rootHeight c ↔ b.col < c.col := by
  have h1 : (c.row : ℕ) < c.col := c.row_lt_col
  have h2 : (c.row : ℕ) < b.col := h ▸ b.row_lt_col
  rw [Fin.lt_def, rootHeight, rootHeight, h]
  omega

/-- The Casimir operator is central. -/
theorem commute_casimirOperator (hc : ∀ i j k l, E i j * E k l - E k l * E i j =
    (if j = k then E i l else 0) - if l = i then E k j else 0) (k l : Fin n) :
    Commute (casimirOperator E) (E k l) := by
  have h : ∀ i j, E i j * E j i * E k l - E k l * (E i j * E j i) =
      E i j * ((if i = k then E j l else 0) - if l = j then E k i else 0) +
        ((if j = k then E i l else 0) - if l = i then E k j else 0) * E j i := fun i j => by
    rw [← hc, ← hc]
    noncomm_ring
  rw [commute_iff_eq, ← sub_eq_zero, casimirOperator, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, h, mul_sub, sub_mul,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => if i = k then E i j * E j l else 0),
    Finset.sum_comm (f := fun i j => if l = i then E k j * E j i else 0)]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  abel

/-- The Casimir operator through the roots. -/
theorem casimirOperator_eq
    (hc : ∀ i j p q, E i j * E p q - E p q * E i j =
      (if j = p then E i q else 0) - if q = i then E p j else 0) :
    casimirOperator E =
      ∑ i, E i i * E i i + ∑ a : Root n 1, diagonalRoot E a +
        (2 : ℂ) • ∑ a : Root n 1, E a.col a.row * E a.row a.col := by
  classical
  have h3 : ∀ (f : Fin n → Fin n → Module.End ℂ W), ∑ i, ∑ j, f i j =
      ∑ i, f i i + ∑ a : Root n 1, (f a.row a.col + f a.col a.row) := fun f => by
    have hlt : ∀ g : Fin n → Fin n → Module.End ℂ W,
        ∑ a : Root n 1, g a.row a.col = ∑ i, ∑ j, if i < j then g i j else 0 := fun g => by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_of_injective (fun a : Root n 1 => (a.row, a.col))
        (fun a b e => Root.ext (Subsingleton.elim _ _) (congrArg Prod.fst e) (congrArg Prod.snd e))
        _ _ (fun p hp => if_neg fun h => hp ⟨⟨0, p.1, p.2, h⟩, rfl⟩)
        fun a => (if_pos a.row_lt_col).symm
    rw [Finset.sum_add_distrib, hlt, hlt fun i j => f j i,
      Finset.sum_comm (f := fun i j => if i < j then f j i else 0), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    calc ∑ j, f i j = ∑ j, ((if j = i then f i i else 0) +
          ((if i < j then f i j else 0) + if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun j _ => by
          rcases lt_trichotomy i j with h | rfl | h <;>
            simp [*, LT.lt.ne, LT.lt.ne', LT.lt.not_gt]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (by simp)]
  rw [casimirOperator, h3, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [two_smul]
  have h := hc a.row a.col a.col a.row
  rw [if_pos rfl, if_pos rfl, sub_eq_iff_eq_add] at h
  rw [h, diagonalRoot]
  abel

variable (hE : IsMatrixUnitAction L k₀ E)
include hE

/-- A matrix unit shifts the weight. -/
theorem formsMap_mem_weightForms (k l : Fin n) {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k₀ μ) :
    formsMap (Root n ℓ) (E k l) x ∈ weightForms E k₀ (μ + (Pi.single k 1 - Pi.single l 1)) :=
  fun T i => by
    have h := LinearMap.congr_fun (hE.commutator i i k l) (x T)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at h
    rw [formsMap_apply, h, hx, map_smul]
    simp only [formWeight, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> subst_vars <;> simp_all <;> module

/-- The operator of a root shifts the weight by the root. -/
theorem formsMap_operator_mem_weightForms (a : Root n ℓ) {μ : Fin n → ℂ}
    {x : Finset (Root n ℓ) → W} (hx : x ∈ weightForms E k₀ μ) :
    formsMap (Root n ℓ) (L a) x ∈ weightForms E k₀ (μ + rootShift k₀ a) := fun T i => by
  by_cases ha : a.copy = k₀
  · rw [hE.operator_eq a ha, rootShift, if_pos ha]
    exact formsMap_mem_weightForms hE a.row a.col hx T i
  · rw [formsMap_apply, ← Module.End.mul_apply, ← (hE.commute a ha i i).eq, Module.End.mul_apply,
      hx, map_smul, rootShift, if_neg ha, add_zero]

/-- The weight is preserved by the differential. -/
theorem rootDifferential_mem_weightForms {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k₀ μ) : rootDifferential L x ∈ weightForms E k₀ μ := by
  rw [rootDifferential, rootBracket, LinearMap.sub_apply]
  simp only [LinearMap.sum_apply]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ => ?_)
    (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun j _ => ?_)
  · rw [Module.End.mul_apply]
    convert formsExt_mem_weightForms a (formsMap_operator_mem_weightForms hE a hx) using 2
    abel
  · rw [Module.End.mul_apply, Module.End.mul_apply]
    convert formsExt_mem_weightForms (Root.mk a.copy a.row j j.2.1)
      (formsExt_mem_weightForms (Root.mk a.copy j a.col j.2.2)
        (formsInt_mem_weightForms a hx)) using 2
    simp only [rootShift]
    split_ifs <;> abel

/-- The weight is preserved by the contraction with the opposite roots. -/
theorem contractForms_mem_weightForms {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k₀ μ) : contractForms (lowerRoot E k₀) x ∈ weightForms E k₀ μ := by
  rw [contractForms, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Module.End.mul_apply]
  by_cases ha : a.copy = k₀
  · rw [lowerRoot, if_pos ha]
    convert formsMap_mem_weightForms hE a.col a.row (formsInt_mem_weightForms a hx) using 2
    rw [rootShift, if_pos ha]
    abel
  · rw [lowerRoot, if_neg ha, map_zero, LinearMap.zero_apply]
    exact zero_mem _

/-- The Casimir operator preserves the weight. -/
theorem formsMap_casimir_mem_weightForms {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k₀ μ) :
    formsMap (Root n ℓ) (casimirOperator E) x ∈ weightForms E k₀ μ := fun T i => by
  rw [formsMap_apply, ← Module.End.mul_apply, ← (commute_casimirOperator hE.commutator i i).eq,
    Module.End.mul_apply, hx, map_smul]

/-- The Casimir operator commutes with the operators of the roots. -/
theorem commute_casimirOperator_operator (a : Root n ℓ) : Commute (casimirOperator E) (L a) := by
  by_cases ha : a.copy = k₀
  · rw [hE.operator_eq a ha]
    exact commute_casimirOperator hE.commutator _ _
  · exact Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
      ((hE.commute a ha i j).symm.mul_left (hE.commute a ha j i).symm)

/-- The part of the anticommutator that raises the height. -/
theorem rootDifferential_contractForms_lowerRoot :
    rootDifferential L * contractForms (lowerRoot E k₀) +
        contractForms (lowerRoot E k₀) * rootDifferential L =
      formsMap (Root n ℓ) (∑ a : Root n 1, E a.col a.row * E a.row a.col) +
        ∑ a : Root n 1, formsMap (Root n ℓ) (diagonalRoot E a) *
          (formsExt (copyRoot k₀ a) * formsInt (copyRoot k₀ a)) +
        ∑ b : Root n 1, ∑ c : Root n 1, if rootHeight c < rootHeight b then
          formsMap (Root n ℓ) (E b.row b.col * E c.col c.row - E c.col c.row * E b.row b.col) *
            (formsExt (copyRoot k₀ b) * formsInt (copyRoot k₀ c)) else 0 := by
  classical
  let V := formsMap (I := Root n ℓ) (W := W)
  let e : Root n 1 → Module.End ℂ (Finset (Root n ℓ) → W) := fun a => formsExt (copyRoot k₀ a)
  let ι : Root n 1 → Module.End ℂ (Finset (Root n ℓ) → W) := fun a => formsInt (copyRoot k₀ a)
  let g : Root n 1 → Root n 1 → Module.End ℂ (Finset (Root n ℓ) → W) := fun b c =>
    V (E b.row b.col * E c.col c.row - E c.col c.row * E b.row b.col) * (e b * ι c)
  have hlow : ∀ c : Root n 1, (∑ b, if rootHeight b < rootHeight c then g b c else 0) =
      ∑ j : {j : Fin n // (copyRoot k₀ c).row < j ∧ j < (copyRoot k₀ c).col},
        (V (E ↑j c.row) *
            (e (Root.mk c.copy j c.col j.2.2) * ι c) -
          V (E c.col ↑j) *
            (e (Root.mk c.copy c.row j j.2.1) * ι c)) := fun c => by
    rw [Finset.sum_sub_distrib]
    calc _ = (∑ b : Root n 1, if c.row < b.row ∧ b.col = c.col then
            V (E b.row c.row) * (e b * ι c) else 0) -
          ∑ b : Root n 1, if b.row = c.row ∧ b.col < c.col then
            V (E c.col b.col) * (e b * ι c) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [g, hE.commutator, map_sub, apply_ite V, map_zero, sub_mul, ite_mul, zero_mul]
          have hc : (c.row : ℕ) < c.col := c.row_lt_col
          by_cases h₁ : b.col = c.col <;> by_cases h₂ : b.row = c.row
          · simp [h₁, h₂, rootHeight]
          · simp [h₁, h₂, Ne.symm h₂, rootHeight_lt_of_col_eq h₁]
          · simp [h₁, h₂, rootHeight_lt_of_row_eq h₂]
            split_ifs <;> simp
          · simp [h₁, h₂, Ne.symm h₂]
      _ = _ := by
          refine congrArg₂ (· - ·) ?_ ?_
          · refine (Fintype.sum_of_injective
              (fun j : {j : Fin n // c.row < j ∧ j < c.col} => Root.mk c.copy j c.col j.2.2)
              (fun j k e => Subtype.ext (congrArg Root.row e)) _ _ (fun b hb => ?_)
              fun j => ?_).symm
            · rw [if_neg]
              rintro ⟨h, h'⟩
              exact hb ⟨⟨b.row, h, h' ▸ b.row_lt_col⟩, Root.ext (Subsingleton.elim _ _) rfl h'.symm⟩
            · rw [if_pos ⟨j.2.1, rfl⟩]
          · refine (Fintype.sum_of_injective
              (fun j : {j : Fin n // c.row < j ∧ j < c.col} => Root.mk c.copy c.row j j.2.1)
              (fun j k e => Subtype.ext (congrArg Root.col e)) _ _ (fun b hb => ?_)
              fun j => ?_).symm
            · rw [if_neg]
              rintro ⟨h, h'⟩
              exact hb ⟨⟨b.col, h ▸ b.row_lt_col, h'⟩, Root.ext (Subsingleton.elim _ _) h.symm rfl⟩
            · rw [if_pos ⟨rfl, j.2.2⟩]
  have heq : ∀ c : Root n 1, (∑ b, if rootHeight b = rootHeight c then g b c else 0) =
      V (diagonalRoot E c) * (e c * ι c) := fun c => by
    rw [Finset.sum_eq_single c (fun b _ hb => ?_) (by simp), if_pos rfl]
    · simp only [g, hE.commutator, if_pos, diagonalRoot]
    · by_cases h : rootHeight b = rootHeight c
      · have h₁ : b.col ≠ c.col := fun e => hb (Root.ext (Subsingleton.elim _ _) (le_antisymm
          (not_lt.1 fun hl => by have := (rootHeight_lt_of_col_eq e).2 hl; omega)
          (not_lt.1 fun hl => by have := (rootHeight_lt_of_col_eq e.symm).2 hl; omega)) e)
        have h₂ : b.row ≠ c.row := fun e => hb (Root.ext (Subsingleton.elim _ _) e (le_antisymm
          (not_lt.1 fun hl => by have := (rootHeight_lt_of_row_eq e.symm).2 hl; omega)
          (not_lt.1 fun hl => by have := (rootHeight_lt_of_row_eq e).2 hl; omega)))
        rw [if_pos h]
        simp [g, hE.commutator, h₁, Ne.symm h₂]
      · rw [if_neg h]
  have hsplit : ∑ b, ∑ c, g b c = ∑ c, V (diagonalRoot E c) * (e c * ι c) +
      (∑ c, ∑ b, if rootHeight b < rootHeight c then g b c else 0) +
      ∑ b, ∑ c, if rootHeight c < rootHeight b then g b c else 0 := by
    rw [Finset.sum_comm (f := g),
      Finset.sum_comm (f := fun b c => if rootHeight c < rootHeight b then g b c else 0),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← heq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy (rootHeight b) (rootHeight c) with h | h | h <;>
      simp [h, LT.lt.ne, LT.lt.ne', LT.lt.not_gt]
  have hres : ∀ {M : Type _} [AddCommMonoid M] (f : Root n ℓ → M),
      (∀ a, a.copy ≠ k₀ → f a = 0) → ∑ a, f a = ∑ a : Root n 1, f (copyRoot k₀ a) :=
    fun f hf => (Fintype.sum_of_injective _ (copyRoot k₀).injective _ _
      (fun a ha => hf a fun e => ha ⟨a.moveTo 0, Root.ext e.symm rfl rfl⟩) fun a => rfl).symm
  have hval : ∀ a : Root n 1, lowerRoot E k₀ (copyRoot k₀ a) = E a.col a.row ∧
      L (copyRoot k₀ a) = E a.row a.col := fun a =>
    ⟨if_pos rfl, hE.operator_eq _ rfl⟩
  have hoff : ∀ a : Root n ℓ, a.copy ≠ k₀ → lowerRoot E k₀ a = (0 : Module.End ℂ W) :=
    fun a ha => if_neg ha
  rw [show rootDifferential L = ∑ a : Root n ℓ, (formsExt a * formsMap (Root n ℓ) (L a) -
      ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
        formsExt (Root.mk a.copy a.row j j.2.1) * formsExt (Root.mk a.copy j a.col j.2.2) *
          formsInt a) from (Finset.sum_sub_distrib _ _).symm,
    forms_contraction_anticommutator L (lowerRoot E k₀)]
  have h1 : ∑ b, ∑ c, V (L b * lowerRoot E k₀ c - lowerRoot E k₀ c * L b) *
      (formsExt b * formsInt c) = ∑ b, ∑ c, g b c := by
    rw [hres]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hres]
      · simp only [hval]
        rfl
      · intro c hc
        simp [hoff c hc]
    · intro b hb
      refine Finset.sum_eq_zero fun c _ => ?_
      have : L b * lowerRoot E k₀ c - lowerRoot E k₀ c * L b = 0 := by
        rw [lowerRoot]
        split_ifs
        · rw [(hE.commute b hb c.col c.row).eq, sub_self]
        · simp
      rw [this, map_zero, zero_mul]
  have h2 : V (∑ a, lowerRoot E k₀ a * L a) =
      V (∑ a : Root n 1, E a.col a.row * E a.row a.col) := by
    rw [hres _ fun a ha => by rw [hoff a ha, zero_mul]]
    simp only [hval]
  rw [h1, h2, hres _ fun a ha => Finset.sum_eq_zero fun j _ => by
      rw [hoff _ (show (Root.mk a.copy a.row j.1 j.2.1).copy ≠ k₀ from ha), map_zero, zero_mul],
    hres _ fun a ha => Finset.sum_eq_zero fun j _ => by
      rw [hoff _ (show (Root.mk a.copy j.1 a.col j.2.2).copy ≠ k₀ from ha), map_zero, zero_mul]]
  rw [hsplit, Finset.sum_congr rfl fun c _ => hlow c]
  dsimp only [g, V, e, ι, copyRoot_apply, Root.moveTo]
  simp only [Finset.sum_sub_distrib, lowerRoot, if_true]
  abel

/-- **The Casimir operator is triangular up to the anticommutator.** -/
theorem casimirTriangular_apply {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k₀ μ) {T : Finset (Root n ℓ)}
    (hlow : ∀ U, formHeight k₀ U < formHeight k₀ T → x U = 0) :
    casimirTriangular E L k₀ x T = casimirValue k₀ μ T • x T := by
  classical
  have hR : (∑ b : Root n 1, ∑ c : Root n 1, if rootHeight c < rootHeight b then
      formsMap (Root n ℓ) (E b.row b.col * E c.col c.row - E c.col c.row * E b.row b.col) *
        (formsExt (copyRoot k₀ b) * formsInt (copyRoot k₀ c)) else 0 :
        Module.End ℂ (Finset (Root n ℓ) → W)) x T = 0 := by
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h
    · rw [Module.End.mul_apply, formsMap_apply]
      have h0 : (formsExt (copyRoot k₀ b) * formsInt (copyRoot k₀ c) :
          Module.End ℂ (Finset (Root n ℓ) → W)) x T = 0 := by
        show (if copyRoot k₀ b ∈ T then _ • (if copyRoot k₀ c ∈ T.erase (copyRoot k₀ b) then 0
          else _ • x _) else (0 : W)) = 0
        split_ifs with hb hc
        · rw [smul_zero]
        · have := formHeight_exchange hb hc
          rw [hlow _ (by omega), smul_zero, smul_zero]
        · rfl
      rw [h0, map_zero]
    · rfl
  have hH : ∀ a, diagonalRoot E a (x T) =
      (formWeight k₀ μ T a.row - formWeight k₀ μ T a.col) • x T :=
    fun a => by rw [diagonalRoot, LinearMap.sub_apply, hx, hx, sub_smul]
  rw [casimirTriangular, rootDifferential_contractForms_lowerRoot hE,
    casimirOperator_eq hE.commutator, map_add, map_add, map_smul,
    LinearMap.sub_apply, Pi.sub_apply, LinearMap.smul_apply, Pi.smul_apply]
  simp only [LinearMap.add_apply, Pi.add_apply]
  rw [hR, add_zero]
  simp only [LinearMap.smul_apply, Pi.smul_apply,
    formsMap_apply, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, hx T, map_smul,
    hH, smul_smul]
  simp only [← Module.End.mul_apply, formsExt_mul_formsInt, apply_ite (diagonalRoot E _),
    map_zero, hH]
  simp only [casimirValue, ite_mul, one_mul, neg_one_mul, add_smul, Finset.sum_smul,
    Finset.smul_sum, smul_add, pow_two]
  have : ∀ a : Root n 1, (if copyRoot k₀ a ∈ T then
        -(formWeight k₀ μ T a.row - formWeight k₀ μ T a.col) else
      formWeight k₀ μ T a.row - formWeight k₀ μ T a.col) • x T =
        (formWeight k₀ μ T a.row - formWeight k₀ μ T a.col) • x T -
          (2 : ℂ) • if copyRoot k₀ a ∈ T then
            (formWeight k₀ μ T a.row - formWeight k₀ μ T a.col) • x T else 0 :=
    fun a => by split_ifs <;> module
  simp only [this, Finset.sum_sub_distrib]
  abel

/-- The triangular operator preserves the weight. -/
theorem casimirTriangular_mem_weightForms {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k₀ μ) : casimirTriangular E L k₀ x ∈ weightForms E k₀ μ :=
  Submodule.sub_mem _ (formsMap_casimir_mem_weightForms hE hx) (Submodule.smul_mem _ _
    (Submodule.add_mem _ (rootDifferential_mem_weightForms hE (contractForms_mem_weightForms hE hx))
      (contractForms_mem_weightForms hE (rootDifferential_mem_weightForms hE hx))))

/-- **The polynomial of a weight kills the triangular operator on its forms.** -/
theorem aeval_casimirTriangular_eq_zero {μ : Fin n → ℂ} {x : Finset (Root n ℓ) → W}
    (hx : x ∈ weightForms E k₀ μ) :
    aeval (casimirTriangular E L k₀) (casimirPolynomial k₀ μ) x = 0 := by
  classical
  set B := casimirTriangular E L k₀
  have hBmem : ∀ {z}, z ∈ weightForms E k₀ μ → B z ∈ weightForms E k₀ μ := fun hz =>
    casimirTriangular_mem_weightForms hE hz
  have hpoly : ∀ (Q : ℂ[X]) (j : ℕ) (z : Finset (Root n ℓ) → W), z ∈ weightForms E k₀ μ →
      (∀ U, formHeight k₀ U < j → z U = 0) → aeval B Q z ∈ weightForms E k₀ μ ∧
        (∀ U, formHeight k₀ U < j → aeval B Q z U = 0) ∧
          ∀ U, formHeight k₀ U = j → aeval B Q z U = Q.eval (casimirValue k₀ μ U) • z U := by
    intro Q j
    induction Q using Polynomial.induction_on with
    | C c =>
      intro z hz hk
      exact ⟨by simpa using Submodule.smul_mem _ c hz,
        fun U hU => by simp [hk U hU], fun U _ => by simp⟩
    | add P Q hP hQ =>
      intro z hz hk
      obtain ⟨h₁, h₂, h₃⟩ := hP z hz hk
      obtain ⟨h₁', h₂', h₃'⟩ := hQ z hz hk
      exact ⟨by simpa using add_mem h₁ h₁', fun U hU => by simp [h₂ U hU, h₂' U hU],
        fun U hU => by simp [h₃ U hU, h₃' U hU, add_smul]⟩
    | monomial m c ih =>
      intro z hz hk
      obtain ⟨h₁, h₂, h₃⟩ := ih z hz hk
      have hsucc : aeval B (C c * X ^ (m + 1)) z = B (aeval B (C c * X ^ m) z) := by
        rw [pow_succ', ← mul_assoc, mul_comm (C c) X, mul_assoc, map_mul, aeval_X]
        rfl
      rw [hsucc]
      refine ⟨hBmem h₁, fun U hU => ?_, fun U hU => ?_⟩
      · rw [casimirTriangular_apply hE h₁ fun V hV => h₂ V (hV.trans hU), h₂ U hU,
          smul_zero]
      · rw [casimirTriangular_apply hE h₁ fun V hV => h₂ V (hU ▸ hV), h₃ U hU,
          smul_smul]
        simp [pow_succ]
        ring_nf
  set P₀ : ℂ[X] := ∏ T : Finset (Root n ℓ), (X - C (casimirValue k₀ μ T)) with hP₀
  have hP₀eval : ∀ U : Finset (Root n ℓ), P₀.eval (casimirValue k₀ μ U) = 0 := fun U => by
    rw [hP₀, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ U) (by simp)
  have hpow : ∀ j, aeval B (P₀ ^ j) x ∈ weightForms E k₀ μ ∧
      ∀ U, formHeight k₀ U < j → aeval B (P₀ ^ j) x U = 0 := by
    intro j
    induction j with
    | zero => exact ⟨by simpa using hx, fun U hU => absurd hU (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨h₁, h₂, h₃⟩ := hpoly P₀ j _ ih.1 ih.2
      rw [pow_succ', map_mul, Module.End.mul_apply]
      refine ⟨h₁, fun U hU => ?_⟩
      rcases (Nat.lt_succ_iff.1 hU).lt_or_eq with hU' | hU'
      · exact h₂ U hU'
      · rw [h₃ U hU', hP₀eval, zero_smul]
  have hzero : aeval B (casimirPolynomial k₀ μ) x = 0 := funext fun U => (hpow _).2 U <|
    Nat.lt_succ_iff.2 (Finset.sum_le_sum fun a _ => by
      simp only [Finset.mem_univ, if_true]
      split_ifs <;> simp)
  exact hzero

end OblomkovRozansky
