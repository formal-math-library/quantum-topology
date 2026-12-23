import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Isomorphisms between formal sums with one distinguished summand

`Mat_.pack m A I` is the formal sum of `A` and `m` copies of `I`.  A morphism
`pack m A I ⟶ pack n B I` is an isomorphism in three cases used for the 2-arrows `ρ_{s,λ}` of a
2-representation of a Kac-Moody 2-category: a row `A ⟶ 0 ⊕ I ⊕ … ⊕ I` with a dual family, a column
`0 ⊕ I ⊕ … ⊕ I ⟶ B` with a dual family, and a single entry `A ⟶ B` that is an isomorphism.
-/

namespace CategoryTheory.Mat_

open Limits

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {A B I : 𝒞} {m n : ℕ}

/-- The formal sum of `A` and `m` copies of `I`. -/
abbrev pack (m : ℕ) (A I : 𝒞) : Mat_ 𝒞 := Mat_.mk (Option (Fin m)) fun a => a.elim A fun _ => I

/-- Composites through a formal sum without copies of `I` have a single summand. -/
private theorem comp_apply_pack_zero {M N : Mat_ 𝒞} (g : M ⟶ pack 0 A I) (f : pack 0 A I ⟶ N)
    (b : M.ι) (c : N.ι) : (g ≫ f) b c = g b none ≫ f none c := by
  rw [Mat_.comp_apply, Fintype.sum_option]
  simp

/-- A row `A ⟶ B ⊕ I ⊕ … ⊕ I` with `B` a zero object is an isomorphism when the entries
`A ⟶ I` have a dual family `u j : I ⟶ A`. -/
theorem isIso_of_row (f : pack m A I ⟶ pack n B I) (hm : m = 0) (hB : IsZero B)
    (u : Fin n → (I ⟶ A))
    (h₁ : ∀ i j : Fin n, u i ≫ f none (some j) = if i = j then 𝟙 I else 0)
    (h₂ : ∑ j : Fin n, f none (some j) ≫ u j = 𝟙 A) : IsIso f := by
  subst hm
  let g : pack n B I ⟶ pack 0 A I := fun b a =>
    match b, a with
    | none, none => 0
    | some j, none => u j
    | _, some i => i.elim0
  refine ⟨g, ?_, ?_⟩
  · funext a c
    match a, c with
    | none, none =>
      rw [Mat_.comp_apply, Fintype.sum_option, Mat_.id_apply_self]
      have h : f none none ≫ (0 : B ⟶ A) + ∑ j : Fin n, f none (some j) ≫ u j = 𝟙 A :=
        (congrArg (· + ∑ j : Fin n, f none (some j) ≫ u j) comp_zero).trans
          ((zero_add _).trans h₂)
      exact h
    | some i, _ => exact i.elim0
    | _, some i => exact i.elim0
  · funext b b'
    rw [comp_apply_pack_zero]
    match b, b' with
    | none, none => exact hB.eq_of_src _ _
    | none, some j =>
      rw [Mat_.id_apply_of_ne _ _ _ (by simp)]
      exact zero_comp
    | some i, none => exact hB.eq_of_tgt _ _
    | some i, some j =>
      by_cases h : i = j
      · subst h
        rw [Mat_.id_apply_self]
        exact (h₁ i i).trans (if_pos rfl)
      · rw [Mat_.id_apply_of_ne _ _ _ (by simpa using h)]
        exact (h₁ i j).trans (if_neg h)

/-- A column `A ⊕ I ⊕ … ⊕ I ⟶ B` with `A` a zero object is an isomorphism when the entries
`I ⟶ B` have a dual family `v j : B ⟶ I`. -/
theorem isIso_of_column (f : pack m A I ⟶ pack n B I) (hn : n = 0) (hA : IsZero A)
    (v : Fin m → (B ⟶ I))
    (h₁ : ∀ i j : Fin m, f (some i) none ≫ v j = if i = j then 𝟙 I else 0)
    (h₂ : ∑ j : Fin m, v j ≫ f (some j) none = 𝟙 B) : IsIso f := by
  subst hn
  let g : pack 0 B I ⟶ pack m A I := fun b a =>
    match b, a with
    | none, none => 0
    | none, some j => v j
    | some i, _ => i.elim0
  refine ⟨g, ?_, ?_⟩
  · funext a a'
    rw [comp_apply_pack_zero]
    match a, a' with
    | none, none => exact hA.eq_of_src _ _
    | none, some j => exact hA.eq_of_src _ _
    | some i, none =>
      rw [Mat_.id_apply_of_ne _ _ _ (by simp)]
      exact comp_zero
    | some i, some j =>
      by_cases h : i = j
      · subst h
        rw [Mat_.id_apply_self]
        exact (h₁ i i).trans (if_pos rfl)
      · rw [Mat_.id_apply_of_ne _ _ _ (by simpa using h)]
        exact (h₁ i j).trans (if_neg h)
  · funext b c
    match b, c with
    | none, none =>
      rw [Mat_.comp_apply, Fintype.sum_option, Mat_.id_apply_self]
      have h : (0 : B ⟶ A) ≫ f none none + ∑ j : Fin m, v j ≫ f (some j) none = 𝟙 B :=
        (congrArg (· + ∑ j : Fin m, v j ≫ f (some j) none) zero_comp).trans
          ((zero_add _).trans h₂)
      exact h
    | some i, _ => exact i.elim0
    | _, some i => exact i.elim0

/-- With no copies of `I` on either side, a morphism is an isomorphism when its only entry
is. -/
theorem isIso_of_entry (f : pack m A I ⟶ pack n B I) (hm : m = 0) (hn : n = 0)
    [IsIso (f none none)] : IsIso f := by
  subst hm hn
  let g : pack 0 B I ⟶ pack 0 A I := fun b a =>
    match b, a with
    | none, none => inv (f none none)
    | some i, _ => i.elim0
    | _, some i => i.elim0
  refine ⟨g, ?_, ?_⟩
  · funext a c
    match a, c with
    | none, none =>
      rw [comp_apply_pack_zero, Mat_.id_apply_self]
      exact IsIso.hom_inv_id (f none none)
    | some i, _ => exact i.elim0
    | _, some i => exact i.elim0
  · funext b c
    match b, c with
    | none, none =>
      rw [comp_apply_pack_zero, Mat_.id_apply_self]
      exact IsIso.inv_hom_id (f none none)
    | some i, _ => exact i.elim0
    | _, some i => exact i.elim0

end CategoryTheory.Mat_
