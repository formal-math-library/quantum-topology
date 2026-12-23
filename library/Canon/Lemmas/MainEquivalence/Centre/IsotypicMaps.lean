import Canon.MainEquivalence.FixedPart
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Maps from an object on which a finite group acts by a character

Let a finite group act on all objects of a category with a shift.  Maps on which it acts by a
character factor through the summand of this character.  If this summand `E` has no maps to its
shifts, and only scalar endomorphisms, then composites of maps `M ⟶ M⟦i⟧` and `M ⟶ N` with this
character are zero or multiples of `M ⟶ N`.

## Main results

* `SatakeTheory.MainEquivalence.comp_shift_eq_zero`
* `SatakeTheory.MainEquivalence.exists_comp_shift_eq_smul`
-/

noncomputable section

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] {k : Type*} [Field k] [CharZero k] [Preadditive C] [Linear k C]
  [IsIdempotentComplete C] {F : Type*} [Group F] [Finite F] (ρ : F →* CatCenter C) (α : F →* kˣ)

/-- Maps from an object on which a finite group acts by a character factor through the part of this
character. -/
theorem isotypicPart_comp {M N : C} {a : M ⟶ N} (h : ∀ z, (ρ z).app M ≫ a = (α z : k) • a) :
    (fixedPartπ k (twistAction ρ α)).app M ≫ (fixedPartι k (twistAction ρ α)).app M ≫ a = a := by
  have h₁ (z) : a ≫ (twistAction ρ α z).app N = a := by
    rw [twistAction_app, Linear.comp_smul]
    exact (inv_smul_eq_iff₀ (α z).ne_zero).2 (((ρ z).naturality a).trans (h z))
  have h₂ := comp_fixedPartπ_ι k (twistAction ρ α) h₁
  have h₃ := (fixedPartπ k (twistAction ρ α)).naturality_assoc a
    ((fixedPartι k (twistAction ρ α)).app N)
  rw [(fixedPartι k (twistAction ρ α)).naturality a] at h₃
  exact h₃.symm.trans h₂

variable [HasShift C ℤ] {M N : C} {i : ℤ} (g : M ⟶ M⟦i⟧) {v : M ⟶ N}
  (hv : ∀ z, (ρ z).app M ≫ v = (α z : k) • v)

include hv

theorem comp_shift_eq (h : ∀ z, (ρ z).app M ≫ g ≫ v⟦i⟧' = (α z : k) • (g ≫ v⟦i⟧' )) :
    g ≫ v⟦i⟧' = (fixedPartπ k (twistAction ρ α)).app M ≫
      ((fixedPartι k (twistAction ρ α)).app M ≫ g ≫ ((fixedPartπ k (twistAction ρ α)).app M)⟦i⟧' ) ≫
        ((fixedPartι k (twistAction ρ α)).app M ≫ v)⟦i⟧' := by
  have h₁ := isotypicPart_comp ρ α h
  nth_rw 1 [← isotypicPart_comp ρ α hv] at h₁
  simpa using h₁.symm

theorem comp_shift_eq_zero (h : ∀ z, (ρ z).app M ≫ g ≫ v⟦i⟧' = (α z : k) • (g ≫ v⟦i⟧' ))
    (h' : ∀ g : (isotypicPart ρ α).obj M ⟶ ((isotypicPart ρ α).obj M)⟦i⟧, g = 0) :
    g ≫ v⟦i⟧' = 0 := by
  rw [comp_shift_eq ρ α g hv h, h' (_ ≫ _), zero_comp, comp_zero]

theorem exists_comp_shift_eq_smul {g : M ⟶ M⟦(0 : ℤ)⟧}
    (h : ∀ z, (ρ z).app M ≫ g ≫ v⟦(0 : ℤ)⟧' = (α z : k) • (g ≫ v⟦(0 : ℤ)⟧' ))
    (h' : ∀ g : (isotypicPart ρ α).obj M ⟶ (isotypicPart ρ α).obj M, ∃ c : k, g = c • 𝟙 _) :
    ∃ c : k, g ≫ v⟦(0 : ℤ)⟧' = c • (v ≫ (shiftFunctorZero C ℤ).inv.app N) := by
  have e := comp_shift_eq ρ α g hv h
  set p := (fixedPartπ k (twistAction ρ α)).app M
  set s := (fixedPartι k (twistAction ρ α)).app M
  obtain ⟨c, hc⟩ := h' ((s ≫ g ≫ p⟦(0 : ℤ)⟧' ) ≫ (shiftFunctorZero C ℤ).hom.app _)
  have h₁ : s ≫ g ≫ p⟦(0 : ℤ)⟧' = c • (shiftFunctorZero C ℤ).inv.app _ := by
    rw [← Category.comp_id (s ≫ g ≫ _), ← Iso.hom_inv_id_app, ← Category.assoc, hc,
      Linear.smul_comp]
    exact congrArg _ (Category.id_comp _)
  have h₂ := (shiftFunctorZero C ℤ).inv.naturality (s ≫ v)
  refine ⟨c, e.trans ?_⟩
  rw [h₁, Linear.smul_comp, Linear.comp_smul, ← h₂]
  congr 1
  simpa using isotypicPart_comp ρ α hv =≫ (shiftFunctorZero C ℤ).inv.app N

end SatakeTheory.MainEquivalence

end
