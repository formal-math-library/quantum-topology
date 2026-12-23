import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Retracts of the tensor product of a simple object and its dual

Let `V` be a simple object of a semisimple monoidal category, with only scalar endomorphisms.  Maps
from the unit to `V ⊗ Vᘁ` are unique up to a scalar.  So a retract of `V ⊗ Vᘁ` whose simple summands
are all isomorphic to the unit is zero or the unit.

## Main results

* `SatakeTheory.isZero_or_nonempty_iso`
* `SatakeTheory.exists_eq_comp_of_simple`
-/

open CategoryTheory Limits MonoidalCategory

namespace SatakeTheory

variable {C : Type*} [Category* C] [Preadditive C]

/-- An object of a semisimple category whose simple summands are all isomorphic to `T` is zero or
`T`, if it is a retract of an object to which there is at most one map from `T` up to a factor. -/
theorem isZero_or_nonempty_iso [IsIdempotentComplete C]
    (hsimple : ∀ V : C, ¬ IsZero V → ∃ (U : C) (i : U ⟶ V) (r : V ⟶ U), Simple U ∧ i ≫ r = 𝟙 U)
    {T W Q : C} (hT : ∀ f g : T ⟶ W, f ≠ 0 → ∃ t : T ⟶ T, g = t ≫ f) {j : Q ⟶ W} {q : W ⟶ Q}
    (hjq : j ≫ q = 𝟙 Q) (hQ : ∀ (U : C) (i : U ⟶ Q) (r : Q ⟶ U), Simple U → i ≫ r = 𝟙 U →
      Nonempty (U ≅ T)) : IsZero Q ∨ Nonempty (Q ≅ T) := by
  refine or_iff_not_imp_left.2 fun hQ₀ => ?_
  obtain ⟨U, i, r, hU, hir⟩ := hsimple Q hQ₀
  obtain ⟨e⟩ := hQ U i r hU hir
  obtain ⟨Q', s, t, hst, hts⟩ := IsIdempotentComplete.idempotents_split Q (𝟙 Q - r ≫ i)
    (by simp [reassoc_of% hir])
  have hsr : s ≫ r = 0 := by
    have : s ≫ (𝟙 Q - r ≫ i) = s := by rw [← hts, reassoc_of% hst]
    rw [← this, Preadditive.comp_sub, Preadditive.sub_comp]
    simp [hir]
  -- a simple summand of the complement would give a second map from `T`
  have hQ' : IsZero Q' := by
    by_contra h
    obtain ⟨U', i', r', hU', hir'⟩ := hsimple Q' h
    obtain ⟨e'⟩ := hQ U' (i' ≫ s) (t ≫ r') hU' (by simp [reassoc_of% hst, hir'])
    have hi : i ≠ 0 := fun h => Simple.not_isZero U
      ((IsZero.iff_id_eq_zero U).2 (by rw [← hir, h, zero_comp]))
    obtain ⟨τ, hτ⟩ := hT (e.inv ≫ i ≫ j) (e'.inv ≫ i' ≫ s ≫ j) fun h => hi (by
      have := congr(e.hom ≫ $h ≫ q)
      simpa [hjq] using this)
    have h₁ : e'.inv ≫ i' ≫ s = τ ≫ e.inv ≫ i := by simpa [hjq] using congr($hτ ≫ q)
    have h₂ : τ ≫ e.inv = 0 := by simpa [hir, hsr] using congr($h₁ ≫ r).symm
    rw [reassoc_of% h₂, zero_comp] at h₁
    have h₃ : i' ≫ s = 0 := by simpa using congr(e'.hom ≫ $h₁)
    refine Simple.not_isZero U' ((IsZero.iff_id_eq_zero U').2 ?_)
    rw [← hir', ← Category.comp_id i', ← hst, ← Category.assoc i' s t, h₃, zero_comp, zero_comp]
  have : 𝟙 Q - r ≫ i = 0 := by rw [← hts, hQ'.eq_of_tgt t 0, zero_comp]
  exact ⟨⟨r, i, (sub_eq_zero.1 this).symm, hir⟩ ≪≫ e⟩

/-- **Maps from the unit to `V ⊗ Vᘁ`** are unique up to a scalar if endomorphisms of `V` are. -/
theorem exists_eq_comp_of_simple {k : Type*} [Field k] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {V : C} [HasRightDual V]
    (hV : ∀ f g : V ⟶ V, f ≠ 0 → ∃ c : k, g = c • f) {f g : 𝟙_ C ⟶ V ⊗ (Vᘁ : C)} (hf : f ≠ 0) :
    ∃ t : 𝟙_ C ⟶ 𝟙_ C, g = t ≫ f := by
  let E := tensorRightHomEquiv (𝟙_ C) V (Vᘁ : C) V
  have hE (c : k) : E.symm (c • f) = c • E.symm f := by simp [E, tensorRightHomEquiv]
  have h₀ : E.symm f ≠ 0 := fun h => hf (E.symm.injective (by
    rw [h]; simp [E, tensorRightHomEquiv]))
  obtain ⟨c, hc⟩ := hV ((λ_ V).inv ≫ E.symm f) ((λ_ V).inv ≫ E.symm g) fun h =>
    h₀ (by simpa using congr((λ_ V).hom ≫ $h))
  refine ⟨c • 𝟙 _, E.symm.injective ?_⟩
  rw [Linear.smul_comp, Category.id_comp, hE]
  simpa using congr((λ_ V).hom ≫ $hc)

end SatakeTheory
