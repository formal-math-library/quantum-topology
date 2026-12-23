import Canon.Lemmas.MainEquivalence.LinearFunctions.Coordinates
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Data.Multiset.ZeroCons

/-!
# Linear coordinates are independent

Let the coordinates be the values of a map `α : F.obj N ⟶ 𝟙_ D` at elements of `N`. If `N` is the
sum of the unit objects of these elements, then a map to `N` is determined by its composite with
`α`.

## Main result

* `MainEquivalence.HasCoordinates.injective_comp`: maps are determined by their values.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal

namespace MainEquivalence

variable {C : Type*} [Category* C] [MonoidalCategory C] [HasZeroMorphisms C] {D : Type*}
  [Category* D] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {I : Type*}

/-- **Linear coordinates are independent**: a map into their object is determined by its values. -/
theorem HasCoordinates.injective_comp {N : C} {a : I → (𝟙_ C ⟶ N)}
    (ha : Nonempty (IsColimit (Cofan.mk N a))) {α : F.obj N ⟶ 𝟙_ D}
    (h : HasCoordinates F fun j => ε F ≫ F.map (a j) ≫ α) (M : C) :
    Function.Injective fun φ : M ⟶ N => F.map φ ≫ α := by
  classical
  obtain ⟨b, β, t, hβ, ⟨hc⟩, ht⟩ := h
  obtain ⟨ha⟩ := ha
  obtain ⟨A, rfl⟩ := (hβ N).2 α
  let r : b ⟶ N := hc.desc (Cofan.mk N fun m => if h : ∃ j, {j} = m then a h.choose else 0)
  have hr : A ≫ r = 𝟙 N := ha.hom_ext fun ⟨j⟩ => by
    have h₁ : a j ≫ A = t {j} := (hβ _).1 (by simpa using (ht [j]).symm)
    have h₂ : ∃ i, ({i} : Multiset I) = {j} := ⟨j, rfl⟩
    have h₃ : t {j} ≫ r = a j := (hc.fac _ ⟨{j}⟩).trans
      ((dif_pos h₂).trans (congrArg a (Multiset.singleton_inj.1 h₂.choose_spec)))
    change a j ≫ A ≫ r = a j ≫ 𝟙 N
    rw [← Category.assoc, h₁, h₃, Category.comp_id]
  intro φ φ' hφ
  have h₁ : φ ≫ A = φ' ≫ A := (hβ M).1 (by simpa using hφ)
  rw [← Category.comp_id φ, ← hr, ← Category.assoc, h₁, Category.assoc, hr, Category.comp_id]

end MainEquivalence
