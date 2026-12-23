import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows from two adjunctions

Let `e₁ ⊣ c₁`, `e₂ ⊣ c₂` and `q ⊣ q'` be adjoint functors and `F ⋙ c₁ ≅ c₂ ⋙ q'`.  Then arrows
from `e₁ E` to values `F N` are arrows from `E` to `q' (c₂ N)`, that is, arrows from `e₂ (q E)` to
`N`: there are universal arrows from `e₁ E` to `F`, natural in `E`, and their targets are the values
of `q ⋙ e₂`.

## Main results

* `SatakeTheory.MainEquivalence.exists_natTrans_isUniversalArrowTo`: the natural universal arrows.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

/-- **Universal arrows from two adjunctions**: a functor that commutes with the right adjoints has
natural universal arrows from the values of the first left adjoint to those of the second. -/
theorem exists_natTrans_isUniversalArrowTo {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] {e₁ : A ⥤ B} {c₁ : B ⥤ A} (adj₁ : e₁ ⊣ c₁) {e₂ : C ⥤ D}
    {c₂ : D ⥤ C} (adj₂ : e₂ ⊣ c₂) {q : A ⥤ C} {q' : C ⥤ A} (adj : q ⊣ q') {F : D ⥤ B}
    (α : F ⋙ c₁ ≅ c₂ ⋙ q') :
    ∃ v : e₁ ⟶ q ⋙ e₂ ⋙ F, ∀ E, F.IsUniversalArrowTo (v.app E) := by
  let w : 𝟭 A ⟶ (q ⋙ e₂ ⋙ F) ⋙ c₁ := (adj.comp adj₂).unit ≫ (q ⋙ e₂).whiskerLeft α.inv
  let v : e₁ ⟶ q ⋙ e₂ ⋙ F :=
    { app := fun E => (adj₁.homEquiv _ _).symm (w.app E)
      naturality := fun _ _ f => by
        rw [← adj₁.homEquiv_naturality_left_symm, ← adj₁.homEquiv_naturality_right_symm]
        exact congrArg _ (w.naturality f) }
  have h (E : A) : adj₁.unit.app E ≫ c₁.map (v.app E) = w.app E :=
    (adj₁.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  refine ⟨v, fun E => (Functor.IsUniversalArrowTo.comp_iff (adj₁.isUniversalArrowTo_unit E) _).1 ?_⟩
  rw [h]
  exact (Functor.IsUniversalArrowTo.comp_iso_iff α.symm _).2
    ((adj.comp adj₂).isUniversalArrowTo_unit E)

end SatakeTheory.MainEquivalence
