/-
The cocompletion of a braided category is unique.
-/
import Canon.Lemmas.TensorCat.CocompletionInd

/-!
# Uniqueness of the cocompletion

## Main results

* `TensorCat.IsCocompletion.exists_braided_equivalence`: two cocompletions of a braided category `C`
  are equivalent by a braided monoidal functor that is the identity on `C`.
-/

universe v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] [Abelian D]
  {D' : Type u₃} [Category.{v} D'] [MonoidalCategory D'] [BraidedCategory D'] [Abelian D']
  {ι : C ⥤ D} [ι.Braided] {ι' : C ⥤ D'} [ι'.Braided]

/-- **Uniqueness of the cocompletion**: two cocompletions of a braided category `C` are equivalent
by a braided monoidal functor that is the identity on `C`. -/
theorem IsCocompletion.exists_braided_equivalence (h : IsCocompletion ι) (h' : IsCocompletion ι') :
    ∃ (E : D ≌ D') (_ : E.functor.Braided) (e : ι ⋙ E.functor ≅ ι'), NatTrans.IsMonoidal e.hom := by
  obtain ⟨E, ⟨e⟩⟩ := h.exists_equivalence_ind
  obtain ⟨E', ⟨e'⟩⟩ := h'.exists_equivalence_ind
  have := h.full
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h'.preservesColimits_tensorLeft
  have := h'.preservesColimits_tensorRight
  let i : ι ⋙ (E.trans E'.symm).functor ≅ ι' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (e ≪≫ e'.symm) E'.inverse ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ι' E'.unitIso.symm ≪≫ ι'.rightUnitor
  obtain ⟨m, hm⟩ := IndExtension.exists_braided h.exists_filtered_colimit h.isFinitelyPresentable i
    Functor.LaxBraided.braided Functor.LaxBraided.braided
  exact ⟨E.trans E'.symm, m, i, hm⟩

end TensorCat
