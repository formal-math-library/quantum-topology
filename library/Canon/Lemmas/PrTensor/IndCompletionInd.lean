/-
The conditions for an ind-completion compared with the category of ind-objects.
-/
import Canon.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.IndObjects

/-!
# Ind-completions and ind-objects

`PrTensor.IsIndCompletion I` lists conditions on a functor `I : M₀ ⥤ M`.  They single out the
category `Ind M₀` of ind-objects with its Yoneda embedding, up to equivalence.

## Main results

* `PrTensor.isIndCompletion_iff_equivalence_ind`: the conditions hold if and only if an equivalence
  of `M` with `Ind M₀` carries `I` to the Yoneda embedding.
-/

universe u

open CategoryTheory

namespace PrTensor

/-- A functor `I : M₀ ⥤ M` satisfies the conditions of `PrTensor.IsIndCompletion` if and only if
there is an equivalence of `M` with the category of ind-objects of `M₀` that carries `I` to the
Yoneda embedding. -/
theorem isIndCompletion_iff_equivalence_ind {M₀ : Type (u + 1)} [Category.{u} M₀]
    {M : Type (u + 1)} [Category.{u} M] (I : M₀ ⥤ M) :
    IsIndCompletion I ↔ ∃ E : M ≌ Ind M₀, Nonempty (I ⋙ E.functor ≅ Ind.yoneda) where
  mp h := by
    have := h.full
    have := h.faithful
    have := h.hasFilteredColimits
    exact PrTensorLemmas.exists_equivalence_ind h.isFinitelyPresentable_obj h.exists_isColimit
  mpr := by
    rintro ⟨E, ⟨e⟩⟩
    have h := PrTensorLemmas.indCompletion_of_equivalence I Ind.yoneda E e
      PrTensorLemmas.isFinitelyPresentable_indYoneda_obj PrTensorLemmas.exists_isColimit_indYoneda
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end PrTensor
