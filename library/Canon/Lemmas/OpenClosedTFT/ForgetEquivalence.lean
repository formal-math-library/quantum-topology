/-
Sequences of circles and intervals against all compact oriented one-manifolds.
-/
import Canon.Bordism.OpenClosed.Word
import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorPrecomp
import Canon.Lemmas.OpenClosedBordism.WordObjects

/-!
# Open-closed theories on all one-manifolds

The inclusion of `2Cob^ext` on sequences into the category of all compact oriented one-manifolds
is a braided equivalence, so restriction along it is an equivalence of the categories of braided
functors.

## Main results

* `OpenClosedWord.isEquivalence_forget`: the inclusion is an equivalence.
* `OpenClosedWord.isEquivalence_precomp_forget`: restriction along it is an equivalence.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace OpenClosedWord

/-- Every one-manifold is isomorphic to that of a sequence. -/
instance : forget.EssSurj where
  mem_essImage X :=
    let ⟨l, hl⟩ := X.nonempty_iso_ofSeq
    ⟨⟨l⟩, hl⟩

/-- The inclusion into all one-manifolds is an equivalence. -/
theorem isEquivalence_forget : forget.IsEquivalence where

/-- The inclusion into all one-manifolds is braided. -/
instance : forget.Braided where
  braided X Y :=
    (congrArg _ (forget_exchange X Y)).trans (Iso.hom_inv_id_assoc (tensorIso X Y) _)

/-- Restriction to sequences is an equivalence of the categories of braided functors. -/
theorem isEquivalence_precomp_forget (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [BraidedCategory V] : (BraidedFunctor.precomp V forget).IsEquivalence :=
  have := isEquivalence_forget
  BraidedFunctor.isEquivalence_precomp V forget

end OpenClosedWord
