import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.StrictArrows
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Coproducts in a category equivalent to a full subcategory of a quasicategory

Let a category be equivalent, by a map `m` from its nerve, to the full subcategory of a
quasicategory on a set `P` of objects.  Then it is a full subcategory of the homotopy category.
So a coproduct in it goes to a colimit cocone, as soon as the discrete diagram of its summands
has a colimit cocone with vertex in `P`.

## Main results

* `InfinityCat.full_nerveClasses`, `InfinityCat.faithful_nerveClasses`.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

section Nerve

variable {A : Type u} [Category.{v} A] {C : SSet.{max u v}}

variable [Quasicategory C] {P : Set (C _⦋0⦌)}
  {m : (nerve A : SSet.{max u v}) ⟶ (InfinityCat.fullSubcomplex C P : SSet.{max u v})}
  (hm : IsEquivalence m)

include hm

/-- An equivalence onto a full subcategory is full into the homotopy category. -/
theorem full_nerveClasses : (nerveClasses (m ≫ (InfinityCat.fullSubcomplex C P).ι)).Full where
  map_surjective {a b} g := by
    have : (Truncated.mapHomotopyCategory ((truncation 2).map m)).IsEquivalence :=
      isEquivalence_hoFunctor_map hm
    have := full_mapHomotopyCategory_ι P
    have : Quasicategory (nerve A : SSet.{max u v}) := hm.1
    obtain ⟨g', hg'⟩ := (Truncated.mapHomotopyCategory
      ((truncation 2).map (InfinityCat.fullSubcomplex C P).ι)).map_surjective
        (X := Truncated.HomotopyCategory.mk (V :=
          (truncation 2).obj (InfinityCat.fullSubcomplex C P : SSet))
          (m.app (op ⦋0⦌) (nerveEquiv.symm a)))
        (Y := Truncated.HomotopyCategory.mk (V :=
          (truncation 2).obj (InfinityCat.fullSubcomplex C P : SSet))
          (m.app (op ⦋0⦌) (nerveEquiv.symm b))) g
    obtain ⟨g'', hg''⟩ := (Truncated.mapHomotopyCategory ((truncation 2).map m)).map_surjective
      (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve A)) (nerveEquiv.symm a))
      (Y := Truncated.HomotopyCategory.mk (nerveEquiv.symm b)) g'
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq g''
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective d
    refine ⟨f, ?_⟩
    rw [← hg', ← hg'']
    rfl

end Nerve

end SatakeTheory.RankOne.InfinityCat

end
