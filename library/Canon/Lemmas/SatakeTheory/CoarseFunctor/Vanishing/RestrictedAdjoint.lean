import Canon.InfinityCat.LinearLeftAdjoint
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Left adjoints between stable full subcategories

A left adjoint that carries one full subcategory into another restricts to a left adjoint, on
homotopy categories, and the restriction preserves small colimits if the inclusion does.

## Main results

* `SatakeTheory.exists_restrictedLeftAdjoint`: the restriction.
-/

universe w u

open CategoryTheory Simplicial SSet InfinityCat

namespace SatakeTheory

variable {C D : SSet.{u}} {P : Set (C _⦋0⦌)} {Q : Set (D _⦋0⦌)}

/-- **A left adjoint restricts** to full subcategories that it carries into each other. -/
theorem exists_restrictedLeftAdjoint {G : D ⟶ C}
    (h : LeftAdjointRestricts G (InfinityCat.fullSubcomplex C P) (InfinityCat.fullSubcomplex D Q))
    {g : (InfinityCat.fullSubcomplex D Q : SSet.{u}) ⟶ InfinityCat.fullSubcomplex C P}
    (hg : g ≫ (InfinityCat.fullSubcomplex C P).ι = (InfinityCat.fullSubcomplex D Q).ι ≫ G)
    (hι : SSet.PreservesSmallColimits.{w} (InfinityCat.fullSubcomplex C P).ι)
    (hP : IsStableCategory (InfinityCat.fullSubcomplex C P : SSet.{u}))
    (hQ : IsStableCategory (InfinityCat.fullSubcomplex D Q : SSet.{u})) :
    ∃ l : (InfinityCat.fullSubcomplex C P : SSet.{u}) ⟶ InfinityCat.fullSubcomplex D Q,
      SSet.PreservesSmallColimits.{w} l ∧
        Nonempty (StableHomotopy.map hP hQ l ⊣ StableHomotopy.map hQ hP g) := by
  obtain ⟨_, _, ⟨l, ⟨adj⟩⟩, h⟩ := h
  let m := Subcomplex.lift ((InfinityCat.fullSubcomplex C P).ι ≫ l.hom) (h l adj)
  have hm : m ≫ (InfinityCat.fullSubcomplex D Q).ι = (InfinityCat.fullSubcomplex C P).ι ≫ l.hom :=
    Subcomplex.lift_ι _ _
  refine ⟨m, (preservesSmallColimits_iff m).2 fun K hK c x hc =>
    isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_, ⟨?_⟩⟩
  · rw [Category.assoc, hm]
    exact adj.isColimitCocone_comp ((preservesSmallColimits_iff _).1 hι K hK c x hc)
  · obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι P
    obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι Q
    exact adj.homotopyCategoryAdjunction.restrictFullyFaithful
      (.ofFullyFaithful (hoFunctor.map (InfinityCat.fullSubcomplex C P).ι).toFunctor)
      (.ofFullyFaithful (hoFunctor.map (InfinityCat.fullSubcomplex D Q).ι).toFunctor)
      (eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
        ((congrArg hoFunctor.map hm.symm).trans (hoFunctor.map_comp _ _)))))
      (eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
        ((congrArg hoFunctor.map hg.symm).trans (hoFunctor.map_comp _ _)))))

end SatakeTheory
