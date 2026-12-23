import Canon.InfinityCat.LeftCofinal
import Canon.Lemmas.SSet.CofilteredNerve
import Canon.Lemmas.SSet.NerveOppositeCategory
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.KanExtensions.NerveCofinal

/-!
# Functors with filtered commas are right cofinal

If for a functor `J : U ⥤ C` the arrows from values of `J` to each object form a filtered category,
the nerve of `J` is right cofinal.

## Main results

* `InfinityCat.isRightCofinal_nerveMap_of_isFiltered_costructuredArrow`
-/

universe v w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- **A functor with filtered commas has a right cofinal nerve.** -/
theorem isRightCofinal_nerveMap_of_isFiltered_costructuredArrow {U C : Type (v + 1)}
    [Category.{v} U] [Category.{v} C] (J : U ⥤ C)
    (h : ∀ c, IsFiltered (CostructuredArrow J c)) : IsRightCofinal (nerveMap J) := by
  have hc : InfinityCat.IsCofinal (nerveMap J.op) := by
    have := KanExtensions.isCofinal_comp_nerveMap_of_isContractible_structuredArrow.{v, v + 1}
      (Iso.refl J.op) (𝟙 _) fun d => by
      have := h d.unop
      have : IsCofiltered (StructuredArrow d J.op) :=
        IsCofiltered.of_equivalence (costructuredArrowOpEquivalence J d.unop)
      have := (baseChange.isPullback (nerveMap (StructuredArrow.proj d J.op))
        (𝟙 _)).isIso_fst_of_isIso
      exact KanExtensions.isContractible_of_isWeakEquivalence_toPt
        ((baseChange.isWeakEquivalence_toPt_iff_of_map
          ((baseChange.complex (nerveMap (StructuredArrow.proj d J.op)) (𝟙 _)).ι ≫ snd _ _)
          (Canon.IsWeakEquivalence.of_isIso _)).2
            (isWeakEquivalence_toPt_of_isContractible
              (isContractible_nerve_of_isCofiltered.{v, v + 1} (I := StructuredArrow d J.op))))
    rw [Category.id_comp] at this
    exact (Export.isCofinal_iff_o _).2 this
  have h' : InfinityCat.IsCofinal (nerveMap J.op ≫ (SSet.nerveOppositeIso _).hom) := hc.comp_iso _
  rw [show nerveMap J.op ≫ (SSet.nerveOppositeIso _).hom =
    (SSet.nerveOppositeIso _).hom ≫ opFunctor.map (nerveMap J) from rfl] at h'
  exact (isCofinal_iso_comp_iff _ _).1 h'

end SatakeTheory.RankOne.InfinityCat
