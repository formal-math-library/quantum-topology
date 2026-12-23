import Canon.Lemmas.InfinityCat.RelativeNerveSectionsKernel
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.RanContractible.Proofs.MapComparisonEquivalence

/-!
# Levelwise equivalences give equivalences of sections

For a natural transformation of diagrams of Kan complexes that is levelwise a weak homotopy
equivalence, the map of sections of the relative nerves is one: on the fibres it is a value of the
transformation. So connectedness of the sections passes back along it.

## Main results

* `InfinityCat.Monadicity.isWeakEquivalence_postcomp_nerveMapNat`
* `InfinityCat.Monadicity.subsingleton_π₀_sections`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.Monadicity

open _root_.InfinityCat _root_.InfinityCat.Monadicity

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {α : G ⟶ F}

/-- **A levelwise weak equivalence of diagrams of Kan complexes is one on sections.** -/
theorem isWeakEquivalence_postcomp_nerveMapNat (hG : ∀ i, SSet.KanComplex (G.obj i))
    (hF : ∀ i, SSet.KanComplex (F.obj i)) (h : ∀ i, HigherCat.IsWeakEquivalence (α.app i))
    {K : SSet.{u}} (b : K ⟶ nerve I) :
    HigherCat.IsWeakEquivalence
      (mapOver.postcomp b (nerveMapNat α) (nerveMapNat_proj α)) := by
  refine mapOver.isWeakEquivalence_postcomp_of_fibrewise b (leftFibrations_proj G hG)
    (leftFibrations_proj F hF) _ _ fun s => ?_
  obtain ⟨X, hX⟩ : ∃ X, objVertex X = b.app _ s :=
    ⟨(b.app _ s).obj' 0, ComposableArrows.ext₀ rfl⟩
  rw [← hX]
  let e := (isPullback_valueIncl G X).isoPullback
  let e' := (isPullback_valueIncl F X).isoPullback
  refine HigherCat.IsWeakEquivalence.of_comp_left (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  have key : e.hom ≫ pullback.map (Export.relativeNerve.proj G)
      (SSet.const (X := Δ[0]) (objVertex X)) (Export.relativeNerve.proj F)
      (SSet.const (objVertex X)) (nerveMapNat α) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (nerveMapNat_proj α).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) = α.app X ≫ e'.hom := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [e, e', pullback.map, Category.assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc]
    exact valueIncl_nerveMapNat α X
  rw [key]
  exact (h X).comp (HigherCat.isWeakEquivalence_of_isIso e'.hom)

/-- **Connectedness of sections passes back along levelwise weak equivalences.** -/
theorem subsingleton_π₀_sections (hG : ∀ i, SSet.KanComplex (G.obj i))
    (hF : ∀ i, SSet.KanComplex (F.obj i)) (h : ∀ i, HigherCat.IsWeakEquivalence (α.app i))
    {K : SSet.{u}} (b : K ⟶ nerve I)
    [Subsingleton (SSet.π₀ (mapOver b (Export.relativeNerve.proj F)))] :
    Subsingleton (SSet.π₀ (mapOver b (Export.relativeNerve.proj G))) :=
  (isWeakEquivalence_postcomp_nerveMapNat hG hF h b).bijective_mapπ₀.1.subsingleton

end SatakeTheory.RankOne.InfinityCat.Monadicity

end
