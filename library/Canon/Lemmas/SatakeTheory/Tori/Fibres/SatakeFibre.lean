import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.NoPositions

/-!
# The fibres of the family over the sources of a map of colours

A tuple without colours has the same fibre in the automorphic family and in the family with the
sources of a map as colours.

## Main results

* `SatakeTheory.isIso_fibreMap_of_card_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory AlgebraicGeometry InfinityCat
  DerivedGeometry ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsTheory (exists_proj_eq_of_card_eq_zero hom_ext_of_card_eq_zero)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The fibres over a tuple without colours agree.** -/
theorem isIso_fibreMap_of_card_eq_zero
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
    {Y : HeckeActionOperad.{u + 1}}
    (hY : (FactorisationOperad.toFinPtd.obj (HeckeActionOperad.algebraPart.obj Y)).card = 0) :
    IsIso (fibreMap (p := satakeFamily.proj hχ S) (q := globalAutomorphicFamily.proj χ hχ)
      (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S) rfl (nerveEquiv.symm Y)) := by
  set θ := fibreMap (p := satakeFamily.proj hχ S) (q := globalAutomorphicFamily.proj χ hχ)
    (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S) rfl (nerveEquiv.symm Y)
  let X₀ := HeckeActionOperad.algebraPart.obj Y
  have hX : (nerveMap HeckeActionOperad.algebraPart).app (op ⦋0⦌) (nerveEquiv.symm Y) =
    ComposableArrows.mk₀ X₀ := ComposableArrows.ext₀ rfl
  obtain ⟨v, hv⟩ : ∃ v : (representationFamily X BG) _⦋0⦌,
      (representationFamily.proj X BG).app _ v = ComposableArrows.mk₀ X₀ :=
    exists_proj_eq_of_card_eq_zero _ _ _ hY
  let a := (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y)).ι
  have hcol : a ≫ globalAutomorphicFamily.keepColours χ hχ ≫ automorphicFamily.proj k H X =
      SSet.const (ComposableArrows.mk₀ X₀) :=
    (a ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans ((Category.assoc _ _ _).symm.trans
      ((fibre_ι_comp (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) =≫
        nerveMap HeckeActionOperad.algebraPart).trans
          ((SSet.const_comp _ _).trans (congrArg _ hX))))
  have hsq : a ≫ globalAutomorphicFamily.keepColours χ hχ =
      (SSet.const v : _ ⟶ representationFamily X BG) ≫ S := by
    rw [← cancel_mono (automorphicFamily k H X).ι]
    refine hom_ext_of_card_eq_zero _ _ _ (X := X₀) (by exact hY) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hcol)
    · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((_ ≫= hS).trans ?_))
      rw [SSet.const_comp, hv]
  let m : (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      satakeFamily hχ S := pullback.lift a (SSet.const v) hsq
  have hm : m ≫ satakeFamily.proj hχ S = SSet.const (nerveEquiv.symm Y) :=
    (pullback.lift_fst_assoc a (SSet.const v) hsq (globalAutomorphicFamily.proj χ hχ)).trans
      (fibre_ι_comp (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y))
  let ν := SSet.Subcomplex.lift m (range_le_fibre _ _ _ hm)
  have h₁ : ν ≫ θ = 𝟙 _ := by
    rw [← cancel_mono (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y)).ι]
    simp only [θ, ν, fibreMap, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.Subcomplex.lift_ι_assoc, Category.id_comp, m, a, pullback.lift_fst]
  have hθ : θ ≫ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y)).ι =
      (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Y)).ι ≫ pullback.fst _ S :=
    SSet.Subcomplex.lift_ι _ _
  refine ⟨ν, ?_, h₁⟩
  rw [← cancel_mono (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Y)).ι]
  simp only [ν, Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst]
    exact hθ
  · rw [Category.assoc, pullback.lift_snd, SSet.comp_const]
    refine hom_ext_of_card_eq_zero _ _ _ (X := X₀) (by exact hY) ?_ ?_
    · exact (SSet.const_comp _ _).trans (congrArg _ hv)
    · have hsnd : pullback.snd _ S ≫ representationFamily.proj X BG =
          satakeFamily.proj hχ S ≫ nerveMap HeckeActionOperad.algebraPart :=
        (pullback.snd _ S ≫= hS.symm).trans ((Category.assoc _ _ _).symm.trans
          ((pullback.condition.symm =≫ _).trans ((Category.assoc _ _ _).trans
            ((pullback.fst _ S ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans
              (Category.assoc _ _ _).symm))))
      exact (Category.assoc _ _ _).trans ((_ ≫= hsnd).trans ((Category.assoc _ _ _).symm.trans
        ((fibre_ι_comp (satakeFamily.proj hχ S) (nerveEquiv.symm Y) =≫
          nerveMap HeckeActionOperad.algebraPart).trans
            ((SSet.const_comp _ _).trans (congrArg _ hX)))))

end SatakeTheory

end
