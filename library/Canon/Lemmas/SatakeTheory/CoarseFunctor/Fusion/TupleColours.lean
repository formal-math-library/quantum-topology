import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantMonoidal

/-!
# Single sections as tuples in one position

Tuples of sections over one space form a symmetric monoidal infinity-category. Its objects over
the pointed set with one element are the tuples in one position, that is single sections: a
symmetric monoidal functor from sections with their tensor product that sends a section to itself
is an equivalence on homotopy categories.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.constantMonoidal`: tuples of sections with their tensor product.
* `SatakeTheory.CoarseFunctor.isEquivalence_homotopyColours`: single sections are tuples in one
  position.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral InfinityCat.Operators

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]

/-- Tuples of sections over one space, as a symmetric monoidal infinity-category. -/
abbrev constantMonoidal (hb : leftFibrations b) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) : SymmetricMonoidalInfinityCategory.{w} :=
  ⟨constantFamily b p, constantFamily.proj b p, isSymmetricMonoidal_constantFamily hb hp hpart⟩

/-- The underlying map of a functor that sends a section to itself as a tuple. -/
theorem isEquivalence_underlyingMap_of_ofSections (hb : leftFibrations b)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    {e : sectionsOn p b ⟶ constantFamily b p}
    (he : e ≫ constantFamily.proj b p = coCartesianSectionsProj p (b ▷ NFin.{w}))
    (h : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫ e =
      constantFamily.ofSections b p) : IsEquivalence (underlyingMap e he) := by
  have := InfinityCat.quasicategory_tensorObj B NFin.{w}
  have := (isSymmetricMonoidal_constantFamily hb hp hpart).isCoCartesianFibration.1
  have : Quasicategory (tupleFibre (constantOperations Z) (snd _ _ ≫ b) p
      (ComposableArrows.mk₀ (FinPtd.of.{w} 1))) :=
    quasicategory_fibre (constantFamily.proj b p) (nerveEquiv.symm (FinPtd.of 1))
  let j : pullback (SSet.const (nerveEquiv.symm (Operation.identity (π := 𝟭 FinPtd.{w})
      (FinPtd.of 1) (0 : Fin 1))) : Δ[0] ⟶ _) (constantOperations Z) ⟶ Z :=
    pullback.snd _ _ ≫ snd _ _
  have hj : IsIso j := by
    refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (lift (SSet.const _) (𝟙 Z))
      ((SSet.comp_const _ _).trans (lift_fst _ _).symm), ?_, ?_⟩
    · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (pullback.lift_snd _ _ _)).trans
        (Eq.trans ?_ (Category.id_comp _).symm))
      exact CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans
        ((congrArg (j ≫ ·) (lift_fst _ _)).trans ((SSet.comp_const _ _).trans
          ((SSet.comp_const _ _).symm.trans pullback.condition)))) ((Category.assoc _ _ _).trans
            ((congrArg (j ≫ ·) (lift_snd _ _)).trans (Category.comp_id _)))
    · exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)
  have key : underlyingMap e he = correspondenceFamily.sectionsToFibre (X := FinPtd.of 1)
      (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z)
        (snd _ _ ≫ b) p b j (Category.assoc _ _ _) :=
    (cancel_mono (Subcomplex.ι _)).1 ((underlyingMap_ι e he).trans (h.trans
      (Subcomplex.lift_ι _ _).symm))
  rw [key]
  exact LanglandsTheory.LevelFibre.isEquivalence_sectionsToFibre _ _ _ _ _ _ _ hp
    (MarkedPair.descends_of_isIso hp.1 _)

/-- **Single sections are tuples in one position**: symmetric monoidal functors from sections with
their tensor product to tuples of sections that send a section to itself are equivalences on
homotopy categories. -/
theorem isEquivalence_homotopyColours (hb : leftFibrations b) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p)
    (hs : IsSymmetricMonoidal (coCartesianSectionsProj p (b ▷ NFin.{w})))
    {e : sectionsOn p b ⟶ constantFamily b p}
    (he : IsSymMonFunctor (coCartesianSectionsProj p (b ▷ NFin.{w})) (constantFamily.proj b p) e)
    (h : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫ e =
      constantFamily.ofSections b p) :
    (homotopyColours (C := ⟨sectionsOn p b, coCartesianSectionsProj p (b ▷ NFin.{w}), hs⟩)
      (D := constantMonoidal hb hp hpart) he).IsEquivalence :=
  isEquivalence_colourMap
    (C := ⟨sectionsOn p b, coCartesianSectionsProj p (b ▷ NFin.{w}), hs⟩)
    (D := constantMonoidal hb hp hpart) he
    (isEquivalence_underlyingMap_of_ofSections hb hp hpart he.1 h)

end SatakeTheory.CoarseFunctor

end
