import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.WordClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomologicalCones

/-!
# The functors of the braid words are homological
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace WebsterWilliamson.OpenBraid

attribute [local instance] HasDerivedCategory.standard sheafLinear directImagePlusCommShift

variable {n : ℕ} (t : ℤ)

theorem isHomological_wordFunctor (w : List (Fin (n - 1) × Bool)) (c : ℤ) :
    (wordFunctor t w ⋙ HomologicalComplex.eval _ _ c).IsHomological := by
  induction w generalizing c with
  | nil =>
    by_cases h : c = 0
    · subst h
      have := (hasUniversalElement_hypercohomology ℂ (TopCat.of
        (OpenBraid ([] : List (Fin (n - 1) × Bool)))) t).isHomological
      exact .of_iso (Functor.isoWhiskerRight
        (HomologicalComplex.singleCompEvalIsoSelf _ (.up ℤ) 0).symm (hypercohomologyPlus _ t))
    · have h₁ (X) : IsZero ((wordFunctor t ([] : List (Fin (n - 1) × Bool)) ⋙
          HomologicalComplex.eval _ _ c).obj X) :=
        (hypercohomologyPlus _ t).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)
      have : (wordFunctor t ([] : List (Fin (n - 1) × Bool)) ⋙
        HomologicalComplex.eval _ _ c).PreservesZeroMorphisms := ⟨fun X _ => (h₁ X).eq_of_src _ _⟩
      exact ⟨fun T _ => ShortComplex.exact_of_isZero_X₂ _ (h₁ T.obj₂)⟩
  | cons l w ih =>
    have (c : ℤ) : ((directImagePlus ℂ (TopCat.ofHom (tail (l := l))) ⋙ wordFunctor t w) ⋙
        HomologicalComplex.eval _ _ c).IsHomological :=
      have := ih c
      inferInstanceAs (directImagePlus ℂ (TopCat.ofHom (tail (l := l))) ⋙
        wordFunctor t w ⋙ HomologicalComplex.eval _ _ c).IsHomological
    obtain ⟨i, _ | _⟩ := l
    · exact (nonempty_coconeOf t i w).elim fun C => C.isHomological c
    · let Γ := closedSections ℂ (X := TopCat.of (OpenBraid ((i, true) :: w))) (firstWall _ w)
      let := Γ.rightDerivedPlusCommShift
      have := Γ.isTriangulated_rightDerivedFunctorPlus
      exact (nonempty_coneOf t i w).elim fun C => C.isHomological c

end WebsterWilliamson.OpenBraid
