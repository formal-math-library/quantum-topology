import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Universal arrows pulled back and tensored

A universal arrow for pullback of sheaves along a universally left adjointable map, pulled back
along a base change and tensored with a sheaf from the new base, is universal.

## Main results

* `SatakeTheory.isUniversalArrowTo_pullback_tensor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral SSet

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P}
  {b : Q ⟶ B} {r : B ⟶ S}

/-- Universal arrows, pulled back and tensored with sheaves from the new base, are universal. -/
theorem isUniversalArrowTo_pullback_tensor (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left)
    (sq : IsPullback q.hom.left b.hom.left p.hom.left r.hom.left)
    {e : colourPullback p ⋙ colourPullback q ≅ colourPullback r ⋙ colourPullback b}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h)
    {F : sheafColours P} {E : sheafColours S} {η : F ⟶ (colourPullback p).obj E}
    (hη : (colourPullback p).IsUniversalArrowTo η) (K : sheafColours B) :
    (colourPullback b).IsUniversalArrowTo
      (((colourPullback q).map η ≫ e.hom.app E) ▷ (colourPullback b).obj K ≫
        μ (colourPullback b) ((colourPullback r).obj E) K) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  exact isUniversalArrowTo_whiskerRight_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (hp.of_isPullback hp' sq) (isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
      (hp.isLeftAdjointableAt_field (𝟙 S)).isKeptUniversal_of_isPullback hp' sq w hζ) hη
        fun A => (he A).choose_spec) K

end SatakeTheory
