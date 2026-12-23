import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColourMoves

/-!
# Colours of symmetric sheaves as objects with an action

The permutations of the labels of a symmetric sheaf near tuples of points act on its colour.

## Main definitions

* `SatakeTheory.MainEquivalence.actedColour`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

open NewLabels

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O) {n : ℕ}
  (M : ActedSheaf (s := fun σ : Equiv.Perm (Labels.{u} n) => spreadDiagonal X W σ)
    fun σ τ => (spreadDiagonal_comp X W τ σ).symm)

/-- The permutations of the labels of a symmetric sheaf are invertible on its colour. -/
theorem isIso_colourMove (σ : Equiv.Perm (Labels.{u} n)) : IsIso (colourMove R M σ) := by
  have h := R.isStronglyCocartesian_restrictHom (permutation σ) M.obj
  have : IsIso (R.restrictHom (permutation σ) M.obj).total :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso P (colour.map (permutation σ)) _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this ((R.colour n).mapIso (M.move σ)).isIso_inv

theorem colourMove_one : colourMove R M 1 = 𝟙 _ :=
  have := isIso_colourMove R M 1
  (cancel_epi (colourMove R M 1)).1 ((colourMove_comp R 1 1).trans (Category.comp_id _).symm)

/-- **The colour of a symmetric sheaf** near tuples of points, with the permutations of the
labels. -/
def actedColour : Deck.ActedOver P fun σ : Equiv.Perm (Fin (n + 1)) =>
    (colour.map (permutation (Equiv.ulift.{u}.permCongr.symm σ⁻¹)) :
      wholeObj.{u} n ⟶ wholeObj n) where
  obj := (R.colour n).obj M.obj
  obj_eq := @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ (isHomLift_colourMove R (M := M) 1)
  move σ :=
    ⟨colourMove R M (Equiv.ulift.permCongr.symm σ⁻¹), colourMove R M (Equiv.ulift.permCongr.symm σ),
      (colourMove_comp R _ _).trans ((congrArg (colourMove R M) (by ext; simp)).trans
        (colourMove_one R M)),
      (colourMove_comp R _ _).trans ((congrArg (colourMove R M) (by ext; simp)).trans
        (colourMove_one R M))⟩
  isHomLift_move σ := isHomLift_colourMove R _
  move_mul σ τ := (congrArg (colourMove R M) (by ext; simp)).trans (colourMove_comp R _ _).symm

end SatakeTheory.MainEquivalence
