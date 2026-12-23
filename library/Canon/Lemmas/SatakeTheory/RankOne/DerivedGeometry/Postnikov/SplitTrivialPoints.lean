import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.SquareLoops
import Canon.Lemmas.InfinityCat.LocalAtlas
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# Diagrams of points in the image of an atlas on the square of `T ⊕ N`

Let `p : E ⟶ V` be an atlas with backward lifts and `V` local along the square of the split
extension `T ⊕ N`.  A diagram of points of `V` on the square with values in the image over the
cospan has all its values in the image.  So a left fibration over `V` whose base change to the
atlas is local is local at the components of a section with values over the image, and so is
a homotopy retract of it over the base.

## Main results

* `DerivedGeometry.bijective_homologyZeroMap_splitBottom`: the bottom of the square on `H₀`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k] (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N]

omit [Algebra ℚ k] in
/-- The bottom of the square of a split extension is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_splitBottom (m : ℕ) :
    Function.Bijective (homologyZeroMap (splitSquareZero k T N (m : ℤ)).bottom) := by
  let S := splitSquareZero k T N (m : ℤ)
  have hA := squareZeroShift_connective k T N (Int.natCast_nonneg m)
  refine ⟨Function.LeftInverse.injective (g := homologyZeroMap S.baseRetraction) fun x => ?_,
    fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
    rw [homologyZeroMap_zeroCycleClass, homologyZeroMap_zeroCycleClass]
    refine congrArg (zeroCycleClass (commQuotient S.isDGIdeal_ann)) (Subtype.ext ?_)
    exact congrArg (fun F : commQuotient S.isDGIdeal_ann ⟶ _ => F.hom.toAlgHom c.1)
      S.bottom_baseRetraction
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective y
    refine ⟨zeroCycleClass (commQuotient S.isDGIdeal_ann)
      (zeroCyclesMap S.baseRetraction c), ?_⟩
    rw [homologyZeroMap_zeroCycleClass]
    refine congrArg (zeroCycleClass S.base) (Subtype.ext ?_)
    show S.bottom.hom.toAlgHom (S.baseRetraction.hom.toAlgHom c.1) = c.1
    obtain ⟨a, ha, hac⟩ := exists_commQuotientMap_eq c.2.1
    rw [← hac]
    have hb : (S.coverVal a).snd = 0 :=
      (Submodule.eq_bot_iff _).1 (hA ((0 : ℤ) - 1) (by omega)) _ ha.2
    show S.toBase.hom.toAlgHom (S.incl.hom.toAlgHom (S.coverVal a).fst) = S.toBase.hom.toAlgHom a
    exact congrArg _ (S.cover_ext rfl hb.symm)

end SatakeTheory.RankOne.DerivedGeometry

end
