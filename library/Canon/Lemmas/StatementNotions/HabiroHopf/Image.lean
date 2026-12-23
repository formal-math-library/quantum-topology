/-
The image of a Habiro Hopf algebra under a braided monoidal functor.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer
import Canon.StatementNotions.HabiroHopf

/-!
# Images of Habiro Hopf algebras

A braided monoidal functor carries the structure morphisms of a Habiro Hopf algebra to those of
another one.

* `StatementNotions.HabiroHopfObj.exists_image`: the image of a Habiro Hopf algebra.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory BPHopfObj.Transfer
open scoped MonObj ComonObj HopfObj

namespace StatementNotions.HabiroHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

/-- **The images of the structure morphisms along an isomorphism form a Habiro Hopf algebra.** -/
theorem exists_image {X : C} {Y : D} (A : HabiroHopfObj X) (e : F.obj X ≅ Y) :
    ∃ B : HabiroHopfObj Y,
      letI := A.hopf
      letI := B.hopf
      μ[Y] = tr F (tensorIso' F e e) e μ[X] ∧ η[Y] = tr F (unitIso F) e η[X] ∧
        Δ[Y] = tr F e (tensorIso' F e e) Δ[X] ∧ ε[Y] = tr F e (unitIso F) ε[X] ∧
        𝒮[Y] = tr F e e 𝒮[X] ∧ B.antipodeInv = tr F e e A.antipodeInv ∧
        B.copairing = tr F (unitIso F) (tensorIso' F e e) A.copairing ∧
        B.pairing = tr F (tensorIso' F e e) (unitIso F) A.pairing ∧
        B.ribbon = tr F (unitIso F) e A.ribbon ∧ B.ribbonInv = tr F (unitIso F) e A.ribbonInv := by
  let := A.hopf
  refine ⟨{
    hopf :=
      { mul := tr F (tensorIso' F e e) e μ[X]
        one := tr F (unitIso F) e η[X]
        comul := tr F e (tensorIso' F e e) Δ[X]
        counit := tr F e (unitIso F) ε[X]
        one_mul := Sq.eq F (a := tensorIso' F (unitIso F) e) (b := e) ?_ ?_ (MonObj.one_mul X)
        mul_one := Sq.eq F (a := tensorIso' F e (unitIso F)) (b := e) ?_ ?_ (MonObj.mul_one X)
        mul_assoc := Sq.eq F (a := tensorIso' F (tensorIso' F e e) e) (b := e)
          ?_ ?_ (MonObj.mul_assoc X)
        counit_comul := Sq.eq F (a := e) (b := tensorIso' F (unitIso F) e)
          ?_ ?_ (ComonObj.counit_comul X)
        comul_counit := Sq.eq F (a := e) (b := tensorIso' F e (unitIso F))
          ?_ ?_ (ComonObj.comul_counit X)
        comul_assoc := Sq.eq F (a := e) (b := tensorIso' F e (tensorIso' F e e))
          ?_ ?_ (ComonObj.comul_assoc X)
        mul_comul := Sq.eq F (a := tensorIso' F e e) (b := tensorIso' F e e)
          ?_ ?_ (BimonObj.mul_comul X)
        one_comul := Sq.eq F (a := unitIso F) (b := tensorIso' F e e) ?_ ?_ (BimonObj.one_comul X)
        mul_counit := Sq.eq F (a := tensorIso' F e e) (b := unitIso F) ?_ ?_ (BimonObj.mul_counit X)
        one_counit := Sq.eq F (a := unitIso F) (b := unitIso F) ?_ ?_ (BimonObj.one_counit X)
        antipode := tr F e e 𝒮[X]
        antipode_left := Sq.eq F (a := e) (b := e) ?_ ?_ (HopfObj.antipode_left X)
        antipode_right := Sq.eq F (a := e) (b := e) ?_ ?_ (HopfObj.antipode_right X) }
    antipodeInv := tr F e e A.antipodeInv
    antipode_antipodeInv := Sq.eq F (a := e) (b := e) ?_ ?_ A.antipode_antipodeInv
    antipodeInv_antipode := Sq.eq F (a := e) (b := e) ?_ ?_ A.antipodeInv_antipode
    copairing := tr F (unitIso F) (tensorIso' F e e) A.copairing
    pairing := tr F (tensorIso' F e e) (unitIso F) A.pairing
    ribbon := tr F (unitIso F) e A.ribbon
    ribbonInv := tr F (unitIso F) e A.ribbonInv
    isBraidedCocommutative := Sq.eq F (a := tensorIso' F e e) (b := tensorIso' F e e)
      ?_ ?_ A.isBraidedCocommutative
    ribbon_central := Sq.eq F (a := e) (b := e) ?_ ?_ A.ribbon_central
    ribbon_ribbonInv := Sq.eq F (a := unitIso F) (b := e) ?_ ?_ A.ribbon_ribbonInv
    ribbon_counit := Sq.eq F (a := unitIso F) (b := unitIso F) ?_ ?_ A.ribbon_counit
    ribbon_antipode := Sq.eq F (a := unitIso F) (b := e) ?_ ?_ A.ribbon_antipode
    copairing_eq := Sq.eq F (a := unitIso F) (b := tensorIso' F e e) ?_ ?_ A.copairing_eq
    copairing_comul := Sq.eq F (a := unitIso F) (b := tensorIso' F e (tensorIso' F e e))
      ?_ ?_ A.copairing_comul
    copairing_pairing := Sq.eq F (a := e) (b := e) ?_ ?_ A.copairing_pairing
    pairing_copairing := Sq.eq F (a := e) (b := e) ?_ ?_ A.pairing_copairing
    ribbon_pairing := Sq.eq F (a := unitIso F) (b := unitIso F) ?_ ?_ A.ribbon_pairing
    antipode_antipode := Sq.eq F (a := e) (b := e) ?_ ?_ A.antipode_antipode },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals repeat' first
    | exact Sq.mk F _ | exact Sq.id F | exact Sq.associator F | exact Sq.associatorInv F
    | exact Sq.leftUnitor F | exact Sq.rightUnitor F | exact Sq.leftUnitorInv F
    | exact Sq.rightUnitorInv F | exact Sq.braiding F | exact Sq.braidingInv F
    | apply Sq.comp F | apply Sq.tensor F | apply Sq.whiskerLeft F | apply Sq.whiskerRight F

end StatementNotions.HabiroHopfObj
