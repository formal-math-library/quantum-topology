/-
Twists add.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistInverse

/-!
# Twists add

Twisting by `a` and then by `b` is twisting by `a + b`, for modules and in the derived category,
and a twisted sheaf in one degree is the twist of the sheaf in that degree.

## Main definitions

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.twistAddIso`, `derivedTwistAddIso`,
  `derivedTwistCommIso`, `derivedTwistSingleIso`
-/

open CategoryTheory ComplexShape

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {a b c : ℤ}

/-- Lowering the weights by `b` and then by `a` lowers them by `c = a + b`. -/
def Site.shiftWeightAddIso (h : a + b = c) :
    Site.shiftWeight (X := X) b ⋙ Site.shiftWeight a ≅ Site.shiftWeight c :=
  NatIso.ofComponents
    (fun A => eqToIso (congrArg (Site.mk A.pos) (show A.wt - b - a = A.wt - c by omega)))
    fun {A B} f => Site.comp_eqToHom_eq (show A.wt - b - a = A.wt - c by omega)
      (show B.wt - b - a = B.wt - c by omega) _ _
        (((Site.shiftWeight_map_val a _).trans (Site.shiftWeight_map_val b f)).trans
          (Site.shiftWeight_map_val c f).symm)

/-- **Twists add.** -/
def twistAddIso (h : a + b = c) : X.twist a ⋙ X.twist b ≅ X.twist c :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Site.shiftWeightAddIso h) M.obj))
    fun {M N} g => by
      ext A y
      exact (ConcreteCategory.congr_hom
        (g.hom.naturality ((Site.shiftWeightAddIso h).hom.app A)) y).symm

variable (X)

/-- **Twists add in the derived category.** -/
def derivedTwistAddIso (h : a + b = c) : X.derivedTwist a ⋙ X.derivedTwist b ≅ X.derivedTwist c :=
  Functor.isoWhiskerRight (CochainComplex.descendMapIso (X.twist a)).symm _ ≪≫
    Functor.isoWhiskerLeft _ (CochainComplex.descendMapIso (X.twist b)).symm ≪≫
    (CochainComplex.descendComp _ _).symm ≪≫
    CochainComplex.descendNatIso
      (Functor.mapHomologicalComplexCompIso (Iso.refl (X.twist a ⋙ X.twist b)) (up ℤ) ≪≫
        NatIso.mapHomologicalComplex (twistAddIso h) (up ℤ)) ≪≫
    CochainComplex.descendMapIso (X.twist c)

/-- The twist of a sheaf in one degree is the twisted sheaf in that degree. -/
def derivedTwistSingleIso (m n : ℤ) :
    DerivedCategory.singleFunctor X.Modules n ⋙ X.derivedTwist m ≅
      X.twist m ⋙ DerivedCategory.singleFunctor X.Modules n :=
  (X.twist m).mapDerivedCategorySingleFunctor n

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
