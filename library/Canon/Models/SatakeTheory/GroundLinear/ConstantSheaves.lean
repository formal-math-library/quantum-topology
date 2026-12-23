import Canon.Lemmas.SatakeTheory.GroundLinear.ConstantAction
import Canon.Models.SatakeTheory.GroundLinear.Induced

/-!
# Constant sheaves are linear

Over a field of characteristic zero, sending a complex of modules over any algebra to the constant
sheaf of its complex of vector spaces is a linear functor.

## Main results

* `SatakeTheory.exists_isGroundLinear_constant`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Constant sheaves are linear.**  For every prestack `Y` and every algebra `A` there is a linear
functor that sends a complex of `A`-modules to the pullback to `Y` of its complex of vector
spaces. -/
theorem exists_isGroundLinear_constant
    {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hV : AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k))) (A : Type u) [Ring A] [Algebra k A] (Y : Prestack k) :
    ∃ E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1}),
      IsGroundLinear E ∧ AreNaturallyEquivalentOver (qcohProj Y)
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A) ≫
          nerveMap (ActionTuple.toComplexes k A) ≫ V ≫ pullback (toPoint Y))
        (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι) :=
  exists_isGroundLinear hV (isSymMonFunctor_constant A hV Y)
    (areNaturallyEquivalentOver_constant A V Y) fun _ _ => invertsEdge_constant A hV Y

end SatakeTheory
