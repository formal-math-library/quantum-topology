/-
Loops in the complement of the cores of tubes.
-/
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Loops in the complement of the cores of tubes
-/

open CategoryTheory AlgebraicTopology Set Topology
open scoped unitInterval

namespace TubeCores

/-- The image of the homology class of a loop is the class of its image. -/
theorem map_loopClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (y : Y)
    (γ : FundamentalGroup Y y) :
    SingularHomology.integralH1.map f (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
        ULift.moduleEquiv y (Additive.ofMul γ)) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv (f y)
        (Additive.ofMul (FundamentalGroup.map f y γ)) :=
  Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv f y
    (Additive.ofMul γ)

/-- Every class of degree one of a path connected space is the class of a loop. -/
theorem exists_loopClass_eq {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y)
    (c : SingularHomology.integralH1 Y) :
    ∃ γ : FundamentalGroup Y y, Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv y (Additive.ofMul γ) = c := by
  obtain ⟨γ, hγ⟩ := Hurewicz.loopClass_surjective (ψ := ULift.moduleEquiv) y c
  exact ⟨γ.toMul, hγ⟩

end TubeCores
