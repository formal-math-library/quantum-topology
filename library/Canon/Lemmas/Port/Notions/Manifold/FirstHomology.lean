import Canon.Lemmas.Port.Notions.Manifold.FirstHomology.Group
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Null-homologous loops and curves

The class of a loop or closed curve in the abelianised fundamental group, the induced maps of
these groups, and null-homologous loops and curves.
-/

noncomputable section

namespace Port

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a based loop in the abelianised fundamental group at its base point. -/
def abelianizedClass {x : X} (γ : FundamentalGroup X x) : AbelianizedFundamentalGroup X x :=
  Additive.ofMul (Abelianization.of γ)

/-- A based loop is null-homologous when its class in the abelianised fundamental group is zero.

-/
def IsNullHomologous {x : X} (γ : FundamentalGroup X x) : Prop :=
  abelianizedClass γ = 0

/-- The loop that runs once round the circle anticlockwise, starting and ending at `1`. -/
def circlePath : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  source' := by simp
  target' := by simp

/-- The class in the fundamental group of a closed curve parametrised by the circle, based at
the image of `1`.

-/
def curveClass (γ : C(Circle, X)) : FundamentalGroup X (γ 1) :=
  FundamentalGroup.map γ 1 (FundamentalGroup.fromPath ⟦circlePath⟧)

/-- A closed curve is null-homologous when the based loop that runs once along it is.

-/
def IsNullHomologousCurve (γ : C(Circle, X)) : Prop :=
  IsNullHomologous (curveClass γ)

/-- The homomorphism of abelianised fundamental groups induced by a continuous map. -/
def AbelianizedFundamentalGroup.map (f : C(X, Y)) (x : X) :
    AbelianizedFundamentalGroup X x →+ AbelianizedFundamentalGroup Y (f x) :=
  MonoidHom.toAdditive (Abelianization.map (FundamentalGroup.map f x))

end Port
