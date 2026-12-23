import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.LeftDualModule

/-!
# Left duals of modules over a Hopf algebra with bijective antipode

When the antipode is bijective the dual space, with the algebra acting through the inverse of the
antipode, is a left dual, so the category of finite-dimensional modules is rigid.
-/

open CategoryTheory MonoidalCategory HopfAlgebra

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- A module is the dual module of its left dual, by evaluation at its vectors. -/
def doubleDualIso (hS : Function.Bijective (antipode k : H → H)) (X : FinDimModule k H) :
    X ≅ dualModule (leftDualModule hS X) :=
  isoMk (Module.evalEquiv k X).toFGModuleCatIso fun h =>
    LinearMap.ext fun x => LinearMap.ext fun φ => by
      show DFunLike.coe (F := Module.Dual k X) φ (X.action h x) =
        DFunLike.coe (F := Module.Dual k X) φ (X.action (inverseAntipode hS (antipode k h)) x)
      rw [inverseAntipode_antipode]

/-- The rigid category of finite-dimensional modules over a Hopf algebra with bijective antipode:
the right dual is the dual module, and the left dual is the dual space with the algebra acting
through the inverse of the antipode, paired with the module by evaluation.


-/
@[instance_reducible]
def rigidCategory (hS : Function.Bijective (antipode k : H → H)) :
    RigidCategory (FinDimModule k H) :=
  letI : LeftRigidCategory (FinDimModule k H) :=
    { leftDual := fun X =>
        { leftDual := leftDualModule hS X
          exact := exactPairingCongrRight (doubleDualIso hS X) } }
  { }

end

end Canon.FinDimModule
