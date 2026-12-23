import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres

/-!
# The roots and the points of the curve of the chains over an operation

The chains on the curve over an operation with the module as output have a tuple of points of the
curve, with the labels of the module, and those with roots of a line have a point of the gerbe of
square roots at every cut.

## Main definitions

* `SatakeTheory.ModuleFibre.rootFunctor`: the bundle with root at a cut.
* `SatakeTheory.ModuleFibre.tupleFunctor`: the tuple of points.
* `SatakeTheory.ModuleFibre.cutTuple`: both together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke

namespace SatakeTheory.ModuleFibre

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}}

/-- **The bundle with root at a cut** of the chains with roots over an operation. -/
def rootFunctor (L : StackLine (bunStack X G)) (D : GlobalCut ρ) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory where
  obj a := a.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj a) D)
  map φ := rootHom φ D
  map_id a := rootHom_id a D
  map_comp φ ψ := rootHom_comp φ ψ D
  w := CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ => heq_of_eq
    (congrArg (fun m => (bunStack X G).p.map m) (rootHom_point φ D))

/-- The label of a chain over an operation at a label of the operation. -/
def labelAt (a : (curveFibre X G ρ).obj) : Fin ρ.tgt.size → Fin a.1.operation.tgt.size :=
  ModuleOperation.labelMap (eqToHom (operation_eq a))

/-- Morphisms over an operation keep labels. -/
theorem labelAt_eq {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) (i : Fin ρ.tgt.size) :
    labelAt a i = ModuleOperation.labelMap (GlobalChain.Hom.operation φ.1) (labelAt b i) := by
  rw [hom_operation φ]
  exact congrArg (fun f => ModuleOperation.labelMap f i)
    (eqToHom_trans ((operation_eq a).trans (operation_eq b).symm) (operation_eq b)).symm

/-- **The tuple of points** of the chains over an operation. -/
def tupleFunctor (X G : Over (Spec (CommRingCat.of k))) [IsProper X.hom] [GrpObj G]
    (ρ : ModuleOperation.{u + 1}) :
    (curveFibre X G ρ).toBasedCategory ⥤ᵇ
      (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory where
  obj a := ⟨a.1.algebra, fun i => a.1.points (labelAt a i.down)⟩
  map {a b} φ := ⟨GlobalChain.Hom.map φ.1, funext fun i =>
    ((GlobalChain.Hom.points_eq φ.1 (labelAt b i.down)).trans
      (congrArg (fun j => _ ≫ a.1.points j) (labelAt_eq φ i.down).symm)).symm⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl
  w := rfl

/-- **The bundle with root at a cut and the tuple of points** of the chains with roots over an
operation. -/
def cutTuple (L : StackLine (bunStack X G)) (D : GlobalCut ρ) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory :=
  ClassicalPrestack.prodLift (rootFunctor L D) ((forgetCurveRoots L ρ).comp (tupleFunctor X G ρ))

end SatakeTheory.ModuleFibre

end
