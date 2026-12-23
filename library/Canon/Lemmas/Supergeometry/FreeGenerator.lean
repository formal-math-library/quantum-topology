import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Supergeometry.EuclideanLine.Twist

/-!
# Coordinates with respect to a free generator

The sections of a family that is free on one section are identified with the functions.

## Main definitions

* `Supermanifold.ModuleSheaf.Coordinate`: the identifications of a family with the functions.
* `Supermanifold.ModuleSheaf.IsFreeOn.coordinate`: the coordinate with respect to a free generator,
  which is the operator `Supermanifold.ModuleSheaf.IsFreeOn.coordinateOperator` if that is even.
* `Supermanifold.ModuleSheaf.IsFreeOn.lift`: the operator with a given even value on a free even
  generator.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}}

/-- A coordinate on a family: a continuous isomorphism of its sheaf of modules with the functions,
which need not respect the gradings. -/
structure Coordinate (V : ModuleSheaf S) where
  /-- The function that stands for a section. -/
  app : ∀ U, V.sections U ≃ₗ[S.functions U] S.functions U
  continuous : ∀ U, @Continuous _ _ _ (functionsTopology S U) (app U)
  natural : ∀ {U U' : Opens S.space} (h : U ≤ U') x,
    app U (V.restrict h x) = S.restrict h (app U' x)

variable {V : ModuleSheaf S} {v : V.sections ⊤} (hv : V.IsFreeOn v)

include hv in
theorem IsFreeOn.bijective (U : Opens S.space) : Function.Bijective
    (LinearMap.toSpanSingleton (S.functions U) (V.sections U) (V.restrict le_top v)) := by
  let := functionsTopology S U
  exact (hv U).bijective

/-- The coordinate of the sections with respect to a free generator. -/
def IsFreeOn.coordinate : Coordinate V where
  app U := (LinearEquiv.ofBijective _ (hv.bijective U)).symm
  continuous U := by
    let := functionsTopology S U
    refine (hv U).homeomorph.symm.continuous.congr fun x => (hv.bijective U).1 ?_
    exact ((hv U).homeomorph.apply_symm_apply x).trans
      ((LinearEquiv.ofBijective _ (hv.bijective U)).apply_symm_apply x).symm
  natural {U U'} h x := by
    let e := fun U => LinearEquiv.ofBijective _ (hv.bijective U)
    have hx := congrArg (V.restrict h) ((e U').apply_symm_apply x)
    exact (e U).symm_apply_eq.2 <| hx.symm.trans <| (V.restrict_smul h _ _).trans
      (congrArg (_ • ·) (V.restrict_restrict h le_top v))

theorem IsFreeOn.coordinate_smul {U : Opens S.space} (x : V.sections U) :
    hv.coordinate.app U x • V.restrict le_top v = x :=
  (LinearEquiv.ofBijective _ (hv.bijective U)).apply_symm_apply x

theorem IsFreeOn.coordinate_self (U : Opens S.space) :
    hv.coordinate.app U (V.restrict le_top v) = 1 :=
  (hv.bijective U).1 ((hv.coordinate_smul _).trans (one_smul (S.functions U) _).symm)

/-- The coordinate with respect to a free even generator is an operator. -/
def IsFreeOn.coordinateOperator (hp : V.parity ⊤ v = v) : Operator V (functionsSheaf S) where
  app U := (hv.coordinate.app U).toLinearMap.restrictScalars ℝ
  continuous := hv.coordinate.continuous
  natural h x := hv.coordinate.natural h x
  map_smul U := map_smul (hv.coordinate.app U)
  map_parity U x := (hv.bijective U).1 <| (hv.coordinate_smul _).trans <|
    (congrArg (V.parity U) (hv.coordinate_smul x)).symm.trans <| (V.parity_smul U _ _).trans
      (congrArg ((S.functions U).parity (hv.coordinate.app U x) • ·)
        ((V.restrict_parity le_top v).symm.trans (congrArg (V.restrict le_top) hp)))

include hv in
/-- Operators that agree on a free generator are equal. -/
theorem IsFreeOn.operator_ext {W : ModuleSheaf S} {L L' : Operator V W}
    (h : L.app ⊤ v = L'.app ⊤ v) : L = L' := by
  ext U x
  rw [← hv.coordinate_smul x, L.map_smul, L'.map_smul, L.natural, L'.natural, h]

/-- The operator that sends a free even generator to a given even section. -/
def IsFreeOn.lift (hp : V.parity ⊤ v = v) {W : ModuleSheaf S} {w : W.sections ⊤}
    (hw : W.parity ⊤ w = w) : Operator V W :=
  (smulOperator W w hw).comp (hv.coordinateOperator hp)

theorem IsFreeOn.lift_self (hp : V.parity ⊤ v = v) {W : ModuleSheaf S} {w : W.sections ⊤}
    (hw : W.parity ⊤ w = w) : (hv.lift hp hw).app ⊤ v = w := by
  have e := hv.coordinate_self ⊤
  rw [V.restrict_refl] at e
  exact (congrArg ((smulOperator W w hw).app ⊤) e).trans (smulOperator_one hw)

end Supermanifold.ModuleSheaf

end
