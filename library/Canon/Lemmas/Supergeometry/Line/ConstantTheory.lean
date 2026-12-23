import Canon.Lemmas.FurtherNotions.RealScalars
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# The constant field theory

The constant twist has a field theory over every manifold that gives every object the functions on
the parameter space.

## Main definitions

* `Supermanifold.constantTheory g`: the field theory.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]

/-- The field theory of the constant twist that gives every object the functions. -/
def constantTheory (g : C^∞⟮I, X; K, Z⟯) : LineFieldTheory (constantTwist K Z) I X g where
  obj {S} _ := functionsSheaf S
  map {_ _ f} _ _ _ := pullbackMap f
  isPullback_map {_ _ f} _ _ _ := isPullback_pullbackMap f
  map_id _ _ _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl
  map_flip _ _ _ _ := rfl
  act {S} _ _ _ := mulBilinear S
  one_act {S} _ U x := (congrArg (· * (show S.functions U from x)) (restrict_one U)).trans
    (one_mul (show S.functions U from x))
  glue_act {S} _ _ _ _ _ _ _ U x₂ x₁ e := mul_assoc (show S.functions U from x₂) x₁ e
  map_act {_ S f} _ _ _ _ _ _ _ _ _ _ _ U x e :=
    map_mul (f.pullback U).toAlgHom (show S.functions U from x) e
  union {S} _ _ _ _ := mulBilinear S
  isTensor_union {S} _ _ _ _ := .of_real (isTensor_mulBilinear S)
  union_comm {S} _ _ _ _ _ _ _ U _ _ _ _ hx hy :=
    (S.functions U).mul_comm_of_parity hx hy
  union_assoc {S} _ _ _ _ _ _ _ _ _ _ _ _ _ U x y z :=
    mul_assoc (show S.functions U from x) y z
  map_union {_ S f} _ _ _ _ _ _ _ _ _ _ _ _ _ U x y :=
    map_mul (f.pullback U).toAlgHom (show S.functions U from x) y
  act_union {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U _ _ _ _ p q h h' := mul_comm q p ▸
    (S.functions U).mul_mul_mul_comm_of_parity h' h
  unit {S} _ _ := (1 : S.functions ⊤)
  isFreeOn_unit {S} _ _ := .of_real (isFreeOn_functionsSheaf S) (map_one (S.functions ⊤).parity)
  map_unit {_ _ f} _ _ _ _ _ := map_one (f.pullback ⊤).toAlgHom
  unit_union {S} _ _ _ _ _ _ _ U x :=
    (congrArg (· * (show S.functions U from x)) (restrict_one U)).trans
      (one_mul (show S.functions U from x))

end Supermanifold

end
