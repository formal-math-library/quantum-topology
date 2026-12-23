import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.SignRule
import Canon.Supergeometry.EuclideanLine.Twist

/-!
# The constant twist

The constant twist gives every bordism the functions on the parameter space.

## Main definitions

* `Supermanifold.constantTwist`: the twist.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {S : Supermanifold.{u}}

theorem isTensorOver_mulBilinear (S : Supermanifold.{u}) :
    (mulBilinear S).IsTensorOver (mulBilinear S) (mulBilinear S) :=
  ⟨fun U x _ _ => mul_assoc (show S.functions U from x) _ _,
    fun W b _ => isTensor_mulBilinear S W b⟩

theorem restrict_one (U : Opens S.space) :
    (functionsSheaf S).restrict (le_top : U ≤ ⊤) (1 : S.functions ⊤) = (1 : S.functions U) :=
  map_one (S.restrict le_top).toAlgHom

theorem isFreeOn_functionsSheaf (S : Supermanifold.{u}) :
    (functionsSheaf S).IsFreeOn (1 : S.functions ⊤) := fun U => by
  let := functionsTopology S U
  have e : (fun a : S.functions U => a • (functionsSheaf S).restrict le_top (1 : S.functions ⊤)) =
      (id : S.functions U → S.functions U) := funext fun a => by
    rw [restrict_one]
    exact mul_one a
  rw [e]
  exact IsHomeomorph.id

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] (X : Type u)
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- The constant twist over a manifold. -/
def constantTwist : LineTwist I X where
  obj {S} _ _ _ := functionsSheaf S
  map {_ _ f} _ _ _ _ _ _ _ := pullbackMap f
  isPullback_map {_ _ f} _ _ _ _ _ _ _ := isPullback_pullbackMap f
  map_id _ _ _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl
  map_flip _ _ _ _ := rfl
  glue {S} _ _ _ _ _ _ _ := mulBilinear S
  isTensorOver_glue {S} _ _ _ _ _ _ _ _ _ _ _ := isTensorOver_mulBilinear S
  glue_assoc {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U x y z :=
    (mul_assoc (show S.functions U from z) y x).symm
  map_glue {_ S f} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U x y :=
    map_mul (f.pullback U).toAlgHom (show S.functions U from x) y
  one {S} _ := (1 : S.functions ⊤)
  map_one {_ _ f} _ _ _ := map_one (f.pullback ⊤).toAlgHom
  one_glue {S} _ _ _ _ _ U x := by
    rw [restrict_one]
    exact one_mul (show S.functions U from x)
  glue_one {S} _ _ _ _ _ U x := by
    rw [restrict_one]
    exact mul_one (show S.functions U from x)
  union {S} _ _ _ _ _ _ _ _ _ _ := mulBilinear S
  isTensor_union {S} _ _ _ _ _ _ _ _ _ _ := isTensor_mulBilinear S
  union_comm {S} _ _ _ _ _ _ _ _ _ _ _ _ _ U _ _ _ _ hx hy :=
    (S.functions U).mul_comm_of_parity hx hy
  union_assoc {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U x y z :=
    mul_assoc (show S.functions U from x) y z
  map_union {_ S f} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U x y :=
    map_mul (f.pullback U).toAlgHom (show S.functions U from x) y
  glue_union {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U _ _ _ _ _ _ h h' :=
    (S.functions U).mul_mul_mul_comm_of_parity h h'
  isFreeOn_one {S} _ _ := isFreeOn_functionsSheaf S
  one_union {S} _ _ _ _ _ _ _ _ _ _ _ U x := by
    rw [restrict_one]
    exact one_mul (show S.functions U from x)

end Supermanifold

end
