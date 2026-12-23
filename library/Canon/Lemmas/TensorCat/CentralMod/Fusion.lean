import Canon.Lemmas.CategoryTheory.KaroubiLeftRigid
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.TensorCat.CentralMod.Monoidal
import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.Lemmas.TensorCat.FreeMod.Rigid

/-!
# The multifusion category of modules over a central separable algebra

Let `L` be a commutative algebra of the Drinfeld centre of a monoidal category `M` with
underlying algebra `L₀`.  The idempotent completion `TensorCat.ProjMod L₀` of the free
`L₀`-modules is monoidal; it is a multifusion category when `M` is a fusion category and `L₀`
is separable (Davydov–Müger–Nikshych–Ostrik, §3.4: the category `Rep_M(L)`).  Its unit object
need not be simple, also when `L` is connected in the centre.

* `TensorCat.CentralMod.free L`: the free module functor, a tensor functor.
* `TensorCat.CentralMod.isMultifusion`: the multifusion category.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj
open scoped CategoryTheory.Obj

universe w v u

noncomputable section

namespace TensorCat

namespace CentralMod

open DrinfeldCenter

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (L : DrinfeldCenter M) [MonObj L]
  [IsCommMonObj L]

/-- The tensor product of retracts of free modules over a central commutative algebra: that of
the idempotent completion of the monoidal category of free modules. -/
instance projMonoidalCategory : MonoidalCategory (ProjMod ((forget M).obj L)) :=
  Karoubi.monoidalCategory

/-- The free module functor from `M` to the retracts of free modules. -/
def free : M ⥤ ProjMod ((forget M).obj L) :=
  FreeMod.free ((forget M).obj L) ⋙ toKaroubi (FreeMod ((forget M).obj L))

/-- The free module functor to the retracts of free modules is monoidal. -/
instance projFreeMonoidal : (free L).Monoidal :=
  inferInstanceAs
    (FreeMod.free ((forget M).obj L) ⋙ toKaroubi (FreeMod ((forget M).obj L))).Monoidal

/-- An exact pairing of `M` gives one of free modules, by the free module functor. -/
@[instance_reducible]
def exactPairing (V D : M) [ExactPairing V D] :
    ExactPairing (FreeMod.of V : FreeMod ((forget M).obj L)) (FreeMod.of D) where
  coevaluation' := FreeMod.inc (η_ V D)
  evaluation' := FreeMod.inc (ε_ V D)
  coevaluation_evaluation' := by
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, FreeMod.incIso_inv,
      FreeMod.incIso_hom, inc_whiskerRight, whiskerLeft_inc, ← FreeMod.inc_comp]
    exact congrArg _ (ExactPairing.coevaluation_evaluation V D)
  evaluation_coevaluation' := by
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, FreeMod.incIso_inv,
      FreeMod.incIso_hom, inc_whiskerRight, whiskerLeft_inc, ← FreeMod.inc_comp]
    exact congrArg _ (ExactPairing.evaluation_coevaluation V D)

/-- Free modules over a central algebra have right duals when the objects of `M` have. -/
instance freeRightRigidCategory [RightRigidCategory M] :
    RightRigidCategory (FreeMod ((forget M).obj L)) where
  rightDual V :=
    { rightDual := FreeMod.of ((V.obj)ᘁ)
      exact := exactPairing L V.obj (V.obj)ᘁ }

/-- Free modules over a central algebra have left duals when the objects of `M` have. -/
instance freeLeftRigidCategory [LeftRigidCategory M] :
    LeftRigidCategory (FreeMod ((forget M).obj L)) where
  leftDual V :=
    { leftDual := FreeMod.of (ᘁ(V.obj))
      exact := exactPairing L (ᘁ(V.obj)) V.obj }

/-- Retracts of free modules over a central algebra have right duals when the objects of `M`
have. -/
instance projRightRigidCategory [RightRigidCategory M] :
    RightRigidCategory (ProjMod ((forget M).obj L)) := Karoubi.rightRigidCategory

/-- Retracts of free modules over a central algebra have left duals when the objects of `M`
have. -/
instance projLeftRigidCategory [LeftRigidCategory M] :
    LeftRigidCategory (ProjMod ((forget M).obj L)) := Karoubi.leftRigidCategory

/-- The category of retracts of free modules over a central algebra is rigid when `M` is. -/
instance projRigidCategory [RigidCategory M] :
    RigidCategory (ProjMod ((forget M).obj L)) where

variable [Preadditive M] [MonoidalPreadditive M]

/-- The free module functor to the retracts of free modules is additive. -/
instance free_additive : (free L).Additive :=
  inferInstanceAs
    (FreeMod.free ((forget M).obj L) ⋙ toKaroubi (FreeMod ((forget M).obj L))).Additive

variable (k : Type w) [Field k] [Linear k M] [MonoidalLinear k M]

/-- The tensor product of retracts of free modules is linear in each variable. -/
instance projMonoidalLinear : MonoidalLinear k (ProjMod ((forget M).obj L)) :=
  Karoubi.monoidalLinear k

/-- The free module functor to the retracts of free modules is linear. -/
instance free_linear : (free L).Linear k where
  map_smul f c := Karoubi.Hom.ext (FreeMod.inc_smul k c f)

/-- **The modules over a central separable algebra form a multifusion category.** -/
theorem isMultifusion [IsFusion k M] (hsep : IsSeparableAlgebra ((forget M).obj L)) :
    IsMultifusion k (ProjMod ((forget M).obj L)) := by
  have hbi : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts k M
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := M)
  have hfin : ∀ P Q : ProjMod ((forget M).obj L), Module.Finite k (P ⟶ Q) := fun P Q =>
    haveI : Module.Finite k (P.X.obj ⟶ Q.X.obj ⊗ (forget M).obj L) :=
      IsLocallyFinite.finite_hom _ _
    ProjMod.finite_hom k P Q
  obtain ⟨n, G, hG⟩ := ProjMod.exists_generators k ((forget M).obj L)
  exact SemisimpleAbelian.isMultifusion_of_regular k
    (fun f => ProjMod.exists_comp_comp_eq (fun g => FreeMod.exists_comp_comp_eq hsep
      (fun h => SemisimpleAbelian.exists_regular_of_isSemisimple k h) g) f)
    hfin G hG ⟨inferInstance⟩ inferInstance inferInstance

end CentralMod

end TensorCat

end
