import Canon.Lemmas.StringNet.ExtendedColourMap
import Canon.Lemmas.StringNet.ExtendedFunctorial
import Canon.TensorCat.DrinfeldCenter.Rigid
import Mathlib.CategoryTheory.Skeletal

/-!
# Colours of the marked points over one object of each isomorphism class

Every object of the Drinfeld centre is isomorphic to one whose underlying object is the chosen
representative of its isomorphism class. Representatives with equal duals are equal. So the colours
of the marked points of an extended surface may be taken over such objects.

## Main results

* `StringNet.exists_center_representative`: the choice of the objects of the centre.
* `StringNet.exists_center_representative_rightDual`: every object is the right dual of such a one.
* `StringNet.nonempty_linearEquiv_extendedClosedSpace_map`: the string-net space of an extended
  surface does not change.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- **Isomorphic objects of the centre over representatives**: an object of `C` from every
isomorphism class is determined by its dual. -/
theorem exists_center_representative (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] :
    ∃ r : Center C → Center C, (∀ y, Nonempty (y ≅ r y)) ∧
      ∀ y y', ((r y).1ᘁ : C) = ((r y').1ᘁ : C) → (r y).1 = (r y').1 := by
  refine ⟨fun y => ⟨(fromSkeleton C).obj (toSkeleton y.1),
    y.2.ofIso (fromSkeletonToSkeletonIso y.1).symm⟩, fun y => ⟨y.isoOfIso _⟩, fun y y' h => ?_⟩
  have e : (fromSkeleton C).obj (toSkeleton y.1) ≅ (fromSkeleton C).obj (toSkeleton y'.1) :=
    PivotalCategoryB.pivotalIso _ ≪≫ eqToIso (congrArg (fun X : C => (Xᘁ : C)) h) ≪≫
      (PivotalCategoryB.pivotalIso _).symm
  exact congrArg (fromSkeleton C).obj (toSkeleton_eq_toSkeleton_iff.2
    ⟨(fromSkeletonToSkeletonIso y.1).symm ≪≫ e ≪≫ fromSkeletonToSkeletonIso y'.1⟩)

/-- **Objects of the centre as duals**: every object of the centre is isomorphic to the right dual
of its left dual, and the left duals may be taken over one object of `C` from every isomorphism
class, which is determined by its dual. -/
theorem exists_center_representative_rightDual (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategoryB C] :
    ∃ z : DrinfeldCenter C → DrinfeldCenter C,
      (∀ y : DrinfeldCenter C, Nonempty ((ᘁy : DrinfeldCenter C) ≅ z y)) ∧
      (∀ y : DrinfeldCenter C, Nonempty (y ≅ ((z y)ᘁ : DrinfeldCenter C))) ∧
      ∀ y y', ((z y).1ᘁ : C) = ((z y').1ᘁ : C) → (z y).1 = (z y').1 := by
  obtain ⟨r, hr, hinj⟩ := exists_center_representative C
  let z : DrinfeldCenter C → DrinfeldCenter C := fun y => r (ᘁy : DrinfeldCenter C)
  have hz : ∀ y : DrinfeldCenter C, Nonempty ((ᘁy : DrinfeldCenter C) ≅ z y) := fun y => hr _
  exact ⟨z, hz, fun y => (hz y).map fun e =>
    rightDualIso (exactPairingCongrLeft e.symm) HasRightDual.exact, fun y y' => hinj _ _⟩

/-- **The colours of the marked points may be replaced by isomorphic ones**, by the same rule at all
marked points. -/
theorem nonempty_linearEquiv_extendedClosedSpace_map (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
    {r : Center C → Center C} (hr : ∀ y, Nonempty (y ≅ r y)) :
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k]
      extendedClosedSpace k C M o base fun f => (Y f).map r) := by
  refine nonempty_extendedClosed_equiv_of_rel k M o base.1 fun f => ?_
  cases Y f with
  | none => exact .none
  | some y => exact .some (hr y)

end StringNet
