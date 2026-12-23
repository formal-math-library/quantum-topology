import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationModules
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorStalk

/-!
# Supports of tensor products over the functions

The tensor product over the functions of two D-modules is zero where one of them has zero stalks,
and inverse images vanish over the complement of a support.

## Main results

* `LanglandsSatake.isZeroOn_tensor`
* `LanglandsSatake.subsingleton_stalk_transferPullback`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] in
/-- A module with zero stalks on an open is zero on it. -/
theorem isZeroOn_of_subsingleton_stalk {W : X.left.Opens}
    (h : ∀ x ∈ W, Subsingleton ↑(TopCat.Presheaf.stalk M.val.presheaf x)) : IsZeroOn M W :=
  fun V hV => ⟨fun _ _ => TopCat.Presheaf.section_ext
    (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X.left.toTopCat) V _ _
    fun x hx => (h x (hV hx)).elim _ _⟩

omit [CharZero k] in
/-- A module zero on an open has zero stalks on it. -/
theorem subsingleton_stalk_of_isZeroOn {W : X.left.Opens} (h : IsZeroOn M W) {x : X.left}
    (hx : x ∈ W) : Subsingleton ↑(TopCat.Presheaf.stalk M.val.presheaf x) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨U, hxU, m, n, -, rfl, rfl, -⟩ := exists_two_germs M M a b 0
  rw [← DerivedTensor.moduleGerm_res (inf_le_left : U ⊓ W ≤ U) ⟨hxU, hx⟩ m,
    ← DerivedTensor.moduleGerm_res (inf_le_left : U ⊓ W ≤ U) ⟨hxU, hx⟩ n]
  exact congrArg _ ((h (U ⊓ W) inf_le_right).elim _ _)

/-- **The tensor product is zero where one factor has zero stalks.** -/
theorem isZeroOn_tensor [Smooth X.hom] {W : X.left.Opens}
    (h : ∀ x ∈ W, Subsingleton ↑(TopCat.Presheaf.stalk M.val.presheaf x) ∨
      Subsingleton ↑(TopCat.Presheaf.stalk N.val.presheaf x)) :
    IsZeroOn ((bidifferentialBimodule X).sheafTensorOnSheaves.obj (externalModuleOfPair M N))
      W := by
  refine isZeroOn_of_subsingleton_stalk _ fun x hx => ?_
  obtain ⟨n, U, -, hxU, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  let K : OperatorComplex X := (single _ (ComplexShape.up ℤ) 0).obj M
  let L : OperatorComplex X := (single _ (ComplexShape.up ℤ) 0).obj N
  let iM := singleObjXSelf (ComplexShape.up ℤ) 0 M
  let iN := singleObjXSelf (ComplexShape.up ℤ) 0 N
  have hsurj := (bijective_stalkTensorMap K L
    (fun p hp => isZero_single_obj_X (ComplexShape.up ℤ) 0 M p hp) hU c hxU).2
  have : Subsingleton (StalkProduct (K.X 0) (L.X 0) x) := by
    rcases h x hx with h | h
    · have : Subsingleton ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) :=
        @Equiv.subsingleton _ _
          ((SheafOfModules.stalkAb _ x).mapIso iM).addCommGroupIsoToAddEquiv.toEquiv h
      exact subsingleton_of_forall_eq 0 fun t => by
        induction t using TensorProduct.induction_on with
        | zero => rfl
        | add a b ha hb => rw [ha, hb, add_zero]
        | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    · have : Subsingleton ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) :=
        @Equiv.subsingleton _ _
          ((SheafOfModules.stalkAb _ x).mapIso iN).addCommGroupIsoToAddEquiv.toEquiv h
      exact subsingleton_of_forall_eq 0 fun t => by
        induction t using TensorProduct.induction_on with
        | zero => rfl
        | add a b ha hb => rw [ha, hb, add_zero]
        | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
  exact hsurj.subsingleton

/-- An inverse image has zero stalks where the module has at the image. -/
theorem subsingleton_stalk_transferPullback {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    (f : X ⟶ Y) (P : SheafOfModules.{u} (differentialOperatorSheaf Y)) {x : X.left}
    (h : Subsingleton ↑(TopCat.Presheaf.stalk P.val.presheaf (f.left x))) :
    Subsingleton ↑(TopCat.Presheaf.stalk (transferPullback f P).val.presheaf x) := by
  let := (f.left.stalkMap x).hom.toAlgebra
  have : Subsingleton (X.left.presheaf.stalk x ⊗[Y.left.presheaf.stalk (f.left x)]
      ↑(TopCat.Presheaf.stalk P.val.presheaf (f.left x))) :=
    subsingleton_of_forall_eq 0 fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
  exact (bijective_stalkBaseChange_transferUnit f P x).2.subsingleton

end SatakePackage.LanglandsSatake

end
