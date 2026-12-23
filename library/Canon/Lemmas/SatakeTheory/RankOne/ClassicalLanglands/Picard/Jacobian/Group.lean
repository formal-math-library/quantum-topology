import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.StackSplit.ClassOfBundle

/-!
# The group of rigidified classes

When functions on opens of every base give all functions over their preimages, so that every line
bundle on `X ×_B S` has a rigidified class, the classes form a commutative group under the tensor
product, inverse image is a homomorphism, and so is the class.

## Main definitions

* `AlgebraicGeometry.picardGroup`.

## Main results

* `AlgebraicGeometry.classOf_tensorObj`, `AlgebraicGeometry.picardGroup_map_mul`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules

variable {B : Scheme.{u}} {X : Over B}

namespace Scheme.LineBundle

open _root_.AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}}

/-- The tensor product of two line bundles. -/
abbrev tensorBundle (L L' : Y.LineBundle) : Y.LineBundle :=
  ⟨Modules.tensorObj L.1 L'.1, L.2.tensorObj L'.2⟩

end Scheme.LineBundle

open _root_.AlgebraicGeometry.Scheme.LineBundle
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.LineBundle

namespace IsLocallyIsoOverBase

variable {S : Over B} {L L' M M' : (X ⊗ S).left.Modules}

/-- Tensor products respect isomorphism locally on the base. -/
lemma tensorObj (h : IsLocallyIsoOverBase L L') (h' : IsLocallyIsoOverBase M M')
    (hL : L.IsInvertible) (hL' : L'.IsInvertible) (hM : M.IsInvertible) (hM' : M'.IsInvertible) :
    IsLocallyIsoOverBase (Scheme.Modules.tensorObj L M) (Scheme.Modules.tensorObj L' M') := by
  refine IsLocallyIsoOverBase.trans (L' := Scheme.Modules.tensorObj L' M) (fun q ↦ ?_) fun q ↦ ?_
  · obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h q
    obtain ⟨a⟩ := nonempty_pullback_tensorObj_iso (X ◁ j).left hL hM
    obtain ⟨b⟩ := nonempty_pullback_tensorObj_iso (X ◁ j).left hL' hM
    exact ⟨U, j, hj, hq, ⟨a ≪≫ tensorMapIso e (Iso.refl _) ≪≫ b.symm⟩⟩
  · obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h' q
    obtain ⟨a⟩ := nonempty_pullback_tensorObj_iso (X ◁ j).left hL' hM
    obtain ⟨b⟩ := nonempty_pullback_tensorObj_iso (X ◁ j).left hL' hM'
    exact ⟨U, j, hj, hq, ⟨a ≪≫ tensorMapIso (Iso.refl _) e ≪≫ b.symm⟩⟩

end IsLocallyIsoOverBase

variable (x : 𝟙_ (Over B) ⟶ X)
  (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))

include hS

/-- The class of a rigidified line bundle is its class as a line bundle. -/
lemma classOf_bundle {S : Over B} (M : RigidifiedLineBundle x S) :
    classOf x hS M.bundle = Quotient.mk'' M :=
  classOf_eq x hS M (.of_iso (Iso.refl _))

/-- Every rigidified class is the class of a line bundle. -/
lemma classOf_surjective (S : Over B) :
    Function.Surjective (classOf x hS : (X ⊗ S).left.LineBundle → _) := fun c ↦ by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep c
  exact ⟨M.bundle, classOf_bundle x hS M⟩

/-- Isomorphic line bundles have one class. -/
lemma classOf_eq_of_iso {S : Over B} {L L' : (X ⊗ S).left.LineBundle} (e : L.1 ≅ L'.1) :
    classOf x hS L = classOf x hS L' :=
  (classOf_eq_classOf_iff x hS L L').2 (.of_iso e)

omit hS in
/-- A rigidified line bundle in a given class. -/
def classRep {S : Over B} (c : (rigidifiedPicard x).obj (op S)) : RigidifiedLineBundle x S :=
  Quotient.out (s := RigidifiedLineBundle.setoid x S) c

/-- The class of the chosen bundle of a class is the class. -/
lemma classOf_classRep {S : Over B} (c : (rigidifiedPicard x).obj (op S)) :
    classOf x hS (classRep x c).bundle = c :=
  (classOf_bundle x hS _).trans (Quotient.out_eq _)

/-- The product of two rigidified classes: the class of the tensor product. -/
def classMul {S : Over B} (c c' : (rigidifiedPicard x).obj (op S)) :
    (rigidifiedPicard x).obj (op S) :=
  classOf x hS (tensorBundle (classRep x c).bundle (classRep x c').bundle)

/-- The class is multiplicative. -/
lemma classMul_classOf {S : Over B} (L L' : (X ⊗ S).left.LineBundle) :
    classMul x hS (classOf x hS L) (classOf x hS L') = classOf x hS (tensorBundle L L') := by
  refine (classOf_eq_classOf_iff x hS _ _).2 (IsLocallyIsoOverBase.tensorObj ?_ ?_
    (classRep x _).bundle.2 L.2
    (classRep x _).bundle.2 L'.2)
  · exact (classOf_eq_classOf_iff x hS _ L).1 (classOf_classRep x hS _)
  · exact (classOf_eq_classOf_iff x hS _ L').1 (classOf_classRep x hS _)

/-- The rigidified classes over a base form a commutative group under the tensor product. -/
@[reducible]
def picardGroup (S : Over B) : CommGroup ((rigidifiedPicard x).obj (op S)) where
  mul := classMul x hS
  one := classOf x hS (Scheme.LineBundle.trivial _)
  inv c := classOf x hS ⟨Scheme.Modules.dual (classRep x c).bundle.1,
    (classRep x c).bundle.2.dual⟩
  mul_assoc a b c := by
    obtain ⟨L, rfl⟩ := classOf_surjective x hS S a
    obtain ⟨M, rfl⟩ := classOf_surjective x hS S b
    obtain ⟨N, rfl⟩ := classOf_surjective x hS S c
    change classMul x hS (classMul x hS _ _) _ = classMul x hS _ (classMul x hS _ _)
    simp only [classMul_classOf]
    exact classOf_eq_of_iso x hS (tensorAssocOfFrames L.2.hasFrames M.2.hasFrames N.2.hasFrames)
  one_mul a := by
    obtain ⟨L, rfl⟩ := classOf_surjective x hS S a
    exact (classMul_classOf x hS _ L).trans (classOf_eq_of_iso x hS (tensorUnitIso L.1))
  mul_one a := by
    obtain ⟨L, rfl⟩ := classOf_surjective x hS S a
    exact (classMul_classOf x hS L _).trans
      (classOf_eq_of_iso x hS (tensorSwap _ _ ≪≫ tensorUnitIso L.1))
  inv_mul_cancel a := by
    refine (congrArg (classMul x hS _) (classOf_classRep x hS a).symm).trans
      ((classMul_classOf x hS _ _).trans ?_)
    exact classOf_eq_of_iso x hS (tensorSwap _ _ ≪≫
      @asIso _ _ _ _ _ (isIso_dualEval (classRep x a).bundle.2.exists_frame))
  mul_comm a b := by
    obtain ⟨L, rfl⟩ := classOf_surjective x hS S a
    obtain ⟨M, rfl⟩ := classOf_surjective x hS S b
    change classMul x hS _ _ = classMul x hS _ _
    rw [classMul_classOf, classMul_classOf]
    exact classOf_eq_of_iso x hS (tensorSwap L.1 M.1)

/-- The class of a tensor product is the product of the classes. -/
theorem classOf_tensorObj {S : Over B} (L L' : (X ⊗ S).left.LineBundle) :
    classOf x hS (tensorBundle L L') =
      letI := picardGroup x hS S
      classOf x hS L * classOf x hS L' :=
  (classMul_classOf x hS L L').symm

/-- The class of the structure sheaf is one. -/
theorem classOf_trivial (S : Over B) :
    classOf x hS (Scheme.LineBundle.trivial (X ⊗ S).left) =
      letI := picardGroup x hS S
      1 :=
  rfl

/-- Inverse image is multiplicative on classes. -/
theorem picardGroup_map_mul {S T : Over B} (f : T ⟶ S)
    (c c' : (rigidifiedPicard x).obj (op S)) :
    (rigidifiedPicard x).map f.op (letI := picardGroup x hS S; c * c') =
      letI := picardGroup x hS T
      (rigidifiedPicard x).map f.op c * (rigidifiedPicard x).map f.op c' := by
  obtain ⟨L, rfl⟩ := classOf_surjective x hS S c
  obtain ⟨L', rfl⟩ := classOf_surjective x hS S c'
  obtain ⟨e⟩ := nonempty_pullback_tensorObj_iso (X ◁ f).left L.2 L'.2
  rw [← classOf_tensorObj, ← classOf_pullback, ← classOf_pullback, ← classOf_pullback,
    ← classOf_tensorObj]
  exact classOf_eq_of_iso x hS e

/-- Inverse image preserves one. -/
theorem picardGroup_map_one {S T : Over B} (f : T ⟶ S) :
    (rigidifiedPicard x).map f.op (letI := picardGroup x hS S; 1) =
      letI := picardGroup x hS T
      1 := by
  rw [← classOf_trivial, ← classOf_pullback, ← classOf_trivial]
  exact classOf_eq_of_iso x hS (pullbackUnitIso _)

end SatakeTheory.RankOne.AlgebraicGeometry
