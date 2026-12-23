import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Code
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Coded finite tensor categories

Every finite tensor category has a code, and its tensor structure moves to the category of the code.

## Main definitions

* `Canon.FiniteTensorCat.code`: a code of a finite tensor category;
* `Canon.FiniteTensorCat.decode`: the monoidal equivalence of the code with the category;
* `Canon.FiniteTensorCat.encode`: a monoidal quasi-inverse to it.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon.FiniteTensorCat

universe w v u

variable {k : Type w} [Field k] (S : FiniteTensorCat.{w, v, u} k)

/-- A code of a finite tensor category. -/
def code : FiniteCode k :=
  (FiniteCode.exists_equivalence k S.carrier).choose

/-- The category of the code of a finite tensor category is equivalent to it. -/
def codeEquivalence : S.code.Obj ≌ S.carrier :=
  (FiniteCode.exists_equivalence k S.carrier).choose_spec.choose

instance : S.codeEquivalence.functor.Additive :=
  (FiniteCode.exists_equivalence k S.carrier).choose_spec.choose_spec.1

instance : S.codeEquivalence.functor.Linear k :=
  (FiniteCode.exists_equivalence k S.carrier).choose_spec.choose_spec.2

/-- The tensor structure of a finite tensor category on the category of its code. -/
instance codeMonoidal : MonoidalCategory S.code.Obj :=
  Monoidal.transport S.codeEquivalence.symm

/-- The functor from the category of the code, as a monoidal functor. -/
def decode : S.code.Obj ⥤ S.carrier :=
  S.codeEquivalence.functor

instance : S.decode.IsEquivalence :=
  inferInstanceAs S.codeEquivalence.functor.IsEquivalence

instance : S.decode.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported S.codeEquivalence.symm).inverse.Monoidal

instance : S.decode.Additive :=
  inferInstanceAs S.codeEquivalence.functor.Additive

instance : S.decode.Linear k :=
  inferInstanceAs (S.codeEquivalence.functor.Linear k)

theorem isRightExactLinear_decode : IsRightExactLinear k S.decode :=
  ⟨inferInstance, inferInstance, inferInstance⟩

instance : MonoidalPreadditive S.code.Obj :=
  monoidalPreadditive_of_faithful S.decode

instance : MonoidalLinear k S.code.Obj :=
  MonoidalLinear.ofFaithful k S.decode

instance codeRigid : RigidCategory S.code.Obj :=
  rigidCategoryOfEquivalence (F := S.decode) S.decode.asEquivalence.toAdjunction

instance (X : S.code.Obj) : PreservesFiniteColimits (tensorLeft X) := by
  have := (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits.{0, 0}
  infer_instance

instance (X : S.code.Obj) : PreservesFiniteColimits (tensorRight X) := by
  have := (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits.{0, 0}
  infer_instance

/-- The functor to the category of the code, quasi-inverse to decoding, as a monoidal functor. -/
def encode : S.carrier ⥤ S.code.Obj :=
  S.codeEquivalence.inverse

instance : S.encode.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported S.codeEquivalence.symm).functor.Monoidal

theorem isRightExactLinear_encode : IsRightExactLinear k S.encode :=
  ⟨inferInstanceAs S.codeEquivalence.inverse.Additive,
    inferInstanceAs (S.codeEquivalence.inverse.Linear k),
    inferInstanceAs (PreservesFiniteColimits S.codeEquivalence.inverse)⟩

/-- Decoding and then encoding is isomorphic to the identity. -/
def decodeEncodeIso : S.decode ⋙ S.encode ≅ 𝟭 S.code.Obj :=
  (Monoidal.equivalenceTransported S.codeEquivalence.symm).counitIso

instance : NatTrans.IsMonoidal S.decodeEncodeIso.hom :=
  inferInstanceAs
    (NatTrans.IsMonoidal (Monoidal.equivalenceTransported S.codeEquivalence.symm).counit)

/-- Encoding followed by decoding is the identity. -/
def encodeDecodeIso : S.encode ⋙ S.decode ≅ 𝟭 S.carrier :=
  S.codeEquivalence.counitIso

instance : NatTrans.IsMonoidal S.encodeDecodeIso.hom :=
  inferInstanceAs
    (NatTrans.IsMonoidal (Monoidal.equivalenceTransported S.codeEquivalence.symm).unitIso.inv)

end Canon.FiniteTensorCat

end
