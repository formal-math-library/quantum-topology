/-
Bimodule structures as objects of Mathlib's category of bimodules.
-/
import Canon.Lemmas.Bimod.MoritaShiftHom
import Canon.Lemmas.Bimod.ShiftTwist
import Canon.TensorCat.FRS.MoritaEquivalence

/-!
# Bimodule structures and bimodule objects

* `CategoryTheory.BimoduleStructure.toBimodObj P`: a bimodule structure as a bimodule object.
* `CategoryTheory.BimoduleStructure.bijective_toBimodObj`: every bimodule object is one.
* `CategoryTheory.BimoduleStructure.homLinearEquiv`: `homSubmodule` is the space of maps of
  bimodule objects.
* `CategoryTheory.BimoduleStructure.nonempty_induceIso`: an induced bimodule is a shifted one, for
  the half-braidings `CategoryTheory.Center.crossingObj`.
* `CategoryTheory.BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver`: a coequalizer
  presentation of the tensor product over the middle algebra gives Mathlib's one.
* `TensorCat.inductionMultiplicity_eq_finrank_shift`: the induction multiplicities are dimensions
  of spaces of maps out of shifted regular bimodules.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The half-braiding of an object by which an algebra passes over it (`true`) or under it
(`false`): the inverse braiding, resp. the braiding. -/
def crossingObj : Bool → C → Center C
  | true, U => Center.revObj U
  | false, U => Center.ofBraidedObj U

end CategoryTheory.Center

namespace CategoryTheory.BimoduleStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B A' M N : C} [MonObj A] [MonObj B]

/-- A bimodule structure as a bimodule object. -/
def toBimodObj (P : BimoduleStructure A B M) : Bimod (Mon.mk A) (Mon.mk B) where
  X := M
  actLeft := P.actLeft
  actRight := P.actRight
  one_actLeft := P.one_actLeft
  left_assoc := P.mul_actLeft
  actRight_one := P.actRight_one
  right_assoc := P.actRight_mul
  middle_assoc := P.actLeft_actRight

/-- **The bimodule structures on an object are Mathlib's bimodule objects** with this underlying
object. -/
theorem bijective_toBimodObj : Function.Bijective fun P : BimoduleStructure A B M =>
    (⟨P.toBimodObj, rfl⟩ : {N : Bimod (Mon.mk A) (Mon.mk B) // N.X = M}) := by
  constructor
  · rintro ⟨l, r, _⟩ ⟨l', r', _⟩ h
    obtain ⟨-, h, h'⟩ := Bimod.mk.inj (congrArg Subtype.val h)
    have hl : l = l' := eq_of_heq h
    have hr : r = r' := eq_of_heq h'
    subst hl hr
    rfl
  · rintro ⟨N, rfl⟩
    exact ⟨⟨N.actLeft, N.actRight, N.one_actLeft, N.left_assoc, N.actRight_one, N.right_assoc,
      N.middle_assoc⟩, rfl⟩

section Linear

variable (k : Type w) [Semiring k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The space of morphisms commuting with both actions is that of maps of bimodule objects. -/
def homLinearEquiv (P : BimoduleStructure A B M) (Q : BimoduleStructure A B N) :
    P.homSubmodule k Q ≃ₗ[k] (P.toBimodObj ⟶ Q.toBimodObj) where
  toFun f :=
    { hom := f.1
      left_act_hom := f.2.1.symm
      right_act_hom := f.2.2.symm }
  invFun Φ := ⟨Φ.hom, Φ.left_act_hom.symm, Φ.right_act_hom.symm⟩
  map_add' _ _ := Bimod.hom_ext _ _ rfl
  map_smul' _ _ := Bimod.hom_ext _ _ rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Linear

/-- An induced bimodule is a shifted one. -/
theorem nonempty_induceIso [BraidedCategory C] (P : BimoduleStructure A B M) (s t : Bool)
    (U V : C) :
    Nonempty ((P.induce s t U V).toBimodObj ≅
      Bimod.shift (Center.crossingObj s U) (Center.crossingObj t V) P.toBimodObj) := by
  cases s <;> cases t
  all_goals
    refine ⟨Bimod.isoOfIso (α_ U M V) ?_ ?_⟩
    all_goals
      dsimp [toBimodObj, induce, induceLeft, induceRight, Center.crossingObj, Bimod.shift,
        Bimod.shiftLeft, Bimod.shiftRight, BraidedCategory.crossRightwards,
        BraidedCategory.crossLeftwards, Center.revObj, Center.ofBraidedObj]
      monoidal

section Tensor

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [MonObj A']

/-- A coequalizer presentation of the tensor product over the middle algebra gives an
isomorphism with the tensor product of bimodule objects. -/
theorem nonempty_tensorBimod_iso_of_isTensorOver {X : C} {P : BimoduleStructure A B M}
    {Q : BimoduleStructure B A' N} {R : BimoduleStructure A A' X} {π : M ⊗ N ⟶ X}
    (h : P.IsTensorOver Q R π) : Nonempty (P.toBimodObj.tensorBimod Q.toBimodObj ≅ R.toBimodObj) := by
  obtain ⟨hc⟩ := h.isCoequalizer
  have hbal : P.actRight ▷ N ≫ π = (α_ M B N).hom ≫ M ◁ Q.actLeft ≫ π :=
    h.condition.trans (Category.assoc _ _ _)
  let f : (P.toBimodObj.tensorBimod Q.toBimodObj).X ≅ R.toBimodObj.X :=
    (colimit.isColimit (parallelPair (P.actRight ▷ N)
      ((α_ M B N).hom ≫ M ◁ Q.actLeft))).coconePointUniqueUpToIso hc
  have hf : Bimod.tensorπ P.toBimodObj Q.toBimodObj ≫ f.hom = π :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one
  refine ⟨Bimod.isoOfIso (P := P.toBimodObj.tensorBimod Q.toBimodObj) (Q := R.toBimodObj) f ?_ ?_⟩
  · rw [← cancel_epi (A ◁ Bimod.tensorπ P.toBimodObj Q.toBimodObj)]
    refine ((Bimod.whiskerLeft_tensorπ_actLeft_assoc P.toBimodObj Q.toBimodObj f.hom).trans ?_)
    rw [hf]
    refine h.left_compat.symm.trans ?_
    rw [← hf]
    exact MonoidalCategory.whiskerLeft_comp_assoc A (Bimod.tensorπ P.toBimodObj Q.toBimodObj) f.hom
      R.actLeft
  · rw [← cancel_epi (Bimod.tensorπ P.toBimodObj Q.toBimodObj ▷ A')]
    refine ((Bimod.tensorπ_whiskerRight_actRight_assoc P.toBimodObj Q.toBimodObj f.hom).trans ?_)
    rw [hf]
    refine h.right_compat.symm.trans ?_
    rw [← hf]
    exact comp_whiskerRight_assoc (Bimod.tensorπ P.toBimodObj Q.toBimodObj) f.hom A' R.actRight

end Tensor

end CategoryTheory.BimoduleStructure

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- Induction multiplicities as dimensions of spaces of maps of bimodule objects. -/
theorem inductionMultiplicity_eq_finrank_shift (s t : Bool) (A : C) [MonObj A] (U V : C) :
    inductionMultiplicity k s t A U V = Module.finrank k
      (Bimod.shift (Center.crossingObj s U) (Center.crossingObj t V) (Bimod.regular (Mon.mk A)) ⟶
        Bimod.regular (Mon.mk A)) := by
  obtain ⟨e⟩ := (BimoduleStructure.self A).nonempty_induceIso s t U V
  exact ((BimoduleStructure.homLinearEquiv k _ _).trans
    (Linear.homCongr k e (Iso.refl (BimoduleStructure.self A).toBimodObj))).finrank_eq

end TensorCat
