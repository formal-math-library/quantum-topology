/-
Invertible bimodule categories from invertible module categories.
-/
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.Picard.PicardModel
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Invertible bimodule categories from invertible module categories

Over a non-degenerate braided fusion category an invertible module category gives an invertible
bimodule category, and inequivalent module categories give inequivalent bimodule categories. A
braided category of lines over `ℤ/3` has an invertible module category not equivalent to itself,
hence an invertible bimodule category that is not equivalent to the regular one.

## Main results

* `TensorCat.SemisimpleModuleCat.isInvertible_toBimod`: invertibility passes to bimodules.
* `TensorCat.SemisimpleModuleCat.isEquivalent_of_toBimod`: equivalence is reflected.
* `TensorCat.InversionExample.exists_isInvertible_not_isEquivalent_regular`: the example.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorCat

universe w v u

namespace SemisimpleModuleCat

/-- Equivalent induced bimodule categories come from equivalent module categories. -/
theorem isEquivalent_of_toBimod {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] {M N : SemisimpleModuleCat k C}
    (h : M.toBimod.IsEquivalent N.toBimod) : M.IsEquivalent N := by
  obtain ⟨F, hF⟩ := h
  let F' : M.carrier ⥤ N.carrier := F.toFunctor
  let _ : F'.LeftLinear C.carrier := F.leftLinear
  exact ⟨moduleFunctor F' F.isRightExactLinear,
    isModuleFunctor_moduleFunctor F' F.isRightExactLinear, hF⟩

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- Over a non-degenerate braided fusion category the bimodule category induced by an invertible
module category is invertible. -/
theorem isInvertible_toBimod (hC : HasTrivialMugerCenter C.carrier) {M : SemisimpleModuleCat k C}
    (hM : M.IsInvertible) : M.toBimod.IsInvertible := by
  let X : PicardModel hC := ULiftHom.objUp ⟨M, hM⟩
  have : IsCategoricalGroup (PicardModel hC) := PicardModel.isCategoricalGroup
  obtain ⟨b, h, h'⟩ := isUnit_iff_exists.1 (IsCategoricalGroup.isUnit_skeleton (toSkeleton X))
  obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = b := _root_.Quotient.exists_rep b
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h h'
  obtain ⟨e⟩ := _root_.Quotient.exact h
  obtain ⟨e'⟩ := _root_.Quotient.exact h'
  have hs : (selfToRegular C).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 C.carrier).IsEquivalence
  exact ⟨(PicardModel.toSub Y).1.toBimod,
    ⟨((PicardModel.prodPresentation hC (PicardModel.toSub X) (PicardModel.toSub Y)).1.postcomp
      (PicardModel.functor e.hom) (PicardModel.functor_spec e.hom).2.1).postcomp
        (selfToRegular C) hs⟩,
    ⟨((PicardModel.prodPresentation hC (PicardModel.toSub Y) (PicardModel.toSub X)).1.postcomp
      (PicardModel.functor e'.hom) (PicardModel.functor_spec e'.hom).2.1).postcomp
        (selfToRegular C) hs⟩⟩

end SemisimpleModuleCat

namespace InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- **A non-unit invertible bimodule category.** -/
theorem exists_isInvertible_not_isEquivalent_regular :
    ∃ M : FinBimodCat ℂ lines lines,
      M.IsInvertible ∧ ¬ M.IsEquivalent (FinBimodCat.regular lines) := by
  by_contra hne
  push Not at hne
  have hC := lines_hasTrivialMugerCenter
  have key : ∀ x : PicardClasses ℂ lines,
      x = Quot.mk _ ⟨SemisimpleModuleCat.self lines, SemisimpleModuleCat.isInvertible_self⟩ := by
    intro x
    induction x using Quot.ind with
    | _ M =>
      obtain ⟨F, hF⟩ := hne _ (SemisimpleModuleCat.isInvertible_toBimod hC M.2)
      obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence
        (SemisimpleModuleCat.selfToRegular lines)
        (inferInstanceAs (𝟭 lines.carrier).IsEquivalence)
      have : G.toFunctor.IsEquivalence :=
        Functor.IsEquivalence.mk' (SemisimpleModuleCat.selfToRegular lines).toFunctor
          (FinBimodCat.toFunctorIso ε).symm (FinBimodCat.toFunctorIso η)
      have : F.toFunctor.IsEquivalence := hF
      refine Quot.sound (SemisimpleModuleCat.isEquivalent_of_toBimod ⟨F ≫ G, ?_⟩)
      change (F.toFunctor ⋙ G.toFunctor).IsEquivalence
      infer_instance
  exact inversionAut_ne_one ((picardClassesEquiv hC).symm.injective ((key _).trans (key _).symm))

end InversionExample

end TensorCat

end
