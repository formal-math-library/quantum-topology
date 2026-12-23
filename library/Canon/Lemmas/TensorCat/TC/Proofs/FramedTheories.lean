import Canon.FusionFieldTheory.Framed.Proofs.Assembly
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Main
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Main
import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels

/-!
# Framed field theories with values in the 3-category of finite tensor categories

The 3-category of finite tensor categories is the part on these of the Morita category of finitely
cocomplete linear categories.  It has presentations, and the theorems on framed field theories in
dimension three hold for each of them.  So they hold for this 3-category.

## Main results

* `TensorCat.TCPresentation.exists_framed_fieldTheory_of_isTC`: the field theory of a fusion
  category.
* `TensorCat.TCPresentation.framed_fieldTheory_iff_isSeparable_of_isTC`: the values at the point are
  the separable tensor categories.
-/

open CategoryTheory Simplicial Opposite HigherCat FusionFieldTheory
open ComparisonTheorems.TCPresentation (IsTC)

namespace TensorCat.TCPresentation

/-- **The framed field theory of a fusion category.** Let `C` be a fusion category of non-zero
global dimension over an algebraically closed field `k`. The 3-category of finite tensor categories
over `k` exists, as a part of the Morita category of finitely cocomplete linear categories. Let `A`
be this 3-category. It has a presentation, and in every presentation the object of `C` is the value
at the point of a framed three-dimensional field theory in `A`. -/
theorem exists_framed_fieldTheory_of_isTC (k : Type) [Field k] [IsAlgClosed k]
    (C : FinTensorCat.{0, 0, 1} k) [RightRigidCategory C.carrier] [IsFusion k C.carrier]
    (hC : globalDim k C.carrier ≠ 0) :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A →
        Nonempty (TCPresentation k A) ∧ ∀ P : TCPresentation k A,
          ∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
            IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj C) :=
  ⟨Supplements.exists_isTC k, fun _ hA => ⟨Supplements.nonempty_presentation_of_isTC hA,
    fun P => exists_framedTheory_of_globalDim_ne_zero P.monoidal P
      (fun _ hB => Dualizable.isFullyDualizable_obj_of_isSeparable P P.monoidal hB) C hC⟩⟩

/-- **Framed three-dimensional theories in the 3-category of finite tensor categories.** Over an
algebraically closed field `k` the 3-category of finite tensor categories exists, as a part of the
Morita category of finitely cocomplete linear categories. Let `A` be this 3-category. It has a
presentation, a labelling of its cells by finite tensor categories, by finite bimodule categories,
by their functors and by their transformations, and for every presentation `P`:

* a finite tensor category `B` is the value at the point of a framed three-dimensional field theory
  in `A` if and only if `B` is separable, and if and only if `B` is fully dualizable in `A`; this
  value determines the theory up to equivalence;
* the category of finite-dimensional vector spaces is the value of a theory;
* a finite tensor category that is not semisimple is not. -/
theorem framed_fieldTheory_iff_isSeparable_of_isTC (k : Type) [Field k] [IsAlgClosed k] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A →
        Nonempty (TCPresentation k A) ∧ ∀ P : TCPresentation k A,
          (∀ B : FinTensorCat.{0, 0, 1} k,
            ((∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
                IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B)) ↔
              IsSeparable k B.carrier) ∧
            (IsFullyDualizable A (P.obj B) ↔ IsSeparable k B.carrier) ∧
            ∀ Z Z' : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
              IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) →
                IsEquivalentObj (A.obj (1 : ℕ))
                    ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z') (P.obj B) →
                  SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) Z =
                    SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) Z') ∧
          (∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
              IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
                (P.obj (FinTensorCat.vect k))) ∧
          ∀ B : FinTensorCat.{0, 0, 1} k, ¬ IsSemisimple B.carrier →
            ¬ ∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
              IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) :=
  ⟨Supplements.exists_isTC k, fun _ hA => ⟨Supplements.nonempty_presentation_of_isTC hA,
    fun P => framedTheory_clauses P.monoidal P fun B => ⟨isSeparable_of_isFullyDualizable P B,
      fun hB => Dualizable.isFullyDualizable_obj_of_isSeparable P P.monoidal hB⟩⟩⟩

end TensorCat.TCPresentation
