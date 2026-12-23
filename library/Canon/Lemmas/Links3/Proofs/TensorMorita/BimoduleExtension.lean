import Canon.Lemmas.Links3.Proofs.TensorMorita.BimoduleBalancedComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BimoduleExtension
import Canon.Published3.TensorCat.BimoduleBalancedExtension

/-!
# Extensions of balanced functors of bimodule categories

The proofs on the Morita theory of tensor categories extend a balanced functor of bimodule
categories along another one by a bimodule functor and a family of isomorphisms.  These are the
official extensions, whose isomorphism is one of balanced functors.

## Main result

* `Published3.Links.BimoduleExtension.equiv`: the correspondence.
-/

universe w v u

namespace Published3.Links.BimoduleExtension

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BM : Canon.BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BN : Canon.BimoduleCategory k D E N]
  {P Q : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BP : Canon.BimoduleCategory k C E P]
  [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction C Q] [MonoidalRightAction E Q] [BQ : Canon.BimoduleCategory k C E Q]
  (B : Canon.BimoduleBalancedFunctor k C D E M N P)
  (F : Canon.BimoduleBalancedFunctor k C D E M N Q)

/-- **The extensions** of a balanced functor of bimodule categories along another one in the proofs
are the official ones, with the same bimodule functors and isomorphisms. -/
noncomputable def equiv : Canon.BimoduleExtension B F ≃
    letI := (bimoduleCategoryEquiv BM).1
    letI := (bimoduleCategoryEquiv BN).1
    letI := (bimoduleCategoryEquiv BP).1
    letI := (bimoduleCategoryEquiv BQ).1
    BimoduleBalancedFunctor.Extension (BimoduleBalanced.equiv B) (BimoduleBalanced.equiv F) :=
  letI := (bimoduleCategoryEquiv BM).1
  letI := (bimoduleCategoryEquiv BN).1
  letI := (bimoduleCategoryEquiv BP).1
  letI := (bimoduleCategoryEquiv BQ).1
  { toFun X :=
      { functor := BimoduleBalancedComposition.functorEquiv X.G
        iso := TensorCat.BalancedFunctor.isoMk
          (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => X.iso m n)
            fun g => X.iso_naturality_right m g)
            fun f => NatTrans.ext (funext fun n => X.iso_naturality_left f n)) X.iso_balance
        iso_leftAction := fun c m n => (CommSq.vert_inv
          (g := Functor.LeftLinear.μₗIso X.G.toFunctor c ((B.toFunctor.obj m).obj n) ≪≫
            X.G.toFunctor.mapIso (B.leftIso c m n)) (h := F.leftIso c m n)
          ⟨(X.iso_leftAction c m n).symm.trans (Category.assoc _ _ _).symm⟩).w.symm
        iso_rightAction := fun m n e => (CommSq.vert_inv
          (g := Functor.RightLinear.μᵣIso X.G.toFunctor ((B.toFunctor.obj m).obj n) e ≪≫
            X.G.toFunctor.mapIso (B.rightIso m n e)) (h := F.rightIso m n e)
          ⟨(X.iso_rightAction m n e).symm.trans (Category.assoc _ _ _).symm⟩).w.symm }
    invFun Y :=
      { G := BimoduleBalancedComposition.functorEquiv.symm Y.functor
        iso m n := ((TensorCat.BalancedFunctor.functorIso Y.iso).app m).app n
        iso_naturality_left f n := congr_app (Y.iso.hom.natTrans.naturality f) n
        iso_naturality_right m _ _ g := (Y.iso.hom.natTrans.app m).naturality g
        iso_balance := Y.iso.hom.comm
        iso_leftAction := fun c m n => (Category.assoc _ _ _).symm.trans (CommSq.vert_inv
          (g := (Functor.LeftLinear.μₗIso Y.functor.toFunctor c ((B.toFunctor.obj m).obj n) ≪≫
            Y.functor.toFunctor.mapIso (B.leftIso c m n)).symm) (h := (F.leftIso c m n).symm)
          ⟨(Y.iso_leftAction c m n).symm⟩).w.symm
        iso_rightAction := fun m n e => (Category.assoc _ _ _).symm.trans (CommSq.vert_inv
          (g := (Functor.RightLinear.μᵣIso Y.functor.toFunctor ((B.toFunctor.obj m).obj n) e ≪≫
            Y.functor.toFunctor.mapIso (B.rightIso m n e)).symm) (h := (F.rightIso m n e).symm)
          ⟨(Y.iso_rightAction m n e).symm⟩).w.symm }
    left_inv _ := rfl
    right_inv _ := rfl }

end Published3.Links.BimoduleExtension
