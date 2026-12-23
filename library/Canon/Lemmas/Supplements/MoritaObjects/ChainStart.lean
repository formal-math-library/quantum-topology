import Canon.Lemmas.HigherCat.SlicePowerMap
import Canon.Lemmas.InfinityCat.LeftFibrationHom
import Canon.Lemmas.InfinityCat.LiftSquares
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.Supplements.MoritaObjects.Basic
import Canon.Lemmas.Quasicategory.EvalAtRestriction

/-!
# The first members of chains of diagrams

The maps from the nerves of the opposites of the categories `Δⁿ_{/I}` to a simplicial set form an
`n`-uple simplicial space, and the chains of such diagrams an `(n + 1)`-uple one.  Its truncation
consists of the chains with one member, which map to the diagrams.

## Main definitions

* `Supplements.shapeMaps n`: the diagrams on the nerves of the opposites of the `Δⁿ_{/I}`.
* `Supplements.chainStart n`: the first members of chains of diagrams.

## Main results

* `Supplements.keepsLifts_chainStart`
* `Supplements.algValue_eq`: the diagram that an algebra gives.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat InfinityCat
open MonoidalClosed (pre)

noncomputable section

namespace Supplements

variable (n : ℕ)

/-- The simplicial sets of maps out of the nerves of the opposites of the categories `Δⁿ_{/I}`. -/
abbrev shapeMaps : SSet.{u} ⥤ NUpleSimplicialSpace.{u} n :=
  MonoidalClosed.internalHom.flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (NDelta.overFunctor.{u} n).op

/-- The first vertex of a chain. -/
abbrev firstMember (K : Fin (n + 1) → SimplexCategory) :
    (SSet.stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

/-- Multi-indices with a zero appended and taken away. -/
abbrev toInitAppend : 𝟭 _ ⟶ appendZeroFunctor n 1 ⋙ initFunctor n :=
  eqToHom (appendZeroFunctor_comp_initFunctor n).symm

/-- A chain of one diagram has one vertex. -/
theorem eq_firstMember {I : Fin n → SimplexCategory}
    (v : (SSet.stdSimplex.{u}.obj ((appendZeroFunctor n 1).obj I (Fin.last n))) _⦋0⦌) :
    v = firstMember n ((appendZeroFunctor n 1).obj I) := by
  have : Subsingleton
      ((SSet.stdSimplex.{u}.obj ((appendZeroFunctor n 1).obj I (Fin.last n))) _⦋0⦌) := by
    rw [appendZeroFunctor_obj_last]
    exact SSet.stdSimplex.objEquiv.subsingleton
  exact Subsingleton.elim _ _

variable {n} in
/-- Evaluation at a vertex is natural. -/
theorem map_comp_evalAt {T X Y : SSet.{u}} (f : X ⟶ Y) (t : T _⦋0⦌) :
    (ihom T).map f ≫ SSet.evalAt Y t = SSet.evalAt X t ≫ f := by
  rw [SSet.evalAt, SSet.evalAt, Category.assoc, ← ihom.ev_naturality, ← Category.assoc,
    ← Category.assoc]
  congr 1

variable {n} in
/-- Restriction and composition, at a vertex. -/
theorem map_comp_pre_comp_evalAt {T T' X Y : SSet.{u}} (f : X ⟶ Y) (κ : T' ⟶ T) {t : T _⦋0⦌}
    {t' : T' _⦋0⦌} (h : κ.app _ t' = t) :
    ((ihom T).map f ≫ (pre κ).app Y) ≫ SSet.evalAt Y t' = SSet.evalAt X t ≫ f := by
  rw [Category.assoc, SSet.pre_app_comp_evalAt, h, map_comp_evalAt]

/-- The first members of the chains of diagrams. -/
def chainStart : algAmbient.{u} n ⋙ NUpleSimplicialSpace.truncation n 1 ⟶ shapeMaps n where
  app X :=
    { app := fun I => SSet.evalAt _ (firstMember n ((appendZeroFunctor n 1).obj I.unop)) ≫
        (pre (NDelta.overMap ((toInitAppend n).app I.unop))).app X
      naturality := fun I J f => by
        let g := (appendZeroFunctor n 1).map f.unop
        have h : f.unop ≫ (toInitAppend n).app I.unop =
            (toInitAppend n).app J.unop ≫ (initFunctor n).map g := (toInitAppend n).naturality _
        have e : (pre (NDelta.overMap ((initFunctor n).map g))).app X ≫
            (pre (NDelta.overMap ((toInitAppend n).app J.unop))).app X =
              (pre (NDelta.overMap ((toInitAppend n).app I.unop))).app X ≫
                (pre (NDelta.overMap f.unop)).app X := by
          rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
            ← MonoidalClosed.pre_map, ← NDelta.overMap_comp, ← NDelta.overMap_comp, h]
        have e' := map_comp_pre_comp_evalAt ((pre (NDelta.overMap ((initFunctor n).map g))).app X)
          (SSet.stdSimplex.map (g (Fin.last n))) (eq_firstMember n (SSet.stdSimplex.map
            (g (Fin.last n)) |>.app _ (firstMember n ((appendZeroFunctor n 1).obj J.unop))))
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) e).trans (Category.assoc _ _ _).symm))) }
  naturality X Y f := NatTrans.ext (funext fun I =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_comp_evalAt ((ihom _).map f) _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pre _).naturality f)).trans
        (Category.assoc _ _ _).symm))))

variable {n} {X B : SSet.{u}}

/-- Lifts of chains of diagrams along a left fibration are lifts of their first members. -/
theorem keepsLifts_chainStart {π : X ⟶ B} (hπ : SSet.leftFibrations π)
    (I : Fin n → SimplexCategory) :
    KeepsLifts (((chainStart n).app X).app (op I))
      (((algAmbient n).map π).app (op ((appendZeroFunctor n 1).obj I)))
      ((ihom (NDelta.over I)).map π) (((chainStart n).app B).app (op I)) := by
  have (Y : SSet.{u}) : IsIso ((pre (NDelta.overMap ((toInitAppend n).app I))).app Y) :=
    inferInstanceAs (IsIso ((MonoidalClosed.internalHom.map
      ((NDelta.overFunctor n).map ((toInitAppend n).app I)).op).app Y))
  have h : IsPullback ((pre (NDelta.overMap ((toInitAppend n).app I))).app X)
      ((ihom _).map π) ((ihom _).map π) ((pre (NDelta.overMap ((toInitAppend n).app I))).app B) :=
    .of_horiz_isIso ⟨((pre _).naturality π).symm⟩
  exact (KeepsLifts.evalAt (SSet.leftFibrations_ihom_map hπ _) _ (leftAnodyne_vertexZero _)).comp
    (.of_isPullback h)

/-- The diagram of the constant maps, at the first member of a chain. -/
theorem chainStart_comp_pre_toOver :
    ((chainStart n).app X).app (op (zeroIndex n)) ≫ (pre (NDelta.toOver (zeroIndex n))).app X =
      SSet.evalAt _ (firstMember n ((appendZeroFunctor n 1).obj (zeroIndex n))) ≫
        (pre (NDelta.toOver _)).app X := by
  have h {I J : Fin n → SimplexCategory} (e : I = J) :
      NDelta.toOver.{u} I ≫ NDelta.overMap (eqToHom e) = NDelta.toOver J := by
    subst e
    exact (congrArg (_ ≫ ·) (NDelta.overMap_id _)).trans (Category.comp_id _)
  have e : NDelta.toOver.{u} (zeroIndex n) ≫ NDelta.overMap ((toInitAppend n).app (zeroIndex n)) =
      NDelta.toOver _ := by
    rw [eqToHom_app, h]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (fun t => NatTrans.app t X)
    ((MonoidalClosed.pre_map _ _).symm.trans (congrArg pre e))))

/-- The diagram with values in `B` that an object among the composite algebras gives. -/
theorem algValue_eq {V : SSet.{u}} (P : V ⟶ B) :
    algValue P n ((appendZeroFunctor n 1).obj (zeroIndex n)) =
      ((chainStart n).app _).app (op (zeroIndex n)) ≫ (pre (NDelta.toOver (zeroIndex n))).app _ ≫
        (ihom _).map (fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ P) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) chainStart_comp_pre_toOver.symm).trans
    (Category.assoc _ _ _))

end Supplements

end
