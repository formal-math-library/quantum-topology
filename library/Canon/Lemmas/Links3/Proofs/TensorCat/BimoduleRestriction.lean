/-
Bimodule categories and bimodule functors restricted along monoidal functors.
-/
import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleFunctors
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleRestriction
import Canon.Published3.TensorCat.RestrictBimodule

/-!
# Restricted bimodule categories

A bimodule category can be restricted along monoidal functors to the two categories that act on it,
and so can bimodule functors.  The proofs and the official definitions write the restricted actions
in two ways: by formulas, and as actions by endofunctors.

## Main results

* `Published3.Links.BimoduleRestriction.toOther_restrictBimodule`: the restricted bimodule
  categories are equal.
* `Published3.Links.BimoduleRestriction.restrictBimoduleFunctor_agreement`: the restricted bimodule
  functors and transformations have the same data.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.BimoduleRestriction

variable {k : Type w} [Field k] {A B C D : FinTensorCat.{w, v, u} k}
  (F : A.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
  (G : B.carrier ⥤ D.carrier) [G.Monoidal] (hG : IsRightExactLinear k G)

/-- Left actions are equal if their data are. -/
theorem leftAction_ext {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    {L L' : MonoidalLeftAction C D}
    (h : L.toMonoidalLeftActionStruct = L'.toMonoidalLeftActionStruct) : L = L' := by
  cases L
  cases L'
  congr

/-- Right actions are equal if their data are. -/
theorem rightAction_ext {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    {R R' : MonoidalRightAction C D}
    (h : R.toMonoidalRightActionStruct = R'.toMonoidalRightActionStruct) : R = R' := by
  cases R
  cases R'
  congr

section

variable {A C M : Type*} [Category* A] [MonoidalCategory A] [Category* C] [MonoidalCategory C]
  [Category* M] (F : A ⥤ C) [F.Monoidal]

attribute [local instance] endofunctorMonoidalCategory

/-- The left action through a monoidal functor, as an action by endofunctors. -/
theorem restrictLeftAction_eq [MonoidalLeftAction C M] :
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (F ⋙ MonoidalLeftAction.curriedActionMop C M) = Canon.restrictLeftAction F M := by
  refine leftAction_ext ?_
  unfold Canon.restrictLeftAction
  simp only [MonoidalLeftAction.actionHom_def]
  rfl

/-- The right action through a monoidal functor, as an action by endofunctors. -/
theorem restrictRightAction_eq [MonoidalRightAction C M] :
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (F ⋙ MonoidalRightAction.curriedAction C M) = Canon.restrictRightAction F M := by
  refine rightAction_ext ?_
  unfold Canon.restrictRightAction
  simp only [MonoidalRightAction.actionHom_def]
  rfl

end

/-- Finite bimodule categories on one category are equal if their actions and their middle
isomorphisms are. -/
theorem finiteBimoduleCat_ext {C D M : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    [Category.{v} M] [Abelian M] [Linear k M] [Canon.IsFiniteCategory k M]
    {L L' : MonoidalLeftAction C M} {R R' : MonoidalRightAction D M} (hL : L = L') (hR : R = R')
    {X : letI := L; letI := R; Canon.BimoduleCategory k C D M}
    {X' : letI := L'; letI := R'; Canon.BimoduleCategory k C D M}
    (h : ∀ c m d, HEq (X.middle c m d) (X'.middle c m d)) :
    ({ carrier := M, leftAction := L, rightAction := R, bimodule := X } :
      Canon.FiniteBimoduleCat.{w, v, u} k C D) =
        { carrier := M, leftAction := L', rightAction := R', bimodule := X' } := by
  subst hL hR
  congr 1
  obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _⟩ := X
  obtain ⟨_, _, _, _, e', _, _, _, _, _, _, _⟩ := X'
  obtain rfl : e = e' := funext fun c => funext fun m => funext fun d => eq_of_heq (h c m d)
  rfl

/-- **The restricted bimodule category** of the proofs is the official one. -/
theorem toOther_restrictBimodule (M : FinBimodCat k C D) :
    letI := Canon.restrictLeftAction F M.carrier
    letI := Canon.restrictRightAction G M.carrier
    letI := Canon.BimoduleCategory.restrict (M := M.carrier) F G
      (isRightExactLinear_iff_other.1 hF) (isRightExactLinear_iff_other.1 hG)
    haveI := IsFiniteAbelian.toOther k M.carrier
    (restrictBimodule F hF G hG M).toOther = { carrier := M.carrier } :=
  @finiteBimoduleCat_ext k _ A.carrier B.carrier M.carrier _ _ _ _ _ _ _ _ _ M.instAbelian _
    (IsFiniteAbelian.toOther k M.carrier) _ _ _ _ (restrictLeftAction_eq F)
    (restrictRightAction_eq G) _ _ fun _ _ _ => HEq.rfl

open BimoduleFunctors (functorEquiv) in
/-- **The restriction of bimodule functors** of the proofs is the official one: the restrictions `Ψ`
and `Ψ'` of a bimodule functor `Φ` have the same underlying functor and the same comparisons with
the two actions, and a transformation of bimodule functors has the same restrictions. -/
theorem restrictBimoduleFunctor_agreement {M N : FinBimodCat k C D} {Φ Φ₁ : M ⟶ N} (η : Φ ⟶ Φ₁) :
    letI := Canon.restrictLeftAction F M.carrier
    letI := Canon.restrictRightAction G M.carrier
    letI := Canon.restrictLeftAction F N.carrier
    letI := Canon.restrictRightAction G N.carrier
    letI := Canon.BimoduleCategory.restrict (M := M.carrier) F G
      (isRightExactLinear_iff_other.1 hF) (isRightExactLinear_iff_other.1 hG)
    letI := Canon.BimoduleCategory.restrict (M := N.carrier) F G
      (isRightExactLinear_iff_other.1 hF) (isRightExactLinear_iff_other.1 hG)
    let R : Canon.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ⥤
        Canon.BimoduleFunctor k A.carrier B.carrier M.carrier N.carrier :=
      Canon.BimoduleFunctor.restrict F G (isRightExactLinear_iff_other.1 hF)
        (isRightExactLinear_iff_other.1 hG)
    let Ψ := R.obj (functorEquiv Φ)
    let Ψ' := (restrictBimoduleFunctor F hF G hG M N).obj Φ
    Ψ.toFunctor = Ψ'.toFunctor ∧ (∀ a m, Ψ.leftLinear.μₗ a m = Ψ'.leftLinear.μₗ a m) ∧
      (∀ m b, Ψ.rightLinear.μᵣ m b = Ψ'.rightLinear.μᵣ m b) ∧
        (R.map (FinBimodCat.toOtherTransformation η)).toNatTrans =
          ((restrictBimoduleFunctor F hF G hG M N).map η).1 :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

end Published3.Links.BimoduleRestriction
