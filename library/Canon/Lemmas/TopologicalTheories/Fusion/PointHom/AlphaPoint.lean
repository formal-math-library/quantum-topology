/-
The counting point and dominance of alpha induction on augmented objects.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Alpha
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.AlgEvaluation

/-!
# The point of alpha induction

Evaluated at the free object, alpha induction on augmented objects is the free module 2-functor,
so it has a counting point and its images dominate.

* `FarTopology.Fusion.alphaEval`: the evaluation.
* `FarTopology.Fusion.hasCountingPoint_alphaPseudo`: the counting point.
* `FarTopology.Fusion.hasDominantImages_alphaPseudo`: dominance.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {k : Type w₀} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] {e : M} {a : e ⟶ e} {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a}
  (hC : IsFusionTwoCategory k MC)
  (Br : BraidedMonoidalBicategory MC.toTensorAssociator MC.pentagonator MC.associahedron
    MC.tensorUnit MC.twoUnitors)
  [(algModule MC μ η).IsLinear k] {J : (endMonad MC.toTensorAssociator μ η).Alg} [Simple (𝟙 J)]
  (R : FreeRetraction k (algModule MC μ η))
  (hfree : R.free = (algModule MC μ η).freeFunctor J) (hforget : R.forget = forgetModule MC μ η)
  (hu : ∃ u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ R.free.comp R.forget,
    IsBiadjunction (F := R.free) (G := R.forget) u R.retr)

variable (J) in
/-- Evaluation at the free object, between the values of alpha induction. -/
abbrev alphaEval (x y : M) :
    ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hC.isLinear).obj x ⟶
        (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hC.isLinear).obj y) ⥤
      (((algModule MC μ η).freeFunctor J).obj x ⟶ ((algModule MC μ η).freeFunctor J).obj y) :=
  endEval _ _ J

instance alphaEval_additive (x y : M) :
    (alphaEval (μ := μ) (η := η) hC Br J x y).Additive where

instance alphaEval_linear (x y : M) :
    (alphaEval (μ := μ) (η := η) hC Br J x y).Linear k where

/-- Alpha induction evaluated at an object is the free module 2-functor there. -/
def alphaEvalIso (x y : M) :
    (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hC.isLinear).mapFunctor x y ⋙
        alphaEval hC Br J x y ≅ ((algModule MC μ η).freeFunctor J).toPseudofunctor.mapFunctor x y :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

include hC hfree hforget hu in
/-- **Images of alpha induction dominate.** -/
theorem hasDominantImages_alphaPseudo :
    HasDominantImages (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hC.isLinear) := by
  refine hasDominantImages_of_eval (F := ((algModule MC μ η).freeFunctor J).toPseudofunctor)
    (alphaEval hC Br J)
    (fun x y t t' => bijective_endEval_algModule hC R hfree hforget hu _ _ t t')
    (alphaEvalIso (J := J) hC Br) fun x y t => ?_
  obtain ⟨fgt, free, hl₁, hl₂, s, r, incl, proj, hip⟩ := R
  subst hfree hforget
  obtain ⟨u, h⟩ := hu
  exact exists_retract_freeFunctor_map hC J h t

include hC hfree hforget hu in
/-- **Alpha induction has a counting point.** -/
theorem hasCountingPoint_alphaPseudo
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit) :
    HasCountingPoint k MC (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hC.isLinear) := by
  refine hasCountingPoint_of_eval (F := ((algModule MC μ η).freeFunctor J).toPseudofunctor)
    (alphaEval hC Br J)
    (fun x y t t' => bijective_endEval_algModule hC R hfree hforget hu _ _ t t')
    (alphaEvalIso (J := J) hC Br) ?_
  obtain ⟨fgt, free, hl₁, hl₂, s, r, incl, proj, hip⟩ := R
  subst hfree hforget
  obtain ⟨u, h⟩ := hu
  exact hasCountingPoint_freeFunctor hC J h Br θ

end FarTopology.Fusion

end
