/-
Evaluation of endofunctors of augmented objects at a free object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.Evaluation
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.FreeCountingPoint

/-!
# Evaluation on augmented objects

For the free retraction of augmented objects at an object with simple identity, with the forgetful
module 2-functor as right biadjoint, evaluation at that object is fully faithful on module
transformations between linear endofunctors.

* `FarTopology.Fusion.bijective_endEval_algModule`: the statement.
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

/-- **Evaluation at the free object is fully faithful.** -/
theorem bijective_endEval_algModule (hC : IsFusionTwoCategory k MC)
    [(algModule MC μ η).IsLinear k] {J : (endMonad MC.toTensorAssociator μ η).Alg} [Simple (𝟙 J)]
    (R : FreeRetraction k (algModule MC μ η))
    (hfree : R.free = (algModule MC μ η).freeFunctor J) (hforget : R.forget = forgetModule MC μ η)
    (hu : ∃ u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ R.free.comp R.forget,
      IsBiadjunction (F := R.free) (G := R.forget) u R.retr)
    (X Y : LinearModuleEnd k (algModule MC μ η)) (t t' : X ⟶ Y) :
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _) := by
  obtain ⟨fgt, free, hl₁, hl₂, s, r, incl, proj, hip⟩ := R
  subst hfree hforget
  obtain ⟨u, h⟩ := hu
  exact bijective_endEval_map
    ⟨forgetModule MC μ η, (algModule MC μ η).freeFunctor J, hl₁, hl₂, s, r, incl, proj, hip⟩
    (fun t => exists_retract_freeFunctor_map hC J h t)
    ((algModule MC μ η).freeFunctor_obj_unit J) X Y t t'

end FarTopology.Fusion

end
