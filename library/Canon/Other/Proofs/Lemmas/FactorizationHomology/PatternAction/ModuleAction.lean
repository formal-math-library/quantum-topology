import Canon.Other.Proofs.Lemmas.Category.ModRightActionMonoidal
import Canon.Other.Proofs.Lemmas.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.Evaluation

/-!
# Modules over an algebra acted on at the marked interval

A cocone valued in the modules over an algebra, on which the action from the right puts the marked
disc, with the associativity and unit of that action, has that action as action at the marked
interval. When its distinguished object is the free module of rank one, the algebra is its moduli
algebra.

## Main definitions

* `Canon.MarkedInterval.moduleBoundaryAction`: the action.

## Main results

* `Canon.MarkedInterval.isModuliAlgebra_moduleBoundaryAction`
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon.MarkedInterval

universe w v u uS

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [IsLocallyPresentable.{v} A] {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  (I : MarkedInterval o) {a : Mon A} {σ : DiscCocone k A (actionMonad a A).Algebra o}
  (T : JoinCoconeIso I σ (moduleRightAction a))
  (hμ : ∀ {r : ℕ} (e : DiscEmbeddings o r) (c d : A) (X : Fin r → A),
    (moduleRightActionTensorIso a c d).hom.app (σ.value.obj e X) = (T.assocIso e c d X).hom)
  (hε : (moduleRightActionUnitIso a).inv.app σ.distinguished = T.unitIso.inv)

/-- The action from the right as the action at the marked interval. -/
def moduleBoundaryAction : BoundaryAction I σ where
  act := moduleRightAction a
  colinear := isCocontinuousBilinear_moduleRightAction a
  insertion := T
  monoidal := moduleRightActionMonoidal a
  μ_value := hμ
  ε_distinguished := hε

/-- The algebra is the moduli algebra when the distinguished object is its free module of rank
one. -/
theorem isModuliAlgebra_moduleBoundaryAction (φ : σ.distinguished ≅ (freeModule a).obj (𝟙_ A)) :
    (moduleBoundaryAction I T hμ hε).IsModuliAlgebra a := by
  let F := moduleRightAction a
  refine ⟨(F.obj a.X).map φ.hom ≫ freeModuleEvaluation a ≫ φ.inv, ?_, ?_, ?_⟩
  · intro c
    have e : (fun f : c ⟶ a.X => (F.map f).app σ.distinguished ≫
        (F.obj a.X).map φ.hom ≫ freeModuleEvaluation a ≫ φ.inv) =
        fun f => (F.obj c).map φ.hom ≫
          ((F.map f).app ((freeModule a).obj (𝟙_ A)) ≫ freeModuleEvaluation a) ≫ φ.inv :=
      funext fun f => by rw [← (F.map f).naturality_assoc, Category.assoc]
    show Function.Bijective _
    refine e ▸ ?_
    exact ((Iso.homCongr ((F.obj c).mapIso φ).symm φ.symm).bijective.comp
      (bijective_freeModuleEvaluation a c))
  · show (F.map η[a.X]).app σ.distinguished ≫ (F.obj a.X).map φ.hom ≫ _ = T.unitIso.hom
    have hu : T.unitIso.hom = (moduleRightActionUnitIso a).hom.app σ.distinguished :=
      ((Iso.inv_eq_inv T.unitIso ((moduleRightActionUnitIso a).app _)).1 hε.symm)
    rw [← (F.map η[a.X]).naturality_assoc, reassoc_of% freeModuleEvaluation_one a, hu]
    have n := (moduleRightActionUnitIso a).hom.naturality φ.hom
    exact (reassoc_of% n) φ.inv |>.trans (by simp)
  · show (F.map μ[a.X]).app σ.distinguished ≫ (F.obj a.X).map φ.hom ≫ _ =
      (T.tensorIso a.X a.X).inv ≫ _
    have ht : T.tensorIso a.X a.X =
        (moduleRightActionTensorIso a a.X a.X).app σ.distinguished := by
      refine Iso.ext ?_
      rw [← T.assocIso_empty]
      exact (hμ (DiscEmbeddings.empty o) a.X a.X Fin.elim0).symm
    rw [← (F.map μ[a.X]).naturality_assoc, reassoc_of% freeModuleEvaluation_mul a, ht]
    have n := (moduleRightActionTensorIso a a.X a.X).inv.naturality φ.hom
    refine ((reassoc_of% n) _).trans (congrArg (_ ≫ ·) ?_)
    show (F.obj a.X).map ((F.obj a.X).map φ.hom) ≫ (F.obj a.X).map (freeModuleEvaluation a) ≫ _ =
      (F.obj a.X).map ((F.obj a.X).map φ.hom ≫ freeModuleEvaluation a ≫ φ.inv) ≫
        (F.obj a.X).map φ.hom ≫ _
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Canon.MarkedInterval

end
