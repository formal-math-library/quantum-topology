import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.Checks.InfinityCat.SelfModuleActions
import Canon.Lemmas.InfinityCat.LeftModuleFamilyZero
import Canon.Lemmas.Links3.InfinityCat.DeltaAlgebraVertex
import Canon.Lemmas.FurtherNotions.SelfModule.Basic
import Canon.Models.FoundationalLemmas.LeftModule.ActionModule

/-!
# A monoid acting on a type as a left module in the types over themselves

In the types with the product, as a module over themselves, a monoid `M` and a type `X` on which
it acts from the left give a left module over the algebra of `M`, over the set without further
points.  The monoid need not be commutative.

## Main definitions and results

* `FoundationalLemmas.MonoidAction.monoidVertex M`: the algebra of `M` in the types.
* `FoundationalLemmas.MonoidAction.exists_leftModule`: the left module of the action, whose
  families are `(M, …, M, X)`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FoundationalLemmas.MonoidAction

attribute [local instance] isDeltaMonoidal_prodTypes

variable (M X : Type) [Monoid M] [MulAction M X]

/-- The algebra of a monoid, as an object of the associative algebras in the types with the
product. -/
noncomputable def monoidVertex : (algebraObjects (associativeMonoidal TypeProd.proj)) _⦋0⦌ :=
  deltaAlgVertex (isDeltaAlg_monoidAlg M)

/-- The family of the algebra of a monoid is `(M, …, M)`. -/
theorem algebraFamily_monoidVertex :
    algebraFamily TypeProd.proj (monoidVertex M) = nerveMap (monoidFam M) :=
  (congrArg (· ≫ pullback.fst _ _) (Equiv.symm_apply_apply _ _)).trans (monoidAlg_fst M)

/-- The families `(M, …, M, X)` of an action, as a family of the types as a module over
themselves. -/
theorem exists_selfModule_family :
    ∃ G : NDelta.{1} 1 ⟶ selfModule TypeProd.proj,
      G ≫ selfModule.toBase _ = NMarked.cut ∧
      G ≫ selfModule.arrow _ ≫ arrowEnd _ 0 = nerveMap (actionFam M X) ∧
      G ≫ selfModule.toAlgebra _ = nerveMap (monoidFam M) ∧
      ∀ e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge (selfModule.toBase _) (G.app _ e) := by
  obtain ⟨e, he, ha⟩ := Checks.SelfModuleActions.exists_iso_selfTensored
    TypeProd.isSymmetricMonoidal_proj.isCoCartesianFibration
  have hb : actionModule M X ≫ selfTensored.toBase prodTypes = 𝟙 _ := by
    rw [selfTensored.toBase, ← Category.assoc, actionModule_toOperad, monoidAlg_snd]
  have sq : IsPullback (e.hom ≫ pullback.fst _ _) (selfTensored.toBase prodTypes)
      (selfModule.toBase TypeProd.proj) NMarked.cut :=
    IsPullback.of_iso_pullback
      ⟨by rw [Category.assoc, pullback.condition, reassoc_of% he]; rfl⟩ e rfl he
  have hend : ∀ i, (actionModule M X ≫ e.hom ≫ pullback.fst _ _) ≫ selfModule.arrow _ ≫
      arrowEnd _ i = (actionModule M X ≫ (selfTensored prodTypes).ι ≫ arrowEnd _ i) ≫ prodFst :=
    fun i => by
      simp only [Category.assoc]
      rw [← map_arrowEnd]
      exact congrArg (fun φ => actionModule M X ≫ φ ≫ arrowEnd _ i) ha
  refine ⟨actionModule M X ≫ e.hom ≫ pullback.fst _ _, ?_, ?_, ?_, fun x hx => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (actionModule M X ≫ ·) sq.w).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ NMarked.cut) hb).trans (Category.id_comp _))))
  · exact (hend 0).trans (actionModule_source_fst M X)
  · exact (hend 1).trans ((congrArg (· ≫ prodFst) (actionModule_toOperad M X)).trans
      (monoidAlg_fst M))
  · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (FurtherNotions.isCommutativeModule_selfModule
        TypeProd.isSymmetricMonoidal_proj).isCoCartesianFibration sq _).2
      ((isLeftModuleObject_actionModule M X).isCoCartesianEdge x hx)

/-- The family of types without members. -/
def noTypes : TypeProd := ⟨0, fun i => i.elim0⟩

/-- The morphisms from the families `(M, …, M)` to the family without members. -/
def toNoTypes : monoidFam M ⟶ (Functor.const _).obj noTypes where
  app _ := ⟨fun _ => none, fun j => j.elim0⟩
  naturality _ _ _ := TypeProd.hom_ext (funext fun _ => Subsingleton.elim (α := Option (Fin 0)) _ _)
    fun j => j.elim0

/-- The edges of the identity of a functor are constant. -/
theorem transformationArrow_id {C D : Type 1} [Category.{0} C] [Category.{0} D] (F : C ⥤ D) :
    transformationArrow (𝟙 F) = MonoidalClosed.curry (snd _ _ ≫ nerveMap F) := by
  rw [transformationArrow, nerveHomotopy_id, lift_fst_assoc]

/-- The edges of a transformation with bijective maps are coCartesian. -/
theorem exists_coCartesianArrows {F G : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd} (α : F ⟶ G)
    (h : ∀ x j, Function.Bijective ((α.app x).map j)) :
    ∃ e : NDelta.{1} 1 ⟶ (coCartesianArrows TypeProd.proj : SSet.{1}),
      e ≫ (coCartesianArrows TypeProd.proj).ι = transformationArrow α ∧
      e ≫ (coCartesianArrows TypeProd.proj).ι ≫ arrowEnd _ 0 = nerveMap F ∧
      e ≫ (coCartesianArrows TypeProd.proj).ι ≫ arrowEnd _ 1 = nerveMap G := by
  have hr : Subcomplex.range (transformationArrow α) ≤ coCartesianArrows TypeProd.proj :=
    range_le_fullSubcomplex _ fun k => by
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
      exact (congrArg (IsCoCartesianEdge _) (ihomEdge_curry_nerveHomotopy α x)).mpr
        (TypeProd.isCoCartesianEdge_of_bijective _ (h x))
  have e : Subcomplex.lift _ hr ≫ (coCartesianArrows TypeProd.proj).ι = transformationArrow α :=
    Subcomplex.lift_ι _ _
  exact ⟨Subcomplex.lift _ hr, e,
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowEnd _ 0) e)).trans
      (transformationArrow_arrowEnd_zero α),
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowEnd _ 1) e)).trans
      (transformationArrow_arrowEnd_one α)⟩

/-- **A monoid acting on a type from the left is a left module** over the algebra of the monoid,
in the types with the product as a module over themselves.  It lies over the set without further
points, and its families are `(M, …, M, X)` with the multiplication and the action. -/
theorem exists_leftModule :
    ∃ L : (leftModuleFamily TypeProd.proj (selfModule.toBase TypeProd.proj)
        (selfModule.toAlgebra TypeProd.proj) (monoidVertex M)) _⦋0⦌,
      (leftModuleFamily.toBase _ _ _ _).app _ L = NMarked.pt 0 ∧
      (leftModuleFamily.toAlgebra _ _ _ _).app _ L = nerveEquiv.symm noTypes ∧
      lift (𝟙 (NDelta.{1} 1)) (SSet.const L) ≫ leftModuleFamily.evaluation _ _ _ _ ≫ fst _ _ ≫
        selfModule.arrow _ ≫ arrowEnd _ 0 = nerveMap (actionFam M X) := by
  obtain ⟨G, hG, hs, hr, hcart⟩ := exists_selfModule_family M X
  obtain ⟨e₁, h₁, h₁₀, h₁₁⟩ := exists_coCartesianArrows (𝟙 (monoidFam M)) fun x =>
    TypeProd.bijective_map_of_isIso (𝟙 ((monoidFam M).obj x))
  obtain ⟨e₂, -, h₂₀, h₂₁⟩ := exists_coCartesianArrows (toNoTypes M) fun _ j => j.elim0
  have h₁q : e₁ ≫ (coCartesianArrows TypeProd.proj).ι ≫ (ihom (Δ[1] : SSet.{1})).map TypeProd.proj =
      MonoidalClosed.curry (snd _ _ ≫ NDelta.cut 1) := by
    rw [← Category.assoc, h₁, transformationArrow_id]
    exact (MonoidalClosed.curry_natural_right _ _).symm
  obtain ⟨L, hL, hL', he⟩ := leftModuleFamily.exists_vertex_zero (A := monoidVertex M)
    (FurtherNotions.isCommutativeModule_selfModule TypeProd.isSymmetricMonoidal_proj) G
    (nerveEquiv.symm noTypes) e₁ e₂ hG
    (by rw [edgeSides, comp_lift, comp_lift, comp_lift, comp_lift, h₁₀, h₁₁, h₁q, hr,
          algebraFamily_monoidVertex])
    (ComposableArrows.ext₀ rfl)
    (by
      rw [comp_lift, comp_lift, h₂₀, h₂₁, hr]
      exact congrArg (lift _) (by ext d x; rfl)) hcart
  refine ⟨L, hL, hL', ?_⟩
  rw [← Category.assoc, he, lift_fst_assoc, hs]

end FoundationalLemmas.MonoidAction
