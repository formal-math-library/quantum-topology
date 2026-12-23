/-
A bimodule category as a module category over the product of the two acting categories.
-/
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse
import Canon.Lemmas.TensorCat.Dual.DenseActionFunctor
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingEnd
import Canon.Lemmas.TensorCat.KongZheng.ModuleEndRestrict
import Canon.TensorCat.TC.Cells
import Canon.TensorCat.TC.Product

/-!
# Bimodule categories as module categories over a Deligne product

For a finite bimodule category `M` from `C` to `D` and a presentation `P` of `A` as the product
`C ⊠ Dᵐᵒᵖ`, the action `(c, d) ⊙ₗ m = c ⊙ₗ (m ⊙ᵣ d)` of `C × Dᵐᵒᵖ` extends to `A`.

* `TensorCat.FinTensorCat.Product.envelopingModuleAction P M`: the action of `A` on `M`.
* `TensorCat.FinTensorCat.Product.envelopingLinearOver`: its comparison with the action of
  `C × Dᵐᵒᵖ`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

variable {k : Type w} [Field k] {C D A : FinTensorCat.{w, v, v + 1} k}

namespace FinBimodCat

variable (M : FinBimodCat k C D)

/-- The left action of `C × Dᵐᵒᵖ` on a finite bimodule category:
`(c, d) ⊙ₗ m = c ⊙ₗ (m ⊙ᵣ d)`. -/
@[reducible]
def pairAction : MonoidalLeftAction (C.carrier × D.mop.carrier) M.carrier :=
  BimoduleCategory.prodAction C.carrier D.carrier M.carrier

attribute [local instance] pairAction

/-- The action of `C × Dᵐᵒᵖ` as a functor of two variables. -/
def pairActionFunctor : C.carrier × D.mop.carrier ⥤ M.carrier ⥤ M.carrier :=
  @MonoidalLeftAction.curriedAction (C.carrier × D.mop.carrier) M.carrier _ _ _ M.pairAction

/-- For a fixed object `(c, d)` the action is right exact linear. -/
theorem isRightExactLinear_pairActionFunctor_obj (x : C.carrier × D.mop.carrier) :
    IsRightExactLinear k (M.pairActionFunctor.obj x) :=
  IsRightExactLinear.of_iso
    (F := (MonoidalRightAction.curriedAction D.carrier M.carrier).obj x.2.unmop ⋙
      (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj x.1)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    ((M.rightAction_bilinear.1 _).comp (M.leftAction_bilinear.1 _))

/-- For a fixed object acted on, the action is right exact linear in each of `c` and `d`. -/
theorem isRightExactBilinear_curry_pairActionFunctor_flip_obj (m : M.carrier) :
    IsRightExactBilinear k (Functor.curry.obj (M.pairActionFunctor.flip.obj m)) := by
  let : Preadditive D.carrierᴹᵒᵖ := mopPreadditiveStructure D.carrier
  let : Linear k D.carrierᴹᵒᵖ := mopLinearStructure D.carrier k
  refine ⟨fun c => ?_, fun d => ?_⟩
  · refine IsRightExactLinear.of_iso
      (F := unmopFunctor D.carrier ⋙
        (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m ⋙
          (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c)
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun {d d'} g => ?_))
      ((isRightExactLinear_unmopFunctor D.carrier).comp
        ((M.rightAction_bilinear.2 m).comp (M.leftAction_bilinear.1 c)))
    change (c ⊴ₗ m ⊴ᵣ g.unmop) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 c ⊵ₗ (m ⊙ᵣ d.unmop) ≫ c ⊴ₗ m ⊴ᵣ g.unmop
    simp
  · refine IsRightExactLinear.of_iso
      (F := (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj (m ⊙ᵣ d.unmop))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun {c c'} f => ?_))
      (M.leftAction_bilinear.2 _)
    change f ⊵ₗ (m ⊙ᵣ d.unmop) ≫ 𝟙 _ =
      𝟙 _ ≫ f ⊵ₗ (m ⊙ᵣ d.unmop) ≫ c' ⊴ₗ m ⊴ᵣ 𝟙 d.unmop
    simp

end FinBimodCat

namespace FinTensorCat.Product

attribute [local instance] FinBimodCat.pairAction

variable (P : Product C D.mop A) (M : FinBimodCat k C D)

/-- The functor of a presentation of a product is dense for right exact functors. -/
theorem isRexDense_functor : IsRexDense k P.functor := by
  have h := P.isDeligneTensorProduct.isRexDense
  rwa [Functor.uncurry_obj_curry_obj] at h

/-- The action of `C × Dᵐᵒᵖ` on `M` extends along `P` to a functor `A × M → M`, right exact
linear in each variable. -/
theorem exists_envelopingActionFunctor :
    ∃ t : DenseLeftActionFunctor P.functor (𝟭 M.carrier), IsRightExactBilinear k t.act := by
  obtain ⟨G, hG, ⟨e⟩⟩ := P.isDeligneTensorProduct.exists_bifunctor_iso_left
    M.isFiniteAbelian.abelian M.isFiniteAbelian.abelian M.pairActionFunctor
    M.isRightExactLinear_pairActionFunctor_obj
    M.isRightExactBilinear_curry_pairActionFunctor_flip_obj
  rw [Functor.uncurry_obj_curry_obj] at e
  refine ⟨{ act := G
            φ := fun x y => (e.app x).app y
            φ_natural_left := fun f y => ?_
            φ_natural_right := fun x _ _ g => ?_ }, hG⟩
  · exact congrArg (fun t => t.app y) (e.hom.naturality f)
  · exact (e.hom.app x).naturality g

/-- A right exact bilinear functor `A × M → M` extending the action of `C × Dᵐᵒᵖ`. -/
noncomputable def envelopingActionFunctor : DenseLeftActionFunctor P.functor (𝟭 M.carrier) :=
  (P.exists_envelopingActionFunctor M).choose

/-- The data of the action of `A` on `M`. -/
noncomputable def envelopingActionData : DenseLeftActionData P.functor (𝟭 M.carrier) :=
  (P.envelopingActionFunctor M).denseLeftActionData P.isRexDense_functor (isRexDense_id k)
    M.isFiniteAbelian.abelian A.tensor_bilinear (P.exists_envelopingActionFunctor M).choose_spec

/-- The action of `A ≅ C ⊠ Dᵐᵒᵖ` on the bimodule category `M`. -/
@[reducible]
noncomputable def envelopingModuleAction : MonoidalLeftAction A.carrier M.carrier :=
  (P.envelopingActionData M).monoidalLeftAction

/-- The action of `A` on `M` is right exact linear in each variable. -/
theorem isRightExactBilinear_envelopingAction :
    letI := P.envelopingModuleAction M
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction A.carrier M.carrier) :=
  (P.exists_envelopingActionFunctor M).choose_spec

/-- The action of `A` on `M` is bilinear on morphisms. -/
theorem actionLinear_envelopingAction :
    letI := P.envelopingModuleAction M
    ActionLinear k A.carrier M.carrier :=
  letI := P.envelopingModuleAction M
  actionLinear_of_isRightExactBilinear (P.isRightExactBilinear_envelopingAction M)

/-- The action of `C × Dᵐᵒᵖ` on `M` is the restriction along `P` of that of `A`. -/
noncomputable def envelopingLinearOver :
    letI := P.envelopingModuleAction M
    LeftLinearOver P.functor (𝟭 M.carrier) :=
  letI := P.envelopingModuleAction M
  { iso := fun x m => ((P.envelopingActionData M).φ' x m).symm
    naturality_left := fun {x x'} f m =>
      comp_inv_eq_inv_comp ((P.envelopingActionData M).φ' x m)
        ((P.envelopingActionData M).φ' x' m) ((P.envelopingActionData M).φ'_natural_left f m)
    naturality_right := fun x {m m'} g =>
      comp_inv_eq_inv_comp ((P.envelopingActionData M).φ' x m)
        ((P.envelopingActionData M).φ' x m') ((P.envelopingActionData M).φ'_natural_right x g)
    associativity := fun x x' m =>
      leftComparison_inv_associativity (Functor.LaxMonoidal.μ P.functor x x')
        (Functor.OplaxMonoidal.δ P.functor x x') (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        ((P.envelopingActionData M).actionAssocIso_hom_app_comp x x' m)
    unitality := fun m =>
      leftComparison_inv_unitality (Functor.LaxMonoidal.ε P.functor)
        (Functor.OplaxMonoidal.η P.functor) (Functor.Monoidal.η_ε _) _ _
        ((P.envelopingActionData M).actionUnitIso_hom_app m) }

end FinTensorCat.Product

end TensorCat
