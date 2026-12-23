/-
The functor between the two categories of local modules is braided.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.Centre
import Canon.Lemmas.TensorCat.LocalBridge.Equivalence
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# The braiding of local modules in two presentations

Let `A` be a separable commutative algebra of a braided monoidal category `C` with coequalizers
preserved by the tensor product.  The functor `Links5.localToRetract hA` from the local modules,
as objects of `C` with an action of `A`, to the local modules, as retracts of free modules, is
braided monoidal: it carries the tensor product over `A` to the tensor product of retracts, and the
braiding induced by that of `C` to the braiding cut down by the idempotents.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits

namespace Links5

open Canon Canon.CentralAlgebra TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

noncomputable instance (hA : IsSeparableAlgebra A) : (localToRetract hA).Monoidal :=
  SubcategoryLift.monoidal (isLocalModule A) (LocalMod.toProjMod hA ⋙ extendProj A)
    (absorbsMonodromy_toProjMod hA)

/-- The tensorators carry the inverse braiding of local modules to that of their retracts. -/
theorem braiding_inv_comp_μ (hA : IsSeparableAlgebra A) (M N : LocalMod A) :
    (β_ ((localToRetract hA).obj M) ((localToRetract hA).obj N)).inv ≫
        Functor.LaxMonoidal.μ (localToRetract hA) M N =
      Functor.LaxMonoidal.μ (localToRetract hA) N M ≫ (localToRetract hA).map (β_ M N).inv := by
  refine ObjectProperty.hom_ext _ ?_
  change ((LocalModules.centre ((localToRetract hA).obj N)).2.β
      ((extendProj A).obj ((LocalMod.toProjMod hA).obj M))).hom ≫
        Functor.LaxMonoidal.μ (LocalMod.toProjMod hA ⋙ extendProj A) M N =
      Functor.LaxMonoidal.μ (LocalMod.toProjMod hA ⋙ extendProj A) N M ≫
        (extendProj A).map ((LocalMod.toProjMod hA).map (β_ M N).inv)
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc, ← Functor.map_comp,
    LocalMod.μ_comp_map_braiding_inv hA N M, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (centre_β_comp_extendProj_μ hA N ((LocalMod.toProjMod hA).obj M))).trans
      (Category.assoc _ _ _))

noncomputable instance (hA : IsSeparableAlgebra A) : (localToRetract hA).Braided where
  braided M N := by
    rw [← cancel_epi (β_ ((localToRetract hA).obj M) ((localToRetract hA).obj N)).inv,
      Iso.inv_hom_id_assoc, reassoc_of% braiding_inv_comp_μ hA M N, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

end Links5
