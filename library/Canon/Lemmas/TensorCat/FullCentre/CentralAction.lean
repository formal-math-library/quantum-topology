/-
Full centres from the monoidal structure of the central action.
-/
import Canon.Lemmas.TensorCat.FullCentre.Algebra
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Realization

/-!
# Full centres and the central action

The Drinfeld centre of a linear monoidal category `C` acts on a module category `M`, and the action
is a monoidal functor `F` to the dual category with the reversed tensor product.

* `TensorCat.FullCentre.isCounit_unmop`: an algebra `A` of the centre with a universal morphism
  `F A ⟶ 𝟙` that is multiplicative and unital is a full centre of `M`.
-/

universe w v u v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open MonoidalOpposite

namespace TensorCat.FullCentre

open DrinfeldCenter (forget)
open ModFunctor (toCenter)
open KongZheng (centreAct pullNat mulNat natApp natApp_ext natApp_pullNat natApp_mulNat)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- An algebra of the centre with a universal morphism from its action to the identity that is
multiplicative and unital for the monoidal structure of the central action is a full centre. -/
theorem isCounit_unmop {A : DrinfeldCenter C} [MonObj A]
    (e : (centreAct k C M).obj A ⟶ 𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)
    (hbij : ∀ Z : DrinfeldCenter C,
      Function.Bijective fun g : Z ⟶ A => (centreAct k C M).map g ≫ e)
    (hmul : (centreAct k C M).map μ[A] ≫ e =
      Functor.OplaxMonoidal.δ (centreAct k C M) A A ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ _)).hom)
    (hone : (centreAct k C M).map η[A] ≫ e = Functor.OplaxMonoidal.η (centreAct k C M)) :
    IsCounit A e.unmop := by
  let e' : centerObj k M (toCenter A) ⟶ 𝟙_ (ModuleEnd k C M) := e.unmop
  refine ⟨fun Z => (Function.bijective_iff_has_inverse.2
    ⟨Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩).comp (hbij Z), ?_, fun p => ?_⟩
  · change pullNat ((forget C).map μ[A]) (toNat e') = mulNat (toNat e') (toNat e')
    let β := DrinfeldCenter.halfBraiding A ((forget C).obj A)
    have h1 := congrArg (Functor.LaxMonoidal.μ (centreAct k C M) A A ≫ ·) hmul
    simp only [Functor.Monoidal.μ_δ_assoc] at h1
    rw [MonoidalCategory.tensorHom_def] at h1
    have h2 : pullNat (β.hom ≫ (forget C).map μ[A]) (toNat e') =
        mulNat (toNat e') (toNat e') := natApp_ext fun p => by
      have h3 := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app p) h1
      change ((αₗ ((forget C).obj A) ((forget C).obj A) p).inv ≫ β.hom ⊵ₗ p) ≫
          (forget C).map μ[A] ⊵ₗ p ≫ natApp (toNat e') p =
        ((forget C).obj A ⊴ₗ natApp (toNat e') p ≫ natApp (toNat e') p) ≫ 𝟙 p at h3
      rw [Category.comp_id, Category.assoc] at h3
      refine Eq.trans ?_ ((congrArg ((αₗ ((forget C).obj A) ((forget C).obj A) p).hom ≫ ·)
        h3).trans (natApp_mulNat _ _ p).symm)
      refine Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm
      exact (congrArg (· ≫ natApp (toNat e') p) (comp_actionHomLeft _ _ p)).trans
        (Category.assoc _ _ _)
    have h4 := congrArg (pullNat β.inv) (h2.trans (pullNat_halfBraiding_mulNat e').symm)
    rw [← KongZheng.pullNat_comp, ← KongZheng.pullNat_comp] at h4
    refine ((congrArg (pullNat · (toNat e')) ?_).trans h4).trans ?_
    · exact (β.inv_hom_id_assoc ((forget C).map μ[A])).symm
    · rw [Iso.inv_hom_id]
      exact natApp_ext fun p => by simp [natApp_pullNat]
  · have h1 := congrArg (Functor.LaxMonoidal.ε (centreAct k C M) ≫ ·) hone
    simp only [Functor.Monoidal.ε_η] at h1
    have h3 := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app p) h1
    change (ModuleEnd.natTrans (Functor.LaxMonoidal.ε (centreAct k C M)).unmop).app p ≫
      (forget C).map η[A] ⊵ₗ p ≫ natApp (toNat e') p = 𝟙 p at h3
    rw [show (ModuleEnd.natTrans (Functor.LaxMonoidal.ε (centreAct k C M)).unmop).app p =
      (λₗ p).inv from DoubleCentralizer.natTrans_ε_toModuleEndMop_app k C M p] at h3
    refine (cancel_epi (λₗ[C] p).inv).1 ?_
    rw [Iso.inv_hom_id]
    exact h3

end TensorCat.FullCentre
