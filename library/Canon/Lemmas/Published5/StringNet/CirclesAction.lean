import Canon.Lemmas.Published5.StringNet.CirclesHom
import Canon.Lemmas.Published5.StringNet.InsertionMap

/-!
# The action of the category of boundary values on the string nets of a surface

## Main results

* `Published5.StringNet.Collars.act`: the action of the morphisms between boundary values.
* `Published5.StringNet.Collars.act_homMk`: on graphs it is the insertion.
* `Published5.StringNet.Collars.act_id`, `Published5.StringNet.Collars.act_comp`: it is an action.
-/

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open BordismPresentation.StringNet
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type} {U V W : A → CircleValue C}

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} [Fintype A]

namespace Collars

variable (c : Collars σ A)

/-- **The action of the morphisms between boundary values** on the string nets of a surface. -/
noncomputable def act : (CirclesCat.obj k V ⟶ CirclesCat.obj k W) →ₗ[k]
    SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] SpaceWithLegs k σ c.interior (c.value W) :=
  PiTensorProduct.lift (c.insertSpace k)

theorem act_tprod (f : ∀ a, CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a)) :
    c.act k (V := V) (W := W) (tprod k f) = c.insertSpace k f :=
  lift.tprod _

theorem act_homMk (F : ∀ a, AnnulusGraph (V a) (W a)) (Γ : GraphWithLegs σ c.interior (c.value V)) :
    c.act k (CirclesCat.homMk k F) (SpaceWithLegs.mk k Γ) =
      SpaceWithLegs.mk k (collarInsertion Γ F) :=
  (LinearMap.congr_fun (lift.tprod (φ := c.insertSpace k) _) _).trans (c.insertSpace_mk k F Γ)

theorem act_id : c.act k (𝟙 (CirclesCat.obj k V)) = .id :=
  (lift.tprod (φ := c.insertSpace k) _).trans
    (c.insertSpace_identityGraph k (isUnitCentral_of_isFusion k C))

theorem act_comp (f : CirclesCat.obj k U ⟶ CirclesCat.obj k V)
    (g : CirclesCat.obj k V ⟶ CirclesCat.obj k W) : c.act k (f ≫ g) = c.act k g ∘ₗ c.act k f := by
  refine LinearMap.congr_fun (f := c.act k ∘ₗ Linear.rightComp k _ g)
    (g := LinearMap.llcomp k _ _ _ (c.act k g) ∘ₗ c.act k)
    (LinearMap.ext_on_range (span_homMk k) fun F => ?_) f
  refine LinearMap.congr_fun (f := c.act k ∘ₗ Linear.leftComp k _ (CirclesCat.homMk k F))
    (g := LinearMap.lcomp k _ (c.act k (CirclesCat.homMk k F)) ∘ₗ c.act k)
    (LinearMap.ext_on_range (span_homMk k) fun G => SpaceWithLegs.hom_ext fun Γ => ?_) g
  simp only [LinearMap.comp_apply, Linear.leftComp_apply, LinearMap.lcomp_apply, homMk_comp_homMk,
    act_homMk]
  exact (c.mk_insertion_stack Γ F G (isUnitCentral_of_isFusion k C)).symm

end Collars

end Published5.StringNet
