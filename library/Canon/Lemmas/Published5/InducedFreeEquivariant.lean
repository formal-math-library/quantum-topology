/-
Induced modules and free modules of equivariant objects, with the actions of the group.
-/
import Canon.Lemmas.Published5.InducedModuleTranslate
import Canon.Published5.InducedFree

/-!
# The actions of the group on induced modules of equivariant objects

Let a finite group `G` act on a linear monoidal category `C`, and let `D` be the category of
equivariant objects. The functor of induced modules from `C` to the de-equivariantization of `D`
commutes with the actions of `G`, so it gives a functor between the categories of equivariant
objects. This functor is the canonical functor from `D` to the equivariantization of its
de-equivariantization: the isomorphism of the induced modules with the free modules commutes with
the actions of `G`.

* `Published5.IsRepCentralFunctor.isHom_freeModuleIso`: the isomorphism commutes with the actions.
* `Published5.IsRepCentralFunctor.mapInducedFreeIso`: the isomorphism of functors.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v u

attribute [local instance] CentralFunctor.tensorCategory

namespace IsRepCentralFunctor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [MonoidalPreadditive C]
  [∀ g, (T.F g).Additive] [MonoidalLinear k C] [IsIdempotentComplete (Equivariant T)]

omit [MonoidalLinear k C] in
/-- The component at `Y` of the inverse of the isomorphism of tensor functors. -/
theorem inducedFreeIso_inv_app (Y : Equivariant T) :
    h.inducedFreeIso.inv.hom.app Y = (h.freeModuleIso Y).hom :=
  Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext _ _ fun g =>
    (h.existsUnique_inducedFreeIso.choose_spec.1 Y g).trans (h.freeObjIso_π Y g).symm))

omit [MonoidalLinear k C] in
/-- The component at `Y` of the isomorphism of tensor functors. -/
theorem inducedFreeIso_hom_app (Y : Equivariant T) :
    h.inducedFreeIso.hom.hom.app Y = (h.freeModuleIso Y).inv :=
  (h.freeModuleIso Y).comp_hom_eq_id.1 (h.inducedFreeIso_inv_app Y ▸
    congrArg (fun a => a.hom.app Y) h.inducedFreeIso.hom_inv_id)

/-- The isomorphism from the free module on `Y` to the module that `Y` induces commutes with the
actions of `G` on the two modules. -/
theorem isHom_freeModuleIso (Y : Equivariant T) : Equivariant.IsHom ((freeEquivariant Φ).obj Y)
    (Equivariant.mapObj h.compatibleWithγ_inducedTranslateIso Y) (h.freeModuleIso Y).hom := fun g =>
  Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext _ _ fun a => by
    change ((h.freeObjIso Y).hom ≫ (inductionTranslate T g Y.obj).inv.1 ≫
        biproduct.map fun h => (T.F h).map (Y.u g).hom) ≫ _ =
      ((regularTranslationAut Φ g).hom.1 ▷ Y.obj ≫ (h.freeObjIso Y).hom) ≫ _
    have h1 : (Y.u (a * g)).inv ≫ (T.γ a g).inv.app Y.obj ≫ (T.F a).map (Y.u g).hom =
        (Y.u a).inv := by
      rw [Iso.inv_comp_eq, ← cancel_epi ((T.γ a g).hom.app Y.obj), Iso.hom_inv_id_app_assoc,
        ← reassoc_of% Y.comm a g, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, Category.assoc, Category.assoc, biproduct.map_π,
      reassoc_of% inductionTranslate_inv_π, freeObjIso_π_assoc, freeObjIso_π,
      whiskerRight_comp_tensorHom_assoc, h.regularTranslationAut_eval, ← h1,
      ← tensorHom_comp_whiskerLeft_assoc, leftUnitor_naturality]))

/-- On equivariant objects the functor of induced modules is isomorphic to the canonical functor to
the equivariantization of the de-equivariantization. -/
def mapInducedFreeIso : Equivariant.mapFunctor h.compatibleWithγ_inducedTranslateIso ≅
    (freeEquivariant Φ).toFunctor :=
  (NatIso.ofComponents
    (fun Y => Equivariant.isoMk (h.freeModuleIso Y) (h.isHom_freeModuleIso Y)) fun f =>
      Equivariant.hom_ext (h.freeNatIso.hom.naturality f)).symm

end IsRepCentralFunctor

end Published5

end
