/-
Two forms of the isomorphism between induced modules and free modules of equivariant objects.
-/
import Canon.Lemmas.Links5.Proofs.FreeEquivariant
import Canon.Lemmas.Links5.Proofs.InducedModule
import Canon.Lemmas.Published5.InducedFreeEquivariant
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedFreeMonoidal

/-!
# Induced modules of equivariant objects and free modules

Let a finite group `G` act on a linear monoidal category `C`. The module over the functions on `G`
that an equivariant object `Y` of `C` induces is isomorphic to the free module on `Y`. The proof
that `C` is recovered from its equivariantization has this isomorphism as
`TensorCat.Gauging.RegularPoints.indFreeEquivariantIso`, for a system `P` of idempotents of the
algebra of functions. When these are the delta functions, the isomorphism of modules is
`Published5.IsRepCentralFunctor.inducedFreeIso`.

* `Links5.inducedEquivariantIso`: the two functors of induced modules on equivariant objects are
  isomorphic, by the identity in `C`.
* `Links5.inducedFreeIso_trans`: the isomorphisms of these functors with the functor of free modules
  correspond, and `Links5.inducedFreeIso_app`: so do the isomorphisms of modules.
-/

noncomputable section

namespace Links5

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.Gauging
open Published5 (IsRepCentralFunctor inductionTranslate)

universe w v u

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] {T : GroupAction G C} [HasFiniteBiproducts C]
  [∀ g, (T.F g).Additive]

/-- The two isomorphisms between the object induced by the translate `T_g X` and the object induced
by `X` are the same. -/
theorem inductionTranslate_hom_val (g : G) (X : C) :
    (inductionTranslate T g X).hom.1 = RegularPoints.translationHom g X :=
  biproduct.hom_ext' _ _ fun x => (Published5.ι_inductionTranslate T g x X).trans
    (RegularPoints.ι_translationHom g X x).symm

variable [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIdempotentComplete (Equivariant T)] {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [DecidableEq G] {P : RegularPoints Φ}
  (hP : ∀ g, P.point g = IsRepCentralFunctor.point e (Pi.single g 1))

/-- The isomorphism between the two functors of induced modules is compatible with the isomorphisms
by which they commute with the actions of `G`. -/
theorem compatibleWithAction_inducedModuleIso :
    Equivariant.CompatibleWithAction (T := T) (T' := Φ.deEquivAction) h.inducedTranslateIso
      P.indTranslationIso (inducedModuleIso h hP).hom := fun g X =>
  Mod.hom_ext _ _ (Equivariant.hom_ext ((Category.id_comp _).trans
    ((inductionTranslate_hom_val g X).symm.trans (Category.comp_id _).symm)))

/-- The two functors that send an equivariant object of `C` to the equivariant module that it
induces are isomorphic, by the identity of the underlying objects of `C`. -/
def inducedEquivariantIso : Equivariant.mapFunctor h.compatibleWithγ_inducedTranslateIso ≅
    Equivariant.mapFunctor P.compatibleWithγ_indTranslationIso :=
  NatIso.ofComponents
    (fun Y => Equivariant.isoMk (X := Equivariant.mapObj h.compatibleWithγ_inducedTranslateIso Y)
      (Y := Equivariant.mapObj P.compatibleWithγ_indTranslationIso Y)
      ((inducedModuleIso h hP).app Y.obj)
      (Equivariant.isHom_app h.compatibleWithγ_inducedTranslateIso
        P.compatibleWithγ_indTranslationIso (compatibleWithAction_inducedModuleIso h hP) Y))
    fun f => Equivariant.hom_ext ((inducedModuleIso h hP).hom.naturality f.1)

/-- The two isomorphisms between the functor of induced modules on equivariant objects and the
functor of free modules are the same, up to the isomorphisms between the two forms of each functor.
-/
theorem inducedFreeIso_trans : h.mapInducedFreeIso ≪≫ freeEquivariantIso Φ =
    inducedEquivariantIso h hP ≪≫ P.indFreeEquivariantIso := by
  refine Iso.ext (NatTrans.ext (funext fun Y => Equivariant.hom_ext (Mod.hom_ext _ _
    (Equivariant.hom_ext (biproduct.hom_ext' _ _ fun x => ?_)))))
  change biproduct.ι (fun g => (T.F g).obj Y.obj) x ≫ (h.freeObjIso Y).inv ≫ 𝟙 _ =
    biproduct.ι (fun g => (T.F g).obj Y.obj) x ≫ 𝟙 _ ≫ P.indFreeMap Y
  rw [Category.comp_id, Category.id_comp]
  refine (biproduct.ι_desc _ x).trans (Eq.trans ?_ (P.ι_indFreeMap Y x).symm)
  rw [RegularPoints.freePoint, hP]
  congr!

/-- The two isomorphisms between the module that an equivariant object induces and its free module
are the same, up to the isomorphisms between the two forms of these modules. -/
theorem inducedFreeIso_app (Y : Equivariant T) :
    h.inducedFreeIso.hom.hom.app Y ≫ ((freeEquivariantIso Φ).hom.app Y).1 =
      (inducedModuleIso h hP).hom.app Y.obj ≫ (P.indFreeEquivariantIso.hom.app Y).1 :=
  h.inducedFreeIso_hom_app Y ▸ congrArg (fun e => (e.hom.app Y).1) (inducedFreeIso_trans h hP)

end Links5

end
