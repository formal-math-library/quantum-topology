import Canon.Lemmas.WebsterWilliamson.Resolution.FreeSheaf

/-!
# The free sheaf of an object of a site

The morphisms from the free sheaf of modules of an object to a sheaf are the sections of the sheaf
over the object.

## Main definitions

* `CategoryTheory.yonedaSection J R p`: the universal section.

## Main results

* `CategoryTheory.bijective_app_yonedaSection`: the universal property.
* `CategoryTheory.map_yonedaSection`: the restriction along a morphism.
-/

universe v u

open CategoryTheory Opposite

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Type v) [CommRing R]
  [HasSheafify J (ModuleCat.{v} R)]

/-- The universal section of the free sheaf of an object. -/
def yonedaSection (p : C) : ((freeSheaf J R).obj (yoneda.obj p)).obj.obj (op p) :=
  ((sheafificationAdjunction J (ModuleCat.{v} R)).unit.app (yoneda.obj p ⋙ ModuleCat.free R)).app
    (op p) (ModuleCat.freeMk (𝟙 p))

variable {J R}

/-- The morphisms from the free sheaf of an object to a sheaf are the sections over the object. -/
theorem bijective_app_yonedaSection (p : C) (V : Sheaf J (ModuleCat.{v} R)) :
    Function.Bijective fun g : (freeSheaf J R).obj (yoneda.obj p) ⟶ V ↦
      g.hom.app (op p) (yonedaSection J R p) := by
  let e := (sheafificationAdjunction J (ModuleCat.{v} R)).homEquiv
    (yoneda.obj p ⋙ ModuleCat.free R) V
  have he (g : (freeSheaf J R).obj (yoneda.obj p) ⟶ V) : (e g).app (op p) (ModuleCat.freeMk (𝟙 p)) =
      g.hom.app (op p) (yonedaSection J R p) :=
    congr(($(Adjunction.homEquiv_unit (adj := sheafificationAdjunction J (ModuleCat.{v} R))
      (X := yoneda.obj p ⋙ ModuleCat.free R) (f := g))).app (op p) (ModuleCat.freeMk (𝟙 p)))
  refine ⟨fun g g' h ↦ e.injective (NatTrans.ext (funext fun q ↦
    ModuleCat.free_hom_ext fun f ↦ ?_)), fun s ↦ ?_⟩
  · have h' (g : (freeSheaf J R).obj (yoneda.obj p) ⟶ V) : (e g).app q (ModuleCat.freeMk f) =
        V.obj.map f.op (g.hom.app (op p) (yonedaSection J R p)) := by
      rw [← he g]
      refine Eq.trans ?_ (NatTrans.naturality_apply (e g) f.op (ModuleCat.freeMk (𝟙 p)))
      refine congrArg ((e g).app q) (Eq.symm ?_)
      exact (ModuleCat.free_map_apply _ _).trans (congrArg ModuleCat.freeMk (Category.comp_id f))
    exact (h' g).trans ((congrArg (V.obj.map f.op) h).trans (h' g').symm)
  · let τ : yoneda.obj p ⋙ ModuleCat.free R ⟶ V.obj :=
      { app q := ModuleCat.freeDesc (↾fun f : q.unop ⟶ p ↦ V.obj.map f.op s)
        naturality q q' f := ModuleCat.free_hom_ext fun g ↦ by
          refine (congrArg (ModuleCat.freeDesc _) (ModuleCat.free_map_apply _ g)).trans ?_
          refine (ModuleCat.freeDesc_apply _ _).trans (Eq.trans ?_
            (congrArg (V.obj.map f) (ModuleCat.freeDesc_apply _ g)).symm)
          exact congr($(V.obj.map_comp g.op f) s) }
    refine ⟨e.symm τ, (he _).symm.trans ?_⟩
    rw [e.apply_symm_apply]
    exact (ModuleCat.freeDesc_apply _ _).trans congr($(V.obj.map_id (op p)) s)

/-- The restriction of the universal section along a morphism is the image of the other universal
section. -/
theorem map_yonedaSection {p q : C} (f : p ⟶ q) :
    ((freeSheaf J R).map (yoneda.map f)).hom.app (op p) (yonedaSection J R p) =
      ((freeSheaf J R).obj (yoneda.obj q)).obj.map f.op (yonedaSection J R q) := by
  let η := (sheafificationAdjunction J (ModuleCat.{v} R)).unit
  have h₁ := congr(($(η.naturality (Functor.whiskerRight (yoneda.map f) (ModuleCat.free R)))).app
    (op p) (ModuleCat.freeMk (𝟙 p)))
  refine h₁.symm.trans (Eq.trans ?_ (NatTrans.naturality_apply
    (η.app (yoneda.obj q ⋙ ModuleCat.free R)) f.op (ModuleCat.freeMk (𝟙 q))))
  refine congrArg ((η.app (yoneda.obj q ⋙ ModuleCat.free R)).app (op p)) ?_
  refine (ModuleCat.free_map_apply _ _).trans (Eq.trans ?_ (ModuleCat.free_map_apply _ _).symm)
  exact congrArg ModuleCat.freeMk ((Category.id_comp f).trans (Category.comp_id f).symm)

end CategoryTheory
