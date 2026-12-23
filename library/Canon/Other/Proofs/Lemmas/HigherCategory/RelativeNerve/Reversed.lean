import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Opposite

/-!
# Reversed chains

Reading a chain backwards identifies the chains of an opposite category with those of the
category, so maps out of a nerve reverse to maps out of the nerve of the opposite category into
the opposite simplicial set, and the opposite of a relative nerve lies over the nerve of the
opposite category.

## Main definitions

* `Canon.revMap`, `Canon.unrevMap`
* `Canon.RelativeNerve.reversedBase`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

variable {C : Type} [SmallCategory C] {k : ℕ}

theorem map_homOfLE_heq {D : Type} [Category D] (c : Fin (k + 1) ⥤ D) {i i' j j' : Fin (k + 1)}
    (hi : i = i') (hj : j = j') (u : i ⟶ j) (u' : i' ⟶ j') : c.map u ≍ c.map u' := by
  subst hi hj
  rw [Subsingleton.elim u u']

theorem opChain_reverseChain (c : ComposableArrows Cᵒᵖ k) : opChain (reverseChain c) = c :=
  CategoryTheory.Functor.hext (fun i ↦ congrArg c.obj i.rev_rev) fun i j u ↦
    map_homOfLE_heq c i.rev_rev j.rev_rev (homOfLE (Fin.rev_le_rev.2 (Fin.rev_le_rev.2 u.le))) u

variable {W : SSet.{u}}

/-- A map out of a nerve, reversed. -/
def revMap (T : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ W) :
    SSet.uliftFunctor.{u, 0}.obj (nerve Cᵒᵖ) ⟶ W.op where
  app m := ↾fun c ↦ SSet.opObjEquiv.symm
    (T.app m ⟨reverseChain (c.down : ComposableArrows Cᵒᵖ m.unop.len)⟩)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun c ↦ by
    show SSet.opObjEquiv.symm (T.app m' ⟨reverseChain _⟩) =
      SSet.opObjEquiv.symm (W.map (SimplexCategory.rev.map g.unop).op (T.app m ⟨_⟩))
    refine congrArg SSet.opObjEquiv.symm ((congrArg (T.app m') ?_).trans
      (NatTrans.naturality_apply T (SimplexCategory.rev.map g.unop).op _))
    exact congrArg ULift.up (reverseChain_map g c.down)

/-- A map into an opposite simplicial set out of the nerve of an opposite category, reversed. -/
def unrevMap (T : SSet.uliftFunctor.{u, 0}.obj (nerve Cᵒᵖ) ⟶ W.op) :
    SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ W where
  app m := ↾fun c ↦ SSet.opObjEquiv
    (T.app m ⟨opChain (c.down : ComposableArrows C m.unop.len)⟩)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun c ↦ by
    let g' : m ⟶ m' := (SimplexCategory.rev.map g.unop).op
    have hg : SimplexCategory.rev.map g'.unop = g.unop := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ (Fin.rev_rev _).trans
        (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    have h := congrArg SSet.opObjEquiv
      (NatTrans.naturality_apply T g' ⟨opChain (c.down : ComposableArrows C m.unop.len)⟩)
    rw [SSet.op_map, Equiv.apply_symm_apply, hg] at h
    refine Eq.trans ?_ h
    show SSet.opObjEquiv (T.app m' ⟨opChain _⟩) = _
    refine congrArg (fun x ↦ SSet.opObjEquiv (T.app m' x)) (congrArg ULift.up ?_)
    exact opChain_map g c.down

namespace RelativeNerve

variable {I : Type} [SmallCategory I]

/-- The opposite of a relative nerve over the nerve of the opposite of the base. -/
def reversedBase (F : I ⥤ SSet.{u}) :
    (relativeNerve F).op ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve Iᵒᵖ) where
  app m := ↾fun (s : (relativeNerve F).op.obj m) ↦
    (⟨opChain (SSet.opObjEquiv (X := relativeNerve F) s).base⟩ :
      ULift.{u} ((nerve Iᵒᵖ).obj m))
  naturality m m' g := by
    ext s
    have hg : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop) = g.unop :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
        (Fin.rev_rev _).trans (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    have e := opChain_map (SimplexCategory.rev.map g.unop).op
      (SSet.opObjEquiv (X := relativeNerve F) s).base
    rw [Quiver.Hom.unop_op, hg] at e
    exact congrArg ULift.up e

theorem revMap_reversedBase {F : I ⥤ SSet.{u}} (G : C ⥤ I)
    (T : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ relativeNerve F)
    (hT : T ≫ baseNerve F = SSet.uliftFunctor.{u, 0}.map (nerveMap G)) :
    revMap T ≫ reversedBase F = SSet.uliftFunctor.{u, 0}.map (nerveMap G.op) :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨c⟩ ↦ ULift.ext _ _ (by
    have h := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hT m)
      ⟨reverseChain (c : ComposableArrows Cᵒᵖ m.unop.len)⟩)
    refine (congrArg opChain h).trans ?_
    exact CategoryTheory.Functor.hext (fun i ↦ congrArg (fun j ↦ G.op.obj
        ((c : ComposableArrows Cᵒᵖ m.unop.len).obj j)) i.rev_rev) fun i j u ↦
      map_homOfLE_heq ((c : ComposableArrows Cᵒᵖ m.unop.len) ⋙ G.op) i.rev_rev j.rev_rev
        (homOfLE (Fin.rev_le_rev.2 (Fin.rev_le_rev.2 u.le))) u)

theorem unrevMap_baseNerve {F : I ⥤ SSet.{u}} (G : C ⥤ I)
    (T : SSet.uliftFunctor.{u, 0}.obj (nerve Cᵒᵖ) ⟶ (relativeNerve F).op)
    (hT : T ≫ reversedBase F = SSet.uliftFunctor.{u, 0}.map (nerveMap G.op)) :
    unrevMap T ≫ baseNerve F = SSet.uliftFunctor.{u, 0}.map (nerveMap G) :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨c⟩ ↦ ULift.ext _ _ (by
    have h : reverseChain (opChain (SSet.opObjEquiv
          (T.app m ⟨opChain (c : ComposableArrows C m.unop.len)⟩)).base) =
        reverseChain (opChain (c : ComposableArrows C m.unop.len) ⋙ G.op) :=
      congrArg (fun x ↦ reverseChain x.down) (ConcreteCategory.congr_hom
        (NatTrans.congr_app hT m) ⟨opChain (c : ComposableArrows C m.unop.len)⟩)
    rw [reverseChain_opChain] at h
    refine h.trans ?_
    exact CategoryTheory.Functor.hext (fun i ↦ congrArg (fun j ↦ G.obj
        ((c : ComposableArrows C m.unop.len).obj j)) i.rev_rev) fun i j u ↦
      map_homOfLE_heq ((c : ComposableArrows C m.unop.len) ⋙ G) i.rev_rev j.rev_rev
        (homOfLE (Fin.rev_le_rev.2 (Fin.rev_le_rev.2 u.le))) u)

end RelativeNerve

end Canon
