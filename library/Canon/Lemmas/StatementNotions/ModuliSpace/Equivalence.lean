import Canon.Lemmas.StatementNotions.ModuliSpace.SEquivalence
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Moduli spaces of equivalent stacks

A moduli space of a stack is one of every equivalent stack.

## Main results

* `StatementNotions.IsModuliSpace.whisker`
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry

namespace StatementNotions

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {Z : Type w'} [Category.{v'} Z]
  {π : Y ⥤ Over B} {π' : Z ⥤ Over B}

section SEquivalence

variable {F : Y ⥤ Z} (α : F ⋙ π' ≅ π)
  (hπ : ∀ {a b : Z} (f : a ⟶ b), π'.IsStronglyCartesian (π'.map f) f)
  {K : Type u} [Field K] {b : Spec (CommRingCat.of K) ⟶ B} {x y : CostructuredArrow π (Over.mk b)}

/-- The object over a scheme to which a functor over the base takes an object. -/
abbrev mapObject (x : CostructuredArrow π (Over.mk b)) : CostructuredArrow π' (Over.mk b) :=
  CostructuredArrow.mk (Y := F.obj x.left) (α.hom.app x.left ≫ x.hom)

/-- A functor over the base keeps maps of objects over a scheme. -/
abbrev mapHom (f : x ⟶ y) : mapObject α x ⟶ mapObject α y :=
  CostructuredArrow.homMk (F.map f.left) (by
    have h := α.hom.naturality_assoc f.left y.hom
    rw [CostructuredArrow.w] at h
    exact h)

/-- The object over a field to which a functor takes an object over a field. -/
instance [IsIso x.hom] : IsIso (mapObject α x).hom :=
  inferInstanceAs (IsIso (α.hom.app x.left ≫ x.hom))

include hπ

/-- A functor over the base keeps degenerations. -/
theorem IsDegeneration.map (h : IsDegeneration x y) :
    IsDegeneration (mapObject α x) (mapObject α y) := by
  obtain ⟨hx, hy, f, u, i, p, j, -, -, -, hf, hi, ⟨z⟩⟩ := h
  let e (a : Y) : (π'.obj (F.obj a)).left ≅ (π.obj a).left := (Over.forget B).mapIso (α.app a)
  have : Nonempty (π'.obj (mapObject α f).left).left := ⟨(e f.left).inv ((π.map i.left).left z)⟩
  have hi' : (π'.map (F.map i.left)).left = (e u.left).hom ≫ (π.map i.left).left ≫ (e f.left).inv :=
    ((Iso.eq_comp_inv _).2 (congrArg CommaMorphism.left (α.hom.naturality i.left))).trans
      (Category.assoc _ _ _)
  refine ⟨inferInstance, inferInstance, mapObject α f, mapObject α u, mapHom α i, mapHom α p,
    mapHom α j, hπ _, hπ _, hπ _, isIntegral_of_isOpenImmersion (e f.left).hom, ?_,
    ⟨(e u.left).inv z⟩⟩
  change IsOpenImmersion (π'.map (F.map i.left)).left
  rw [hi']
  infer_instance

/-- A functor over the base keeps S-equivalence. -/
theorem IsSEquivalent.map (h : IsSEquivalent x y) :
    IsSEquivalent (mapObject α x) (mapObject α y) := by
  induction h with
  | rel x y h => exact .rel _ _ (h.map α hπ)
  | refl x => exact .refl _
  | symm x y _ h => exact .symm _ _ h
  | trans x y z _ _ h h' => exact .trans _ _ _ h h'

end SEquivalence

/-- **A moduli space of a stack is one of every equivalent stack.** The stacks are fibred in
groupoids, so all maps in them are cartesian. -/
theorem IsModuliSpace.whisker {c : Cocone π'} (hc : IsModuliSpace c) (e : Y ≌ Z)
    (hZ : ∀ {a b : Z} (f : a ⟶ b), π'.IsStronglyCartesian (π'.map f) f)
    (hY : ∀ {a b : Y} (f : a ⟶ b),
      (e.functor ⋙ π').IsStronglyCartesian ((e.functor ⋙ π').map f) f) :
    IsModuliSpace (c.whisker e.functor) where
  nonempty_isColimit := hc.nonempty_isColimit.map fun h => h.whiskerEquivalence e
  exists_lift K _ _ b p := by
    obtain ⟨z, i, hi⟩ := hc.exists_lift K b p
    exact ⟨e.inverse.obj z, π'.mapIso (e.counitIso.app z) ≪≫ i,
      (Category.assoc _ _ _).trans ((congrArg _ hi).trans (c.w (e.counitIso.app z).hom))⟩
  eq_iff K _ _ b x y _ _ := by
    let α : e.functor ⋙ π' ≅ e.functor ⋙ π' := Iso.refl _
    let β : e.inverse ⋙ e.functor ⋙ π' ≅ π' := Functor.isoWhiskerRight e.counitIso π'
    have hi (x : CostructuredArrow (e.functor ⋙ π') (Over.mk b)) :
        (e.functor ⋙ π').map (e.unitIso.hom.app x.left) ≫ (mapObject β (mapObject α x)).hom =
          x.hom :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ 𝟙 _ ≫ x.hom) ((π'.map_comp _ _).symm.trans
        ((congrArg π'.map (e.functor_unitIso_comp x.left)).trans (π'.map_id _)))).trans (by simp))
    have h (x : CostructuredArrow (e.functor ⋙ π') (Over.mk b)) [IsIso x.hom] :
        inv (mapObject α x).hom ≫ c.ι.app (mapObject α x).left =
          inv x.hom ≫ (c.whisker e.functor).ι.app x.left := by
      congr 1
    have i (x : CostructuredArrow (e.functor ⋙ π') (Over.mk b)) [IsIso x.hom] :
        IsSEquivalent x (mapObject β (mapObject α x)) :=
      isSEquivalent_of_iso (CostructuredArrow.isoMk (e.unitIso.app x.left) (hi x))
    refine (iff_of_eq (congrArg₂ Eq (h x) (h y))).symm.trans
      ((hc.eq_iff K b (mapObject α x) (mapObject α y)).trans ⟨fun h => ?_, fun h => h.map α hZ⟩)
    exact .trans _ _ _ (i x) (.trans _ _ _ (h.map β hY) (.symm _ _ (i y)))

end StatementNotions

end
