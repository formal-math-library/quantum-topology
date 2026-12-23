import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointPoints

/-!
# Families of roots at the images of a point

Let a prestack in groupoids map to several others, with a functor of sets on a part of the points of
each.  The points whose images lie in these parts, with an element at each image, map to the
elements on the parts, and their morphisms are the families of morphisms of these images.

## Main definitions and results

* `SatakeTheory.jointRoots`: families of elements at the images.
* `SatakeTheory.jointSource`: the points with such a family.
* `SatakeTheory.isJoint_toSource`: their morphisms.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {ι : Type} {Q : ClassicalPrestack k}
  {P : ι → ClassicalPrestack k} (T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory)
  {L : ∀ i, ObjectProperty (P i).obj} {hL : ∀ i {a b : (P i).obj}, (a ⟶ b) → L i a → L i b}
  (R : ∀ i, (restrictPoints (P i) (L i) (hL i)).obj ⥤ Type u)

/-- Families of elements at the images of a point. -/
def jointRoots : (jointPart T hL).obj ⥤ Type u where
  obj a := ∀ i, (R i).obj ((toPart T hL i).obj a)
  map f := ↾fun s i => (R i).map ((toPart T hL i).map f) (s i)
  map_id a := ConcreteCategory.hom_ext _ _ fun s => funext fun i => by
    exact (congrArg (fun f => (R i).map f (s i)) ((toPart T hL i).map_id a)).trans
      (Functor.map_id_apply (R i) _ _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => funext fun i => by
    exact (congrArg (fun f => (R i).map f (s i)) ((toPart T hL i).map_comp f g)).trans
      (Functor.map_comp_apply (R i) _ _ _)

/-- The points with an element at each image. -/
@[reducible] def jointSource : ClassicalPrestack k :=
  elementsPrestack _ (jointRoots T R)

/-- The points under them. -/
@[reducible] def fromSource : (jointSource T R).toBasedCategory ⥤ᵇ Q.toBasedCategory :=
  (elementsProj _ (jointRoots T R)).comp
    (restrictPointsι Q (jointProperty T L) (jointProperty_of_hom T hL))

/-- One image with its element. -/
def toSource (i : ι) :
    (jointSource T R).toBasedCategory ⥤ᵇ (elementsPrestack _ (R i)).toBasedCategory where
  toFunctor :=
    { obj a := ⟨(toPart T hL i).obj a.1, a.2 i⟩
      map f := CategoryOfElements.homMk _ _ ((toPart T hL i).map f.1) (congrFun f.2 i)
      map_id a := CategoryOfElements.ext _ _ _ ((toPart T hL i).map_id a.1)
      map_comp f g := CategoryOfElements.ext _ _ _ ((toPart T hL i).map_comp f.1 g.1) }
  w := CategoryTheory.Functor.hext (fun a => (toPart T hL i).w_obj a.1) fun a b f =>
    (heq_of_eq (map_p_map (toPart T hL i) f.1)).trans (by simp [imageMap]; rfl)

variable {T}

/-- **Morphisms of points with elements are families of morphisms of their images.** -/
theorem isJoint_toSource (hT : IsJoint T) : IsJoint (toSource T R) := fun a b φ g hg => by
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := hT.restrict hL (a := a.1) (b := b.1) φ (fun i => (g i).1) hg
  refine ⟨CategoryOfElements.homMk _ _ f (funext fun i => ?_), ⟨hf, fun i =>
    CategoryOfElements.ext _ _ _ (hf' i)⟩, fun f' ⟨h, h'⟩ => CategoryOfElements.ext _ _ _
      (hu f'.1 ⟨h, fun i => congrArg Subtype.val (h' i)⟩)⟩
  exact (congrArg (fun m => (R i).map m (a.2 i)) (hf' i)).trans (g i).2

end SatakeTheory

end
