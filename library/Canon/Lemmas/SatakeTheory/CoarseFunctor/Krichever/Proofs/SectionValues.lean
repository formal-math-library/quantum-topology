import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PointHomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SheafValues

/-!
# Values of sections at dg points

A section of a quasi-coherent sheaf, as a map from the structure sheaf in the triangulated category,
has a value at each dg point, in the homology of degree zero of the sheaf there; a function has one
in the ring.  The values are compatible along maps of points and with pullbacks, and linear over the
functions.  At a strongly initial point every element is the value of exactly one section.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.sectionValue`, `SatakeTheory.CoarseFunctor.functionValue`
* `SatakeTheory.CoarseFunctor.sheafValueMap_sectionValue`: maps of points.
* `SatakeTheory.CoarseFunctor.sectionValue_pullSection`: pullbacks.
* `SatakeTheory.CoarseFunctor.sectionValue_comp`: linearity.
* `SatakeTheory.CoarseFunctor.bijective_sectionValue`: strongly initial points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

section Unit

variable (Y) in
/-- Homology in degree zero of sheaves, as functors on the dg points. -/
def sheafValues : StableHomotopy (isStableCategory_qcoh Y) ⥤
    ((truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory ⥤ RingModule k :=
  (pointHomology Y).flip.copyObj (fun K => sheafPointHomology K.as.as) fun K =>
    eqToIso (flip_pointHomology_obj K)

variable (Y) in
theorem pointHomology_eq : pointHomology Y = (sheafValues Y).flip := by
  have h : (pointHomology Y).flip = sheafValues Y :=
    Functor.ext_of_iso (Functor.isoCopyObj _ _ _) flip_pointHomology_obj fun _ => rfl
  exact congrArg Functor.flip h

/-- The value of one. -/
def unitValue (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (((sheafValues Y).flip.obj (HomotopyCategory.mk v)).obj (unitObject Y)).module :=
  (((eqToHom (pointHomology_eq Y)).app (HomotopyCategory.mk v)).app (unitObject Y)).map
    (unitElement v)

theorem hasUnit_unitValue (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    RingModule.HasUnit ((sheafValues Y).flip.obj (HomotopyCategory.mk v)) (unitValue v) := by
  rw [unitValue]
  exact (hasUnit_unitElement v).of_eq (pointHomology_eq Y)

/-- Maps of dg points keep the value of one. -/
theorem sheafValues_map_unitValue {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v') :
    (((sheafValues Y).flip.map (HomotopyCategory.homMk E.toTruncated)).app (unitObject Y)).map
      (unitValue v) = unitValue v' := by
  rw [unitValue, unitValue]
  exact RingModule.map_eqToHom_app_app (pointHomology_eq Y) _ (unitElement_map E)

end Unit

section Values

variable (K : StableHomotopy (isStableCategory_qcoh Y)) {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- **The value of a section** at a dg point. -/
def sectionValue (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (unitObject Y ⟶ K) →+ (sheafValue K v).module :=
  (hasUnit_unitValue v).mapValue K

/-- **The value of a function** at a dg point, in the ring of the value of a sheaf. -/
def functionValue (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    End (unitObject Y) →+* (sheafValue K v).ring :=
  (hasUnit_unitValue v).endValue K

/-- **The values of sections are linear** over the functions. -/
theorem sectionValue_comp (a : End (unitObject Y)) (x : unitObject Y ⟶ K) :
    sectionValue K v (a ≫ x) = functionValue K v a • sectionValue K v x :=
  (hasUnit_unitValue v).mapValue_comp a x

/-- **Maps of sheaves take the value of a section to that of its image.** -/
theorem sheafValues_map_sectionValue {K' : StableHomotopy (isStableCategory_qcoh Y)}
    (x : unitObject Y ⟶ K) (φ : K ⟶ K') :
    (((sheafValues Y).map φ).app (HomotopyCategory.mk v)).map (sectionValue K v x) =
      sectionValue K' v (x ≫ φ) :=
  (hasUnit_unitValue v).map_mapValue x φ

/-- **Maps of dg points take the value of a section to its value.** -/
theorem sheafValueMap_sectionValue (E : SSet.Edge v v') (x : unitObject Y ⟶ K) :
    (sheafValueMap K E).map (sectionValue K v x) = sectionValue K v' x :=
  (hasUnit_unitValue v).app_mapValue (hasUnit_unitValue v')
    ((sheafValues Y).flip.map (HomotopyCategory.homMk E.toTruncated))
    (sheafValues_map_unitValue E) x

/-- **Maps of dg points take the value of a function to its value.** -/
theorem sheafValueMap_functionValue (E : SSet.Edge v v') (a : End (unitObject Y)) :
    (sheafValueMap K E).ring.hom (functionValue K v a) = functionValue K v' a :=
  (hasUnit_unitValue v).app_endValue (hasUnit_unitValue v')
    ((sheafValues Y).flip.map (HomotopyCategory.homMk E.toTruncated))
    (sheafValues_map_unitValue E) a

/-- **At a strongly initial point** the sections are the elements of the value. -/
theorem bijective_sectionValue (hv : IsStronglyInitial v) :
    Function.Bijective (sectionValue K v) := by
  have h := RingModule.bijective_map_of_eq (pointHomology_eq Y) (bijective_map_unitElement hv K)
  rw [← unitValue] at h
  exact h

/-- **At a strongly initial point** the functions are the elements of the ring. -/
theorem bijective_functionValue (hv : IsStronglyInitial v) :
    Function.Bijective (functionValue K v) :=
  (hasUnit_unitValue v).bijective_endValue (bijective_sectionValue (unitObject Y) hv) K

end Values

section Pullback

variable {Y' : Prestack k} (g : Y' ⟶ Y) (K : StableHomotopy (isStableCategory_qcoh Y))
  (v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌)

/-- The values of pullbacks are the values at the image of the point. -/
theorem sheafValues_pullback :
    (sheafValues Y).flip.obj (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) v)) =
      hoPull g ⋙ (sheafValues Y').flip.obj (HomotopyCategory.mk v) := by
  rw [← pointHomology_eq, ← pointHomology_eq, pointHomology_pullback]

/-- The value of a pullback at a dg point. -/
theorem sheafValue_pullback :
    sheafValue ((hoPull g).obj K) v = sheafValue K ((dgPointsMap g).app (op ⦋0⦌) v) :=
  (Functor.congr_obj (sheafValues_pullback g v) K).symm

/-- The value of one at the image of a point. -/
theorem eqToHom_unitValue
    (e : ((sheafValues Y).flip.obj (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) v))).obj
        (unitObject Y) =
      ((sheafValues Y').flip.obj (HomotopyCategory.mk v)).obj (unitObject Y')) :
    (eqToHom e).map (unitValue ((dgPointsMap g).app (op ⦋0⦌) v)) = unitValue v := by
  rw [unitValue, unitValue]
  exact RingModule.eqToHom_map_app_app (pointHomology_eq Y) (pointHomology_eq Y')
    (unitElement_pullback g v) e

variable {K}

/-- The pullback of a function. -/
def pullFunction (a : End (unitObject Y)) : End (unitObject Y') :=
  pullSection g a ≫ eqToHom (hoPull_obj_unitObject g)

/-- **The value of the pullback of a section** is that of the section at the image of the point. -/
theorem sectionValue_pullSection (x : unitObject Y ⟶ K) :
    (eqToHom (sheafValue_pullback g K v)).map (sectionValue _ v (pullSection g x)) =
      sectionValue K _ x :=
  (hasUnit_unitValue _).eqToHom_mapValue (hasUnit_unitValue v) (sheafValues_pullback g v)
    (hoPull_obj_unitObject g) (eqToHom_unitValue g v) _ x

variable (K)

/-- **The value of the pullback of a function** is that of the function at the image of the
point. -/
theorem functionValue_pullFunction (a : End (unitObject Y)) :
    (eqToHom (sheafValue_pullback g K v)).ring.hom (functionValue _ v (pullFunction g a)) =
      functionValue K _ a :=
  (hasUnit_unitValue _).eqToHom_endValue (hasUnit_unitValue v) (sheafValues_pullback g v)
    (hoPull_obj_unitObject g) (eqToHom_unitValue g v) _ a

end Pullback

end SatakeTheory.CoarseFunctor

end
