import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.HomotopicClasses

/-!
# Scalars and linearity of classes over the point

Classes over the point are maps of the unit to an object pulled back from the point.  Pullback of
classes is linear, it commutes with the scalars that are endomorphisms of the unit of the point,
and the pullbacks of the shifts of the unit are the shifts of the unit.

See more: Lurie, *Higher algebra*, 1.1.2.

## Main definitions and results

* `LanglandsSpectral.RK1.scalarEnd`: an endomorphism of the unit of the point on a prestack;
* `LanglandsSpectral.RK1.pointClassPullback_add`, `pointClassPullback_zero`: linearity;
* `LanglandsSpectral.RK1.pointClassPullback_scalarEnd_comp`: scalars;
* `LanglandsSpectral.RK1.nonempty_iso_hoPullback_shift`: shifts of the unit.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- Sheaves form a quasicategory. -/
theorem quasicategory_hoSheaves (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) :=
  (isStableCategory_qcoh Z).quasicategory

attribute [local instance] quasicategory_hoSheaves

/-- Sheaves are additive. -/
@[reducible] def preadditive_hoSheaves (Z : Prestack k) :
    Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
  hoPreadditive (isStableCategory_qcoh Z)

/-- Sheaves are shifted by suspensions. -/
@[reducible] def hasShift_hoSheaves (Z : Prestack k) :
    HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ :=
  suspensionHasShift (isStableCategory_qcoh Z)

attribute [local instance] preadditive_hoSheaves hasShift_hoSheaves

/-- The homotopy category of sheaves has a zero object. -/
theorem hasZeroObject_hoSheaves (Z : Prestack k) :
    HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
  hasZeroObject_hoFunctor (isStableCategory_qcoh Z).exists_zero

/-- The shifts of the homotopy category of sheaves are additive. -/
theorem additive_shift_hoSheaves (Z : Prestack k) (n : ℤ) :
    (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive :=
  additive_shiftFunctor_hoFunctor (isStableCategory_qcoh Z) n

attribute [local instance] hasZeroObject_hoSheaves additive_shift_hoSheaves

/-- The triangles of cofibre sequences. -/
@[reducible] def pretriangulated_hoSheaves (Z : Prestack k) :
    Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
  cofiberPretriangulated (isStableCategory_qcoh Z) (suspensionShiftIso (isStableCategory_qcoh Z))

attribute [local instance] pretriangulated_hoSheaves

variable {W V : Prestack k} {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

/-- Pullback of sheaves is exact on homotopy categories. -/
theorem exists_isTriangulated_hoPullback (f : W ⟶ V) :
    ∃ h : (hoPullback f).CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (hoPullback f) h _ _ _ _ _ _ _ _ :=
  exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh V : SSet.{u + 1})) (D := (QCoh W : SSet.{u + 1})) (F := underlyingPullback f)
    (preservesSmallColimits_underlyingPullback_field f) (isStableCategory_qcoh W).exists_zero
    (suspensionShiftIso (isStableCategory_qcoh V)) (suspensionShiftIso (isStableCategory_qcoh W))
    (isStableCategory_qcoh V).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh V) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl

/-- Pullback of sheaves is additive on homotopy categories. -/
theorem additive_hoPullback (f : W ⟶ V) : (hoPullback f).Additive := by
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback f
  infer_instance

/-- The shifts of the unit pull back to the shifts of the unit. -/
theorem nonempty_iso_hoPullback_shift (f : W ⟶ V) (n : ℤ) :
    Nonempty ((hoPullback f).obj ((unitSheaf V)⟦n⟧) ≅ (unitSheaf W)⟦n⟧) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback f
  exact ⟨((hoPullback f).commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (eqToIso (hoPullback_obj_unitSheaf f))⟩

/-- Pullback of classes is additive. -/
theorem pointClassPullback_add (f : W ⟶ V) (a b : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) :
    pointClassPullback f (a + b) = pointClassPullback f a + pointClassPullback f b := by
  have := additive_hoPullback f
  simp [pointClassPullback, pullClass, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- Pullback of classes keeps zero. -/
theorem pointClassPullback_zero (f : W ⟶ V) :
    pointClassPullback (L := L) f 0 = 0 := by
  have := additive_hoPullback f
  simp [pointClassPullback, pullClass]

/-- Pullback of classes keeps differences. -/
theorem pointClassPullback_sub (f : W ⟶ V) (a b : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) :
    pointClassPullback f (a - b) = pointClassPullback f a - pointClassPullback f b := by
  rw [eq_sub_iff_add_eq, ← pointClassPullback_add, sub_add_cancel]

/-- An endomorphism of the unit of the point, on a prestack. -/
def scalarEnd (V : Prestack k) (v : unitSheaf (Prestack.point k) ⟶ unitSheaf (Prestack.point k)) :
    unitSheaf V ⟶ unitSheaf V :=
  eqToHom (hoPullback_obj_unitSheaf (toPoint V)).symm ≫ (hoPullback (toPoint V)).map v ≫
    eqToHom (hoPullback_obj_unitSheaf (toPoint V))

/-- Scalars are additive. -/
theorem scalarEnd_sub (v w : unitSheaf (Prestack.point k) ⟶ unitSheaf (Prestack.point k)) :
    scalarEnd V (v - w) = scalarEnd V v - scalarEnd V w := by
  have := additive_hoPullback (toPoint V)
  simp [scalarEnd, Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]

/-- Scalars are preserved by pullback. -/
theorem map_scalarEnd (f : W ⟶ V) (v : unitSheaf (Prestack.point k) ⟶ unitSheaf (Prestack.point k))
    :
    eqToHom (hoPullback_obj_unitSheaf f).symm ≫ (hoPullback f).map (scalarEnd V v) ≫
      eqToHom (hoPullback_obj_unitSheaf f) = scalarEnd W v := by
  simp only [scalarEnd, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact (map_congr_eqToHom ((hoPullback_comp f (toPoint V)).symm.trans
    (congrArg hoPullback (toPoint_ext (f ≫ toPoint V) (toPoint W)))) v _ _).trans rfl

/-- **Pullback commutes with scalars.** -/
theorem pointClassPullback_scalarEnd_comp (f : W ⟶ V)
    (v : unitSheaf (Prestack.point k) ⟶ unitSheaf (Prestack.point k))
    (e : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) :
    pointClassPullback f (scalarEnd V v ≫ e) = scalarEnd W v ≫ pointClassPullback f e := by
  rw [← map_scalarEnd f v]
  simp [pointClassPullback, pullClass]

/-- The unit as a class of degree zero. -/
abbrev unitClass (V : Prestack k) :
    unitSheaf V ⟶ (hoPullback (toPoint V)).obj (unitSheaf (Prestack.point k)) :=
  eqToHom (hoPullback_obj_unitSheaf (toPoint V)).symm

/-- The unit class pulls back to the unit class. -/
theorem pointClassPullback_unitClass (f : W ⟶ V) :
    pointClassPullback f (unitClass V) = unitClass W := by
  simp [pointClassPullback, pullClass, eqToHom_map]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
