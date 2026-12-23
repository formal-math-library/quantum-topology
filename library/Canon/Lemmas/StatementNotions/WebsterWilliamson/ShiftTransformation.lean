import Mathlib.CategoryTheory.Shift.ShiftSequence
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Transformations of functors with shift sequences

A transformation between two functors on a category with shifts gives transformations between all
their shifts, which are compatible with the maps that morphisms of nonzero degree induce.
-/

open CategoryTheory

namespace StatementNotions.WebsterWilliamson

variable {C A : Type*} [Category* C] [Category* A] [HasShift C ℤ] {F G : C ⥤ A}
  [F.ShiftSequence ℤ] [G.ShiftSequence ℤ]

theorem isoShift_hom_app_comp {n a a' : ℤ} (h : n + a = a') (X : C) :
    (F.isoShift a).hom.app (X⟦n⟧) ≫ (F.shiftIso n a a' h).hom.app X =
      F.map ((shiftFunctorAdd' C n a a' h).inv.app X) ≫ (F.isoShift a').hom.app X := by
  have h1 := F.shiftIso_hom_app_comp a n a' h 0 a a' (add_zero a) h X
  simp only [Functor.isoShift, Iso.trans_hom, NatTrans.comp_app, Category.assoc, h1]
  exact (((F.isoShiftZero ℤ).inv.naturality_assoc _ _).symm :)

/-- The transformation between shifts. -/
noncomputable def shiftTrans (θ : F ⟶ G) (a : ℤ) : F.shift a ⟶ G.shift a :=
  (F.isoShift a).inv ≫ Functor.whiskerLeft (shiftFunctor C a) θ ≫ (G.isoShift a).hom

instance (θ : F ⟶ G) [IsIso θ] (a : ℤ) : IsIso (shiftTrans θ a) := by
  unfold shiftTrans
  infer_instance

theorem shiftIso_comp_shiftTrans (θ : F ⟶ G) {n a a' : ℤ} (h : n + a = a') (X : C) :
    (F.shiftIso n a a' h).hom.app X ≫ (shiftTrans θ a').app X =
      (shiftTrans θ a).app (X⟦n⟧) ≫ (G.shiftIso n a a' h).hom.app X := by
  rw [← cancel_epi ((F.isoShift a).hom.app (X⟦n⟧)), ← Category.assoc, isoShift_hom_app_comp]
  simp only [shiftTrans, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
    isoShift_hom_app_comp, Iso.hom_inv_id_app_assoc]
  exact θ.naturality_assoc _ _

theorem shiftMap_comp_shiftTrans (θ : F ⟶ G) {X Y : C} {n : ℤ} (f : X ⟶ Y⟦n⟧) {a a' : ℤ}
    (h : n + a = a') : F.shiftMap f a a' h ≫ (shiftTrans θ a').app Y =
      (shiftTrans θ a).app X ≫ G.shiftMap f a a' h := by
  rw [Functor.shiftMap, Category.assoc, shiftIso_comp_shiftTrans, Functor.shiftMap]
  exact (shiftTrans θ a).naturality_assoc _ _

section Composite

variable {C D A : Type*} [Category* C] [Category* D] [Category* A] [HasShift C ℤ] [HasShift D ℤ]
  {I : C ⥤ D} [I.CommShift ℤ] (F : D ⥤ A) [F.ShiftSequence ℤ]

theorem isoShift_comp_hom_app (s : ℤ) (X : C) : ((I ⋙ F).isoShift s).hom.app X =
    F.map ((I.commShiftIso s).hom.app X) ≫ (F.isoShift s).hom.app (I.obj X) := by
  have h1 := (F.isoShiftZero ℤ).inv.naturality ((I.commShiftIso s).hom.app X)
  have h2 : ((I ⋙ F).isoShift s).hom.app X = (𝟙 _ ≫ (F.isoShiftZero ℤ).inv.app _) ≫
      (𝟙 _ ≫ (F.shift (0 : ℤ)).map ((I.commShiftIso s).hom.app X) ≫ 𝟙 _ ≫
        (F.shiftIso s 0 s (add_zero s)).hom.app _) := rfl
  rw [h2, Category.id_comp, Category.id_comp, Category.id_comp, ← Category.assoc, ← h1]
  exact Category.assoc _ _ _

end Composite

variable {Φ : C ⥤ C} [Φ.CommShift ℤ]

/-- The transformation from a shift of a functor to its composite with an endofunctor. -/
noncomputable def pullTrans (θ : F ⟶ Φ ⋙ F) (a : ℤ) : F.shift a ⟶ Φ ⋙ F.shift a :=
  shiftTrans θ a

instance (θ : F ⟶ Φ ⋙ F) [IsIso θ] (a : ℤ) : IsIso (pullTrans θ a) :=
  inferInstanceAs (IsIso (shiftTrans θ a))

/-- The shifts of a transformation that comes from one between the first functors of two
composites. -/
theorem pullTrans_whiskerRight {D : Type*} [Category* D] [HasShift D ℤ] {I : C ⥤ D} [I.CommShift ℤ]
    (H : D ⥤ A) [H.ShiftSequence ℤ] (η : I ⟶ Φ ⋙ I) [NatTrans.CommShift η ℤ] (a : ℤ) (X : C) :
    (pullTrans (F := I ⋙ H) (Functor.whiskerRight η H) a).app X = (H.shift a).map (η.app X) := by
  have h1 := congrArg (H.map · ≫ (H.isoShift a).hom.app (I.obj (Φ.obj X)))
    (NatTrans.shift_app_comm η a X)
  have h2 := (H.isoShift a).hom.naturality (η.app X)
  have aux {X₀ X₁ Y₀ Y₁ : A} (i : X₀ ≅ X₁) {t : X₀ ⟶ Y₀} {j : Y₀ ⟶ Y₁} {f : X₁ ⟶ Y₁}
      (h : t ≫ j = i.hom ≫ f) : i.inv ≫ t ≫ j = f := (Iso.inv_comp_eq i).2 h
  refine aux (((I ⋙ H).isoShift a).app X) ?_
  refine (congrArg (_ ≫ ·) ((isoShift_comp_hom_app (I ⋙ H) a X).trans
    (congrArg (_ ≫ ·) (isoShift_comp_hom_app H a (Φ.obj X))))).trans (Eq.trans ?_
      (congrArg (· ≫ _) (isoShift_comp_hom_app H a X)).symm)
  simp only [Functor.commShiftIso_comp_hom_app, Functor.map_comp, Category.assoc] at h1
  exact h1.symm.trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)

theorem shiftMap_comp_pullTrans (θ : F ⟶ Φ ⋙ F) {X Y : C} {n : ℤ} (f : ShiftedHom X Y n) {a a' : ℤ}
    (h : n + a = a') : F.shiftMap f a a' h ≫ (pullTrans θ a').app Y =
      (pullTrans θ a).app X ≫ F.shiftMap (f.map Φ) a a' h := by
  refine (shiftMap_comp_shiftTrans θ f h).trans (congrArg ((shiftTrans θ a).app X ≫ ·) ?_)
  have h1 : ((Φ ⋙ F).shiftIso n a a' h).hom.app Y =
      (F.shift a).map ((Φ.commShiftIso n).hom.app Y) ≫ (F.shiftIso n a a' h).hom.app (Φ.obj Y) :=
    (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  rw [Functor.shiftMap, Functor.shiftMap, h1, ShiftedHom.map, Functor.map_comp, Category.assoc]
  rfl

variable (θ : F ⟶ Φ ⋙ F)

/-- The operator on the values of a functor at an object `X` that a morphism from the image of `X`
to `X` defines. -/
noncomputable def pullOperator {X : C} (b : Φ.obj X ⟶ X) (a : ℤ) :
    (F.shift a).obj X ⟶ (F.shift a).obj X :=
  (pullTrans θ a).app X ≫ (F.shift a).map b

variable {θ}

theorem map_pullOperator {X Y : C} {b : Φ.obj X ⟶ X} {c : Φ.obj Y ⟶ Y} {f : X ⟶ Y}
    (h : Φ.map f ≫ c = b ≫ f) (a : ℤ) :
    (F.shift a).map f ≫ pullOperator θ c a = pullOperator θ b a ≫ (F.shift a).map f := by
  rw [pullOperator, pullOperator, Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp]
  exact (pullTrans θ a).naturality_assoc _ _

theorem shiftMap_pullOperator {X Y : C} {n : ℤ} {b : Φ.obj X ⟶ X} {c : Φ.obj Y ⟶ Y}
    {f : ShiftedHom X Y n} (h : f.map Φ ≫ c⟦n⟧' = b ≫ f) {a a' : ℤ} (ha : n + a = a') :
    F.shiftMap f a a' ha ≫ pullOperator θ c a' = pullOperator θ b a ≫ F.shiftMap f a a' ha := by
  rw [pullOperator, ← Category.assoc, shiftMap_comp_pullTrans, Category.assoc, ← F.shiftMap_comp,
    h, F.shiftMap_comp', pullOperator, Category.assoc]

/-- The morphism from the image of a shift of `E` to this shift. -/
noncomputable def shiftBack {E : C} (e : Φ.obj E ⟶ E) (s : ℤ) : Φ.obj (E⟦s⟧) ⟶ E⟦s⟧ :=
  (Φ.commShiftIso s).hom.app E ≫ e⟦s⟧'

/-- The operator that a morphism from the image of `E` to `E` defines, at the shifts of `E`. -/
theorem isoShift_comp_pullOperator (θ : F ⟶ Φ ⋙ F) {E : C} (e : Φ.obj E ⟶ E) (s : ℤ) :
    (F.isoShift s).hom.app E ≫ pullOperator θ e s =
      θ.app (E⟦s⟧) ≫ F.map (shiftBack e s) ≫ (F.isoShift s).hom.app E := by
  have aux {X Y X' Y' Z Z' : A} (i : X ≅ Y) (t : X ⟶ X') (c : X' ⟶ Y') (j : Y' ⟶ Z) (d : Z ⟶ Z')
      {m : Y' ⟶ X} {j' : X ⟶ Z'} (h : m ≫ j' = j ≫ d) :
      i.hom ≫ (i.inv ≫ t ≫ c ≫ j) ≫ d = t ≫ (c ≫ m) ≫ j' := by simp [h]
  rw [pullOperator, pullTrans, shiftTrans, NatTrans.comp_app, NatTrans.comp_app,
    isoShift_comp_hom_app, shiftBack, F.map_comp]
  exact aux ((F.isoShift s).app E) _ _ _ _ (F.isoShift_hom_naturality s e)

end StatementNotions.WebsterWilliamson
