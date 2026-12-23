import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Functors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.ShiftExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ScalarExtensionEquivalence

/-!
# The extension of a functor to extensions of scalars

A linear functor gives a functor between the idempotent completions of the extensions of scalars. It
is triangulated if the functor is, and an equivalence if the functor is.

## Main definition

* `WebsterWilliamson.ScalarExtension.mapKaroubi R A T`: the extension of the functor `T`.
-/

open CategoryTheory Limits Idempotents Pretriangulated

noncomputable section

namespace WebsterWilliamson.ScalarExtension

variable {R A C D : Type*} [CommRing R]

section

variable [CommRing A] [Algebra R A] [Category* C] [Preadditive C] [Linear R C] [Category* D]
  [Preadditive D]

/-- Every object of the idempotent completion is a direct summand of an object of the original
category. -/
theorem exists_retract (Y : Karoubi (ScalarExtension R A C)) :
    ∃ X : C, Nonempty (Retract Y ((of R A C ⋙ toKaroubi _).obj X)) :=
  ⟨Y.X.obj, ⟨Y.retract⟩⟩

theorem karoubiNatIso_hom_app [Linear A D] {F G : Karoubi (ScalarExtension R A C) ⥤ D} [F.Additive]
    [F.Linear A] [G.Additive] [G.Linear A]
    (e : (of R A C ⋙ toKaroubi _) ⋙ F ≅ (of R A C ⋙ toKaroubi _) ⋙ G) (X : C) :
    (karoubiNatIso e).hom.app ((of R A C ⋙ toKaroubi _).obj X) = e.hom.app X :=
  congr(($((whiskeringLeftObjToKaroubiFullyFaithful (D := D)).map_preimage
    (natIso (F := toKaroubi _ ⋙ F) (G := toKaroubi _ ⋙ G) e).hom)).app X)

variable [Linear R D] (T : C ⥤ D) [T.Additive] [T.Linear R]

variable (R A) in
/-- The extension of a linear functor to the idempotent completions of extensions of scalars. -/
def mapKaroubi : Karoubi (ScalarExtension R A C) ⥤ Karoubi (ScalarExtension R A D) :=
  (functorExtension₂ _ _).obj (map R A T)

section

variable [T.Full] [T.Faithful]

theorem bijective_map_map (X Y : ScalarExtension R A C) :
    Function.Bijective ((map R A T).map : (X ⟶ Y) → _) :=
  ((LinearEquiv.ofBijective (T.mapLinearMap R : (X.obj ⟶ Y.obj) →ₗ[R] _)
    ⟨T.map_injective, T.map_surjective⟩).lTensor A).bijective

instance : (map R A T).Faithful := ⟨(bijective_map_map T _ _).1.eq_iff.1⟩

instance : (map R A T).Full := ⟨(bijective_map_map T _ _).2⟩

instance : (mapKaroubi R A T).Faithful :=
  inferInstanceAs ((functorExtension₂ _ _).obj _).Faithful

instance : (mapKaroubi R A T).Full :=
  inferInstanceAs ((functorExtension₂ _ _).obj _).Full

end

instance [T.IsEquivalence] : (mapKaroubi R A T).IsEquivalence :=
  isEquivalence_functorExtension₂ _ fun Y ↦
    ⟨T.objPreimage Y.obj, ⟨.ofIso ((of R A D).mapIso (T.objObjPreimageIso Y.obj).symm)⟩⟩

instance : (mapKaroubi R A T).Additive where
  map_add := Karoubi.hom_ext _ _ (map R A T).map_add

instance : (mapKaroubi R A T).Linear A where
  map_smul f a := Karoubi.hom_ext _ _ ((map R A T).map_smul a f.f)

variable (A) in
/-- The extension of a functor agrees with the functor on the original category. -/
def ofKaroubiIso :
    (of R A C ⋙ toKaroubi _) ⋙ mapKaroubi R A T ≅ T ⋙ of R A D ⋙ toKaroubi _ :=
  Functor.isoWhiskerLeft (of R A C)
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app (map R A T)) ≪≫
      Functor.isoWhiskerRight (Iso.refl (T ⋙ of R A D)) (toKaroubi _)

section Shift

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear R] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear R] [T.CommShift ℤ]

/-- The extension of a functor that commutes with the shift, on objects of the original category. -/
def ofKaroubiShiftIso (n : ℤ) : (of R A C ⋙ toKaroubi _) ⋙ shiftFunctor _ n ⋙ mapKaroubi R A T ≅
    (of R A C ⋙ toKaroubi _) ⋙ mapKaroubi R A T ⋙ shiftFunctor _ n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((of R A C ⋙ toKaroubi _).commShiftIso n).symm (mapKaroubi R A T) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (ofKaroubiIso A T) ≪≫
        (T ⋙ of R A D ⋙ toKaroubi _).commShiftIso n ≪≫
          Functor.isoWhiskerRight (ofKaroubiIso A T).symm _ ≪≫ Functor.associator _ _ _

theorem ofKaroubiShiftIso_hom_app (n : ℤ) (X : C) :
    (karoubiNatIso (ofKaroubiShiftIso (A := A) T n)).hom.app ((of R A C ⋙ toKaroubi _).obj X) =
      (mapKaroubi R A T).map (((of R A C ⋙ toKaroubi _).commShiftIso n).inv.app X) ≫
        (ofKaroubiIso A T).hom.app (X⟦n⟧) ≫
          ((T ⋙ of R A D ⋙ toKaroubi _).commShiftIso n).hom.app X ≫
            (shiftFunctor _ n).map ((ofKaroubiIso A T).inv.app X) := by
  refine (karoubiNatIso_hom_app (ofKaroubiShiftIso T n) X).trans ?_
  simp [ofKaroubiShiftIso]

instance : (mapKaroubi R A T).CommShift ℤ :=
  commShiftOfRetract exists_retract (ofKaroubiIso A T)
    (fun n ↦ karoubiNatIso (ofKaroubiShiftIso T n)) (ofKaroubiShiftIso_hom_app T)

instance : NatTrans.CommShift (ofKaroubiIso (R := R) A T).hom ℤ :=
  commShift_of_retract exists_retract (ofKaroubiIso A T)
    (fun n ↦ karoubiNatIso (ofKaroubiShiftIso T n)) (ofKaroubiShiftIso_hom_app T)

end Shift

end

variable [Field A] [CharZero A] [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A]
  [Category* C] [Preadditive C] [Linear R C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear R] [Pretriangulated C]
  [Category* D] [Preadditive D] [Linear R D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear R] [Pretriangulated D]

/-- A functor between idempotent completions of extensions of scalars is triangulated, if its
restriction to the original category is. -/
theorem isTriangulated_of_comp
    (H : Karoubi (ScalarExtension R A C) ⥤ Karoubi (ScalarExtension R A D)) [H.CommShift ℤ]
    [((of R A C ⋙ toKaroubi _) ⋙ H).IsTriangulated] : H.IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨U, hU, ⟨r⟩⟩ := hT
    obtain ⟨V, hV, ⟨s⟩⟩ := ((of R A C ⋙ toKaroubi _) ⋙ H).map_distinguished U hU
    exact ⟨V, hV, ⟨(r.map H.mapTriangle).trans
      ((Retract.ofIso ((Functor.mapTriangleCompIso _ H).symm.app U)).trans s)⟩⟩

variable (T : C ⥤ D) [T.Linear R] [T.CommShift ℤ] [T.IsTriangulated]

instance : (mapKaroubi R A T).IsTriangulated :=
  have : ((of R A C ⋙ toKaroubi _) ⋙ mapKaroubi R A T).IsTriangulated :=
    Functor.isTriangulated_of_iso (ofKaroubiIso A T).symm
  isTriangulated_of_comp _

end WebsterWilliamson.ScalarExtension
