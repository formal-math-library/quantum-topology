import Canon.Published3.PDG.DerivedShiftIso

/-!
# The grading shift of p-DG modules

The official grading shift is an action of the integers on the category of p-DG modules and on its
homotopy and derived categories. The proofs use its functors and its isomorphisms one by one.

## Main results

* `shiftFunctorZero_mod`, `shiftFunctorComp_mod`: p-DG modules.
* `shiftFunctor_homotopy`, `shiftFunctorComp_homotopy`: the homotopy category.
* `shiftFunctor_derived`, `shiftEquiv_derived`, `derivedShiftIso_eq`: the derived category.
-/

noncomputable section

open CategoryTheory
open Published3.PDG (gradingShift homotopyGradingShift derivedGradingShift)

namespace Published3.Links.GradingShift

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : _root_.PDG.Alg k p δ)

open _root_.PDG

attribute [local instance] gradingShift homotopyGradingShift derivedGradingShift

/-- The isomorphism of `M{0}` with `M` is that of the official action on p-DG modules. -/
theorem shiftFunctorZero_mod : shiftFunctorZero (Mod A) ℤ = Mod.shiftFunctorZeroIso A := rfl

/-- The isomorphism of `M{s}{t}` with `M{s + t}` is that of the official action on p-DG modules. -/
theorem shiftFunctorComp_mod (s t r : ℤ) (h : t + s = r) :
    (shiftFunctorAdd' (Mod A) s t r ((add_comm s t).trans h)).symm =
      Mod.shiftFunctorCompIso A s t r h := by
  obtain rfl : s + t = r := (add_comm s t).trans h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  rfl

/-- The shift on the homotopy category is that of the official action. -/
theorem shiftFunctor_homotopy (t : ℤ) :
    shiftFunctor (HomotopyCategory A) t = homotopyShift A t := rfl

/-- The isomorphism of two shifts with one on the homotopy category is that of the official
action. -/
theorem shiftFunctorComp_homotopy (s t r : ℤ) (h : t + s = r) :
    (shiftFunctorAdd' (HomotopyCategory A) s t r ((add_comm s t).trans h)).symm =
      homotopyShiftCompIso A s t r h := by
  obtain rfl : s + t = r := (add_comm s t).trans h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  ext X : 3
  obtain ⟨M⟩ := X
  refine (shiftFunctorAdd_inv_app_obj_of_induced (toHomotopy A) (homotopyShift A)
    (fun _ => Quotient.lift.isLift _ _ _) s t M).trans ?_
  exact (congrArg (· ≫ _) ((homotopyShift A t).map_id _)).trans
    ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)))

/-- The isomorphism of the shift by zero with the identity on the homotopy category is that of the
official action. -/
theorem shiftFunctorZero_homotopy :
    shiftFunctorZero (HomotopyCategory A) ℤ = homotopyShiftZeroIso A := by
  ext X : 3
  obtain ⟨M⟩ := X
  refine (shiftFunctorZero_hom_app_obj_of_induced (toHomotopy A) ℤ (homotopyShift A)
    (fun _ => Quotient.lift.isLift _ _ _) M).trans (Category.id_comp _)

/-- The shift on the derived category is that of the official action. -/
theorem shiftFunctor_derived (t : ℤ) :
    shiftFunctor (DerivedCategory A) t = derivedShift A t := rfl

instance : ((Functor.whiskeringLeft (HomotopyCategory A) (DerivedCategory A)
    (DerivedCategory A)).obj (derivedQ A)).Full :=
  Localization.full_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)

instance : ((Functor.whiskeringLeft (HomotopyCategory A) (DerivedCategory A)
    (DerivedCategory A)).obj (derivedQ A)).Faithful :=
  Localization.faithful_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)

/-- The isomorphism of the shift by zero with the identity on the derived category is that of the
official action. -/
theorem shiftFunctorZero_derived :
    shiftFunctorZero (DerivedCategory A) ℤ = derivedShiftZeroIso A := by
  have h (X : HomotopyCategory A) : (derivedShiftZeroIso A).hom.app ((derivedQ A).obj X) =
      (Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A 0 ⋙ derivedQ A)
        (derivedShift A 0)).hom.app X ≫ (derivedQ A).map ((homotopyShiftZeroIso A).hom.app X) := by
    rw [derivedShiftZeroIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    simp
  refine Iso.ext (Localization.natTrans_ext (derivedQ A) (quasiIso A) fun X => ?_)
  refine (shiftFunctorZero_hom_app_obj_of_induced (derivedQ A) ℤ (derivedShift A)
    (fun t => Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A t ⋙ derivedQ A)
      (derivedShift A t)) X).trans ?_
  rw [shiftFunctorZero_homotopy]
  exact (h X).symm

/-- The isomorphism of two shifts with one on the derived category is that of the official
action. -/
theorem shiftFunctorComp_derived (s t r : ℤ) (h : t + s = r) :
    (shiftFunctorAdd' (DerivedCategory A) s t r ((add_comm s t).trans h)).symm =
      derivedShiftCompIso A s t r h := by
  have hc (X : HomotopyCategory A) : (derivedShiftCompIso A s t r h).hom.app ((derivedQ A).obj X) =
      (derivedShift A t).map ((Localization.Lifting.iso (derivedQ A) (quasiIso A)
        (homotopyShift A s ⋙ derivedQ A) (derivedShift A s)).hom.app X) ≫
      (Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A t ⋙ derivedQ A)
        (derivedShift A t)).hom.app ((homotopyShift A s).obj X) ≫
      (derivedQ A).map ((homotopyShiftCompIso A s t r h).hom.app X) ≫
      (Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A r ⋙ derivedQ A)
        (derivedShift A r)).inv.app X := by
    rw [derivedShiftCompIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    simp
  obtain rfl : s + t = r := (add_comm s t).trans h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  refine Iso.ext (Localization.natTrans_ext (derivedQ A) (quasiIso A) fun X => ?_)
  refine (shiftFunctorAdd_inv_app_obj_of_induced (derivedQ A) (derivedShift A)
    (fun t => Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A t ⋙ derivedQ A)
      (derivedShift A t)) s t X).trans ?_
  have e := shiftFunctorComp_homotopy A s t (s + t) h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd] at e
  refine Eq.trans ?_ (hc X).symm
  rw [← e]
  rfl

/-- An equivalence of categories is determined by its two functors and its counit. -/
theorem equivalence_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    {η η' : 𝟭 C ≅ F ⋙ G} {ε ε' : G ⋙ F ≅ 𝟭 D} (hε : ε = ε') (h) (h') :
    Equivalence.mk' F G η ε h = Equivalence.mk' F G η' ε' h' := by
  subst hε
  have : F.IsEquivalence := (Equivalence.mk' F G η ε h).isEquivalence_functor
  obtain rfl : η = η' := by
    ext X
    refine F.map_injective ((cancel_mono (ε.hom.app (F.obj X))).1 ?_)
    exact (h X).trans (h' X).symm
  rfl

/-- **The shift as an equivalence** of the derived category is that of the official action. -/
theorem shiftEquiv_derived (t : ℤ) :
    shiftEquiv (DerivedCategory A) t = derivedShiftEquiv A t := by
  refine equivalence_eq ?_ _ _
  rw [shiftFunctorCompIsoId, shiftFunctorComp_derived, shiftFunctorZero_derived]

variable {A} in
/-- The isomorphism of the shifted image of a module with the image of the shifted module in the
derived category is the official one. -/
theorem derivedShiftIso_eq (M : Mod A) (t : ℤ) :
    Published3.PDG.derivedShiftIso M t = _root_.PDG.derivedShiftIso M t := rfl

end Published3.Links.GradingShift
