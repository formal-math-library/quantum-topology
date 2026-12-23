import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DerivedHeart
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Restriction of scalars of modules

Restriction of scalars along a map of semifree dg algebras carries the modules over the homology in
degree zero to the restricted modules.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_restrict_heart`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (f : R.1 ⟶ S.1)

/-- Extension of scalars. -/
abbrev extendScalars : StableHomotopy (isStableCategory_moduleCategory R) ⥤
    StableHomotopy (isStableCategory_moduleCategory S) :=
  StableHomotopy.map _ _ (moduleCategoryBaseChange f)

variable (R) in
/-- The shifts of the algebra as semifree modules. -/
theorem nonempty_shift_freeModule_iso (n : ℤ) :
    Nonempty ((freeModule R)⟦n⟧ ≅ (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
      StableHomotopy (isStableCategory_moduleCategory R))) :=
  let := suspensionHasShift (isStableCategory_moduleCategory R)
  nonempty_shift_int_iso (suspensionShiftIso (isStableCategory_moduleCategory R)) _ n

/-- Extension of scalars carries the shifts of the algebra to those of the algebra. -/
theorem nonempty_extendScalars_shift_iso (n : ℤ) :
    Nonempty ((extendScalars f).obj ((freeModule R)⟦n⟧) ≅ (freeModule S)⟦n⟧) := by
  obtain ⟨i⟩ := nonempty_shift_freeModule_iso R n
  obtain ⟨j⟩ := nonempty_shift_freeModule_iso S n
  exact ⟨(extendScalars f).mapIso i ≪≫ eqToIso ((congrArg hoObj
    (moduleCategoryBaseChange_moduleObject f _)).trans (congrArg (fun M => hoObj (moduleObject S M))
      (SemifreeModule.baseChange_shift_unit f.hom n))) ≪≫ j.symm⟩

/-- The scalars of the derived category. -/
theorem smul_id_eq_scalarEnd (r : zeroHomology R.1)
    (X : StableHomotopy (isStableCategory_moduleCategory R)) : r • 𝟙 X = scalarEnd r X :=
  Category.comp_id (scalarEnd r X)

/-- Extension of scalars is linear. -/
theorem extendScalars_smul_id (r : zeroHomology R.1)
    (X : StableHomotopy (isStableCategory_moduleCategory R)) :
    (extendScalars f).map (r • 𝟙 X) = zeroHomologyMap f r • 𝟙 _ := by
  rw [smul_id_eq_scalarEnd, smul_id_eq_scalarEnd]
  exact map_baseChange_scalarEnd f r X

variable {f}

/-- Maps to a module are determined by the elements. -/
theorem hom_ext_heart {X : StableHomotopy (isStableCategory_moduleCategory R)}
    {V W : ModuleCat.{u} (zeroHomology R.1)} (i : X ≅ (heart R).obj V)
    {g h : X ⟶ (heart R).obj W} (hgh : ∀ a : freeModule R ⟶ X, a ≫ g = a ≫ h) : g = h := by
  obtain ⟨g', hg⟩ := (heart R).map_surjective (i.inv ≫ g)
  obtain ⟨h', hh⟩ := (heart R).map_surjective (i.inv ≫ h)
  refine (cancel_epi i.inv).1 (hg.symm.trans (Eq.trans (congrArg _ (ModuleCat.hom_ext
    (LinearMap.ext fun v => ?_))) hh))
  obtain ⟨a, rfl⟩ := (homHeartEquiv R V).surjective v
  refine (homHeartEquiv_comp_map g' a).symm.trans (Eq.trans (congrArg _ ?_)
    (homHeartEquiv_comp_map h' a))
  rw [hg, hh, ← Category.assoc, ← Category.assoc]
  exact hgh _

variable {H : StableHomotopy (isStableCategory_moduleCategory S) ⥤
  StableHomotopy (isStableCategory_moduleCategory R)} (adj : extendScalars f ⊣ H)

include adj

/-- **Restriction of scalars** carries modules to modules. -/
theorem nonempty_restrict_heart : Nonempty (heart S ⋙ H ≅
    ModuleCat.restrictScalars (zeroHomologyMap f).toRingHom ⋙ heart R) := by
  have : (extendScalars f).IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesBinaryBiproducts (extendScalars f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extendScalars f).Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨j⟩ := nonempty_extendScalars_shift_iso f 0
  let j' : (extendScalars f).obj (freeModule R) ≅ freeModule S :=
    (extendScalars f).mapIso ((shiftFunctorZero _ ℤ).symm.app _) ≪≫ j ≪≫
      (shiftFunctorZero _ ℤ).app _
  have h (W : ModuleCat.{u} (zeroHomology S.1)) : ∃ e : H.obj ((heart S).obj W) ≅
      (heart R).obj ((ModuleCat.restrictScalars (zeroHomologyMap f).toRingHom).obj W),
        ∀ a : freeModule R ⟶ H.obj ((heart S).obj W), homHeartEquiv R _ (a ≫ e.hom) =
          homHeartEquiv S W (j'.inv ≫ (adj.homEquiv _ _).symm a) := by
    obtain ⟨V, ⟨i⟩⟩ := essImage_heart (X := H.obj ((heart S).obj W)) fun n hn g => by
      obtain ⟨j⟩ := nonempty_extendScalars_shift_iso f n
      refine (adj.homEquiv _ _).symm.injective ((cancel_epi j.inv).1 ?_)
      exact (hom_shift_heart_eq_zero hn W _).trans (hom_shift_heart_eq_zero hn W _).symm
    let L : V →ₗ[zeroHomology R.1]
        (ModuleCat.restrictScalars (zeroHomologyMap f).toRingHom).obj W :=
      { toFun := fun v => homHeartEquiv S W (j'.inv ≫
          (adj.homEquiv (freeModule R) _).symm ((homHeartEquiv R V).symm v ≫ i.hom))
        map_add' := fun v w => by
          rw [map_add, Preadditive.add_comp, adj.homEquiv_counit, Functor.map_add,
            Preadditive.add_comp, Preadditive.comp_add, map_add, adj.homEquiv_counit,
            adj.homEquiv_counit]
          rfl
        map_smul' := fun r v => by
          rw [map_smul, ← Category.id_comp ((homHeartEquiv R V).symm v), ← Linear.smul_comp,
            Category.assoc, adj.homEquiv_naturality_left_symm, extendScalars_smul_id,
            Linear.smul_comp, Linear.comp_smul, map_smul, Category.id_comp, Category.id_comp]
          rfl }
    have hL : Function.Bijective L := (homHeartEquiv S W).bijective.comp
      (((isIso_iff_coyoneda_map_bijective _).1 (inferInstanceAs (IsIso j'.inv)) _).comp
        ((adj.homEquiv (freeModule R) _).symm.bijective.comp
          (((isIso_iff_yoneda_map_bijective _).1 (inferInstanceAs (IsIso i.hom)) _).comp
            (homHeartEquiv R V).symm.bijective)))
    refine ⟨i.symm ≪≫ (heart R).mapIso (LinearEquiv.ofBijective L hL).toModuleIso, fun a => ?_⟩
    refine (congrArg _ (Category.assoc _ _ _).symm).trans ((homHeartEquiv_comp_map _ _).trans ?_)
    change homHeartEquiv S W (j'.inv ≫ (adj.homEquiv (freeModule R) _).symm
      ((homHeartEquiv R V).symm (homHeartEquiv R V (a ≫ i.inv)) ≫ i.hom)) = _
    rw [LinearEquiv.symm_apply_apply, Category.assoc, i.inv_hom_id, Category.comp_id]
  choose e he using h
  refine ⟨NatIso.ofComponents e fun {W W'} g => hom_ext_heart (e W) fun a =>
    (homHeartEquiv R _).injective ?_⟩
  refine (congrArg _ (Category.assoc _ _ _).symm).trans ((he W' _).trans (Eq.trans ?_
    ((congrArg _ (Category.assoc _ _ _).symm).trans (homHeartEquiv_comp_map _ _)).symm))
  refine Eq.trans ?_ (congrArg g (he W a).symm)
  refine Eq.trans (congrArg _ ?_) (homHeartEquiv_comp_map g _)
  exact (congrArg _ (adj.homEquiv_naturality_right_symm a ((heart S).map g))).trans
    (Category.assoc _ _ _).symm

end SatakeTheory.MainEquivalence
