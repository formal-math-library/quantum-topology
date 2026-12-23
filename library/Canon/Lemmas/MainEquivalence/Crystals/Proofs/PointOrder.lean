import Canon.Lemmas.MainEquivalence.Crystals.Proofs.FiniteOrder
import Canon.Lemmas.MainEquivalence.Crystals.TrivialModules

/-!
# Crystals of finite order at a point

An invertible crystal of finite order on a point over the ground field is trivial.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.eq_one_of_pow_eq_one_point`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] DerivedGeometry.SmoothCrystals.functionsModule

/-- Objects that a functor does not distinguish from those of a twist. -/
private theorem nonempty_iso_of_twist {C D : Type*} [Category* C] [Category* D] {T : C ⥤ D}
    {W S : C ⥤ C} {R : D ⥤ D} (e : W ⋙ T ≅ T ⋙ R) (r : R ≅ 𝟭 D) {X O : C} (i : X ≅ W.obj O)
    (s : S ≅ 𝟭 C) {Y : D} (j : T.obj (S.obj O) ≅ Y) : Nonempty (T.obj X ≅ Y) :=
  ⟨T.mapIso i ≪≫ e.app O ≪≫ r.app _ ≪≫ T.mapIso (s.app O).symm ≪≫ j⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k k)))} {m : ℕ} (hm : m ≠ 0)
  (hc : c ^ m = 1)

include hm hc

/-- A crystal of finite order on a point is the module of functions. -/
private theorem sheafClass_eq_functions : c = sheafClass ((moduleCrystal k k).obj
    ((DerivedCategory.singleFunctor _ 0).obj (functionsAsOperatorModule k k))).as.as := by
  obtain ⟨i, L, hL, hLc⟩ := exists_finite_sheafClass_eq (IsUnit.of_pow_eq_one hc hm)
  obtain ⟨b, hb, _, σ, hσ, ⟨e⟩, -⟩ := exists_restrictScalars_iso_of_pow_eq_one (⊥ : Ideal k) hm hc
  let B := Localization.Away b
  have hb₀ : b ≠ 0 := hb
  let u : k ≃ₐ[k] B := IsLocalization.atUnit k B b (isUnit_iff_ne_zero.2 hb₀)
  have hu (t : k) : u t = t • 1 := (u.commutes t).trans (Algebra.algebraMap_eq_smul_one t)
  have hD (D : differentialOperators k B) : D = mulOperator (D.1 1) :=
    Subtype.ext (LinearMap.ext fun x => by
      obtain ⟨t, rfl⟩ := u.surjective x
      rw [hu, map_smul, mulOperator_apply, mul_smul_comm, mul_one])
  obtain rfl : σ = RingHom.id _ := RingHom.ext fun D => by
    rw [hD D, hσ]
    rfl
  let T : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k k)))) ⥤
    ModuleCat.{u} (differentialOperators k B) := moduleAlong (IsScalarTower.toAlgHom k k B)
  let O : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k k)))) :=
    unitObject _
  let K := (DerivedCategory.singleFunctor (ModuleCat (differentialOperators k k)) i).obj L
  have : Algebra.FormallyUnramified k B := .of_isLocalization (.powers b)
  let cB : CoordinateSystem k B (Fin 0) := ⟨Fin.elim0, Module.Basis.empty _, fun i => i.elim0⟩
  have e₆ : Nonempty (T.obj ((moduleCrystal k k).obj K) ≅ functionsAsOperatorModule k B) := by
    obtain ⟨e₁⟩ := nonempty_affineModule_unitObject_iso cB rfl
    let X := (hoTensor c).obj (unitObject ((deRhamSpec k).obj (op (CommAlgCat.of k k))))
    have h' : sheafClass X.as.as = c :=
      (sheafClass_hoTensor c _).trans
        ((congrArg (· * c) (sheafClass_structureSheaf _)).trans (one_mul c))
    obtain ⟨e₂⟩ := sheafClass_eq_iff.1 (hLc.trans h'.symm)
    obtain ⟨e₅⟩ := nonempty_moduleAlong_unitObject_shift_iso (IsScalarTower.toAlgHom k k B) 0
    let S : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k k)))) ⥤
      StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k k)))) :=
        shiftFunctor _ (0 : ℤ)
    let s : S ≅ 𝟭 _ := shiftFunctorZero _ ℤ
    exact nonempty_iso_of_twist e (ModuleCat.restrictScalarsId _) e₂ s (e₅ ≪≫ e₁)
  obtain ⟨e₁⟩ := e₆
  obtain ⟨e₃⟩ := nonempty_inverseImage_iso_moduleAlong k k B
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) 0
  have e₄ : (inverseImage k k B).obj (H.obj K) ≅ functionsAsOperatorModule k B :=
    (inverseImage k k B).mapIso (H.mapIso ((moduleCrystal k k).asEquivalence.unitIso.app K)) ≪≫
      e₃.app _ ≪≫ e₁
  have : Nontrivial B := u.symm.toRingEquiv.nontrivial
  obtain rfl : i = 0 := by
    by_contra hi
    have hz : IsZero (H.obj K) := by
      obtain h | h := lt_or_gt_of_ne hi
      · exact DerivedCategory.isZero_of_isLE K i 0 h
      · exact DerivedCategory.isZero_of_isGE K i 0 h
    exact not_subsingleton B
      (ModuleCat.subsingleton_of_isZero (((inverseImage k k B).map_isZero hz).of_iso e₄.symm))
  obtain ⟨e⟩ := Spencer.nonempty_functions_iso_of_away hb₀ (L := L)
    ((inverseImage k k B).mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app L).symm ≪≫ e₄)
  exact hLc.symm.trans (sheafClass_eq_iff.2
    ⟨(moduleCrystal k k).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e.symm)⟩)

/-- **An invertible crystal of finite order on a point** is trivial. -/
theorem eq_one_of_pow_eq_one_point : c = 1 :=
  (sheafClass_eq_functions hm hc).trans
    (sheafClass_eq_functions (m := 1) one_ne_zero (one_pow 1)).symm

end SatakeTheory.CoarseFunctor.Joint

end
