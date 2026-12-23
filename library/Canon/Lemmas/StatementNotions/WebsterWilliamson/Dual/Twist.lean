import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FamilyComp
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps

/-!
# Twists and sheaves of maps

The sheaf of the maps from the twist of a complex by a unit `u` to a complex is the twist of the
sheaf of the maps by the inverse of `u`.

## Main results

* `WebsterWilliamson.nonempty_unitTwist_sheafMaps_iso`
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ)

section

variable {X Y : Chart S F}

/-- The multiplication of a linear combination of maps by powers of a unit. -/
def scaleMaps : ((Y ⟶ X) →₀ R) ≃ₗ[R] ((Y ⟶ X) →₀ R) :=
  Finsupp.basisSingleOne.equiv (Finsupp.basisSingleOne.unitsSMul fun f ↦ u ^ f.power) (.refl _)

theorem scaleMaps_single (f : Y ⟶ X) :
    scaleMaps u (Finsupp.single f 1) = u ^ f.power • Finsupp.single f 1 := by
  have h := (Finsupp.basisSingleOne (R := R)).equiv_apply
    (b' := Finsupp.basisSingleOne.unitsSMul fun f : Y ⟶ X ↦ u ^ f.power) f (.refl _)
  rwa [Module.Basis.unitsSMul_apply, Finsupp.coe_basisSingleOne] at h

end

variable (X : Chart S F) (K : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R)

theorem units_smul_tmul_units_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] {c d e : Rˣ} (h : c * d = e) (a : M) (b : N) :
    (c • a) ⊗ₜ[R] (d • b) = e • (a ⊗ₜ[R] b) := by
  rw [← h]
  exact TensorProduct.smul_tmul_smul ..

/-- A twist does not change the tensor product with the linear combinations of the maps to `X`. -/
def twistTensorIso : (yoneda.obj X ⋙ ModuleCat.free R) ⊗ unitTwistPresheaf u K ≅
    (yoneda.obj X ⋙ ModuleCat.free R) ⊗ K :=
  NatIso.ofComponents (fun Y ↦ (LinearEquiv.rTensor (K.obj Y) (scaleMaps u⁻¹)).toModuleIso)
    fun {Y Z} g ↦ ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun f ↦
      LinearMap.ext_ring (LinearMap.ext fun k ↦ by
        refine (congrArg (LinearEquiv.rTensor (K.obj Z) (scaleMaps u⁻¹))
          (map_single_tmul (K := unitTwistPresheaf u K) f g.unop k)).trans ?_
        refine (congrArg (fun a : (Z.unop ⟶ X) →₀ R ↦ a ⊗ₜ[R] (u ^ g.unop.power • K.map g k))
          (scaleMaps_single u⁻¹ (g.unop ≫ f))).trans ?_
        refine Eq.trans ?_ (congrArg (fun a : (Y.unop ⟶ X) →₀ R ↦
          ((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K).map g (a ⊗ₜ[R] k)) (scaleMaps_single u⁻¹ f).symm)
        refine (units_smul_tmul_units_smul (e := u⁻¹ ^ f.power) ?_ _ _).trans ?_
        · rw [Chart.power_comp, zpow_add, inv_zpow, mul_right_comm, inv_mul_cancel, one_mul]
        · refine (congrArg (u⁻¹ ^ f.power • ·) (map_single_tmul (K := K) f g.unop k).symm).trans ?_
          exact (((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K).map g).hom.map_smul
            ((u⁻¹ ^ f.power : Rˣ) : R) ((Finsupp.single f 1 : (Y.unop ⟶ X) →₀ R) ⊗ₜ[R] k)|>.symm)))

theorem scaleMaps_mapDomain {X X' Y : Chart S F} (f : X ⟶ X') (a : (Y ⟶ X) →₀ R) :
    scaleMaps u (a.mapDomain (· ≫ f)) = u ^ f.power • (scaleMaps u a).mapDomain (· ≫ f) := by
  let m := Finsupp.lmapDomain R R (fun g : Y ⟶ X ↦ g ≫ f)
  refine LinearMap.congr_fun (f := (scaleMaps u).toLinearMap ∘ₗ m)
    (g := ((u ^ f.power : Rˣ) : R) • m ∘ₗ (scaleMaps u).toLinearMap)
      (Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_) a
  have h : m (Finsupp.single g 1) = Finsupp.single (g ≫ f) 1 := Finsupp.mapDomain_single
  refine ((congrArg (scaleMaps u) h).trans (scaleMaps_single u (g ≫ f))).trans ?_
  refine Eq.trans ?_ (congrArg (((u ^ f.power : Rˣ) : R) • m ·) (scaleMaps_single u g).symm)
  rw [Chart.power_comp, add_comm, zpow_add, mul_smul, ← h]
  exact congrArg (u ^ f.power • ·) (m.map_smul ((u ^ g.power : Rˣ) : R) (Finsupp.single g 1)).symm

theorem whiskerRight_comp_twistTensorIso {X' : Chart S F} (f : X ⟶ X') :
    Functor.whiskerRight (yoneda.map f) (ModuleCat.free R) ▷ unitTwistPresheaf u K ≫
        (twistTensorIso u X' K).hom =
      (twistTensorIso u X K).hom ≫
        (u⁻¹ ^ f.power • Functor.whiskerRight (yoneda.map f) (ModuleCat.free R) ▷ K) := by
  refine NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_))
  exact (congrArg (fun a : (Y.unop ⟶ X') →₀ R ↦ a ⊗ₜ[R] b) (scaleMaps_mapDomain u⁻¹ f a)).trans
    (TensorProduct.smul_tmul' ..).symm

/-- A twist does not change the restriction of a sheaf to a chart, extended by zero. -/
def twistRestrictionIso : unitTwist S F u ⋙ (extendedRestriction (etaleTopology S F) R).obj X ≅
    (extendedRestriction (etaleTopology S F) R).obj X :=
  NatIso.ofComponents (fun K ↦ (presheafToSheaf _ _).mapIso (twistTensorIso u X K.obj))
    fun {K K'} φ ↦ by
      have : (yoneda.obj X ⋙ ModuleCat.free R) ◁ ((unitTwist S F u).map φ).hom ≫
          (twistTensorIso u X K'.obj).hom =
            (twistTensorIso u X K.obj).hom ≫ (yoneda.obj X ⋙ ModuleCat.free R) ◁ φ.hom :=
        NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))
      exact ((presheafToSheaf _ _).map_comp _ _).symm.trans ((congrArg (presheafToSheaf _ _).map
        this).trans ((presheafToSheaf _ _).map_comp _ _))

theorem whiskerLeft_comp_twistRestrictionIso {X' : Chart S F} (f : X ⟶ X') :
    Functor.whiskerLeft (unitTwist S F u) ((extendedRestriction (etaleTopology S F) R).map f) ≫
        (twistRestrictionIso u X').hom =
      (twistRestrictionIso u X).hom ≫
        (u⁻¹ ^ f.power • (extendedRestriction (etaleTopology S F) R).map f) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  refine ((presheafToSheaf _ _).map_comp _ _).symm.trans ((congrArg (presheafToSheaf _ _).map
    (whiskerRight_comp_twistTensorIso u X K.obj f)).trans
      (((presheafToSheaf _ _).map_comp _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact (presheafToSheaf (etaleTopology S F) (ModuleCat.{0} R)).map_smul ((u⁻¹ ^ f.power : Rˣ) : R)
    (Functor.whiskerRight (yoneda.map f) (ModuleCat.free R) ▷ K.obj)

variable (S F) in
/-- The twist of presheaves. -/
def presheafTwist : ((Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R) ⥤ (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj := unitTwistPresheaf u
  map φ :=
    { app := φ.app
      naturality _ _ f := (Linear.units_smul_comp ..).trans ((congrArg (u ^ f.unop.power • ·)
        (φ.naturality f)).trans (Linear.comp_units_smul ..).symm) }

theorem zpow_smul_comp_eq_iff {A : Type*} [Category* A] [Preadditive A] [Linear R A] {X Y Z W : A}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ W} {i : W ⟶ Z} (n : ℤ) :
    (u ^ n • f) ≫ g = h ≫ i ↔ f ≫ g = h ≫ (u⁻¹ ^ n • i) := by
  rw [Linear.units_smul_comp, Linear.comp_units_smul, inv_zpow, eq_inv_smul_iff]

/-- The twists by inverse units are adjoint. -/
def presheafTwistAdjunction : presheafTwist S F u ⊣ presheafTwist S F u⁻¹ :=
  .mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun φ := ⟨φ.app, fun _ _ f ↦ (zpow_smul_comp_eq_iff u f.unop.power).1 (φ.naturality f)⟩
          invFun φ := ⟨φ.app, fun _ _ f ↦ (zpow_smul_comp_eq_iff u f.unop.power).2 (φ.naturality f)⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- Sheafification commutes with twists. -/
def sheafifyTwistIso : presheafTwist S F u ⋙ presheafToSheaf (etaleTopology S F) _ ≅
    presheafToSheaf _ (ModuleCat.{0} R) ⋙ unitTwist S F u :=
  let adj := sheafificationAdjunction (etaleTopology S F) (ModuleCat.{0} R)
  ((presheafTwistAdjunction u).comp adj).leftAdjointUniq
    (adj.comp (unitTwistEquivalence S F u).toAdjunction)

section

variable {A : Type*} [Category* A] [Preadditive A] [Linear R A]

/-- The functor with the same values and with the additional factor `u` for the geometric Frobenius
automorphism. -/
def twistFamily (E : Chart S F ⥤ A) : Chart S F ⥤ A where
  obj := E.obj
  map f := u ^ f.power • E.map f
  map_id p := by rw [Chart.power_id, zpow_zero, one_smul, E.map_id]
  map_comp f g := by
    rw [E.map_comp, Chart.power_comp, zpow_add, mul_smul, Linear.units_smul_comp,
      Linear.comp_units_smul]

variable [LocallySmall.{0} A] (E : Chart S F ⥤ A ⥤ A) (L : A)

/-- The sheaves of the maps from the objects `E X K`, with an additional factor. -/
def mapsSheafTwistIso : (mapsSheaf (etaleTopology S F) R (twistFamily u E)).obj L ≅
    (mapsSheaf (etaleTopology S F) R E).obj L ⋙ unitTwist S F u :=
  Functor.isoWhiskerRight (NatIso.ofComponents fun K ↦ NatIso.ofComponents (fun X ↦ Iso.refl _)
    fun f ↦ (Category.comp_id _).trans ((mapsTo_map_smul R L ((u ^ f.unop.power : Rˣ) : R)
      ((E.map f.unop).app K.unop)).trans (Category.id_comp _).symm) :
    (mapsPresheaf R (twistFamily u E)).obj L ≅ (mapsPresheaf R E).obj L ⋙ presheafTwist S F u) _ ≪≫
      Functor.isoWhiskerLeft ((mapsPresheaf R E).obj L) (sheafifyTwistIso u)

end

section

variable {A : Type*} [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A]
  (E : Chart S F ⥤ A ⥤ A) [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)]

instance (X : Chart S F) : ((twistFamily u E).obj X).Additive := inferInstanceAs (E.obj X).Additive

instance (X : Chart S F) : PreservesFiniteLimits ((twistFamily u E).obj X) :=
  inferInstanceAs (PreservesFiniteLimits (E.obj X))

instance (X : Chart S F) : PreservesFiniteColimits ((twistFamily u E).obj X) :=
  inferInstanceAs (PreservesFiniteColimits (E.obj X))

/-- The additional factor, on complexes. -/
def derivedTwistFamilyIso : derivedFamily (twistFamily u E) ≅ twistFamily u (derivedFamily E) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
    ((mapDerivedPlus_smul ((u ^ f.power : Rˣ) : R) (E.map f)).trans (Category.id_comp _).symm)

end

/-- The sheaf of the maps from a twist of a complex. -/
theorem nonempty_unitTwist_sheafMaps_iso (L : Plus (WeilSheaf S F R)) :
    Nonempty ((unitTwist S F u).mapDerivedPlus.op ⋙ (sheafMaps _ R).obj L ≅
      (sheafMaps _ R).obj L ⋙ unitTwist S F u⁻¹) :=
  ⟨mapsSheafCompIso _ (derivedFamilyCompIso (E' := twistFamily u⁻¹ _) (twistRestrictionIso u)
    (whiskerLeft_comp_twistRestrictionIso u _) ≪≫ derivedTwistFamilyIso u⁻¹ _) L ≪≫
      mapsSheafTwistIso u⁻¹ _ L⟩

end WebsterWilliamson
