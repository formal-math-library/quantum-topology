import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Data.ZMod.Basic

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal TensorProduct
open scoped CategoryTheory.Bicategory

namespace Canon.Models.ExtendScalarsMonoidal

open ChangeOfRings

/-- `1 ⊗ 0 = 0` in `S ⊗_R M`. -/
theorem one_tmul_zero {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} R) : ((1 : S) ⊗ₜ[R,f] (0 : M) : (ModuleCat.extendScalars f).obj M) = 0 :=
  TensorProduct.tmul_zero _ _

/-- `1 ⊗ (a + b) = 1 ⊗ a + 1 ⊗ b` in `S ⊗_R M`. -/
theorem one_tmul_add {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} R) (a b : M) :
    ((1 : S) ⊗ₜ[R,f] (a + b) : (ModuleCat.extendScalars f).obj M) =
      (1 : S) ⊗ₜ[R,f] a + (1 : S) ⊗ₜ[R,f] b :=
  TensorProduct.tmul_add _ _ _

/-- Two maps out of `S ⊗_R (M ⊗_R N)` agree if they agree on the elements `1 ⊗ (m ⊗ n)`. -/
theorem hom_ext_tensor {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    {M N : ModuleCat.{u} R} {P : ModuleCat.{u} S}
    {α β : (ModuleCat.extendScalars f).obj (M ⊗ N) ⟶ P}
    (h : ∀ (m : M) (n : N), α ((1 : S) ⊗ₜ[R,f] (m ⊗ₜ[R] n : (M ⊗ N : ModuleCat R))) =
      β ((1 : S) ⊗ₜ[R,f] (m ⊗ₜ[R] n : (M ⊗ N : ModuleCat R)))) : α = β := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero =>
    change α ((1 : S) ⊗ₜ[R,f] (0 : (M ⊗ N : ModuleCat R))) =
      β ((1 : S) ⊗ₜ[R,f] (0 : (M ⊗ N : ModuleCat R)))
    rw [one_tmul_zero]
    exact α.hom.map_zero.trans β.hom.map_zero.symm
  | add a b ha hb =>
    change α ((1 : S) ⊗ₜ[R,f] (a + b : (M ⊗ N : ModuleCat R))) =
      β ((1 : S) ⊗ₜ[R,f] (a + b : (M ⊗ N : ModuleCat R)))
    erw [one_tmul_add f (M ⊗ N) a b]
    exact (α.hom.map_add _ _).trans ((congrArg₂ (· + ·) ha hb).trans (β.hom.map_add _ _).symm)
  | tmul m n => exact h m n

/-- `R ⊗_R (M ⊗_R N) ≅ M ⊗_R N` is `δ` followed by the unit isomorphisms of `M` and `N`. -/
theorem extendScalarsId_δ (R : Type u) [CommRing R] (X Y : ModuleCat.{u} R) :
    (ModuleCat.extendScalarsId R).hom.app (X ⊗ Y) =
      δ (ModuleCat.extendScalars (RingHom.id R)) X Y ≫
        ((ModuleCat.extendScalarsId R).hom.app X ⊗ₘ (ModuleCat.extendScalarsId R).hom.app Y) := by
  apply hom_ext_tensor
  intro x y
  erw [ModuleCat.extendScalarsId_hom_app_one_tmul, ModuleCat.comp_apply,
      ModuleCat.extendScalars_δ_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.extendScalarsId_hom_app_one_tmul, ModuleCat.extendScalarsId_hom_app_one_tmul]

/-- The composition isomorphism `T ⊗_S (S ⊗_R -) ≅ T ⊗_R -` is compatible with `δ`. -/
theorem extendScalarsComp_δ {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃) (X Y : ModuleCat.{u} R₁) :
    δ (ModuleCat.extendScalars (g.comp f)) X Y ≫
        ((ModuleCat.extendScalarsComp f g).hom.app X ⊗ₘ
          (ModuleCat.extendScalarsComp f g).hom.app Y) =
      (ModuleCat.extendScalarsComp f g).hom.app (X ⊗ Y) ≫
        (ModuleCat.extendScalars g).map (δ (ModuleCat.extendScalars f) X Y) ≫
          δ (ModuleCat.extendScalars g) _ _ := by
  apply hom_ext_tensor
  intro x y
  erw [ModuleCat.comp_apply, ModuleCat.extendScalars_δ_tmul,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.extendScalarsComp_hom_app_one_tmul]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul f g Y y]
  erw [ModuleCat.comp_apply]
  erw [ModuleCat.comp_apply]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul f g (X ⊗ Y)]
  erw [ModuleCat.ExtendScalars.map_tmul]
  rfl

/-- The composition isomorphism `T ⊗_S (S ⊗_R -) ≅ T ⊗_R -` is compatible with `η`. -/
theorem extendScalarsComp_η {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃) :
    η (ModuleCat.extendScalars (g.comp f)) =
      (ModuleCat.extendScalarsComp f g).hom.app (𝟙_ _) ≫
        (ModuleCat.extendScalars g).map (η (ModuleCat.extendScalars f)) ≫
          η (ModuleCat.extendScalars g) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro (m : R₁)
  erw [ModuleCat.comp_apply]
  erw [ModuleCat.comp_apply]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul f g (𝟙_ _)]
  erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalars_η, ModuleCat.extendScalars_η,
    ModuleCat.extendScalars_η]
  erw [AlgebraTensorModule.rid_tmul, AlgebraTensorModule.rid_tmul, AlgebraTensorModule.rid_tmul]
  simp only [RingHom.smul_toAlgebra, mul_one, RingHom.comp_apply]

/-- `QCoh(Spec R) = R-Mod` with the pullbacks `extendScalars` along ring maps. -/
noncomputable abbrev qcohAff : LocallyDiscrete CommRingCat.{u} ⥤ᵖ Cat.{u, u + 1} :=
  CommRingCat.moduleCatExtendScalarsPseudofunctor.{u}

/-- The tensor product `⊗_R` on `QCoh(Spec R) = R-Mod`. -/
noncomputable scoped instance qcohAffMonoidal (R : CommRingCat.{u}) :
    MonoidalCategory (qcohAff.obj ⟨R⟩) :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{u} R))

/-- The pullback `extendScalars f` is strong monoidal. -/
@[instance_reducible]
noncomputable def qcohAffMonoidalMap {R S : CommRingCat.{u}} (f : R ⟶ S) :
    (qcohAff.map f.toLoc).toFunctor.Monoidal :=
  inferInstanceAs ((ModuleCat.extendScalars.{u} f.hom).Monoidal)

/-- The unit isomorphism of the pseudofunctor at `𝟙 = R` is the unit comparison map. -/
theorem qcohAff_mapId_η (R : CommRingCat.{u}) :
    (qcohAff.mapId ⟨R⟩).hom.toNatTrans.app (𝟙_ _) =
      letI := qcohAffMonoidalMap (𝟙 R); η (qcohAff.map (𝟙 R).toLoc).toFunctor := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro (m : (R : Type u))
  rw [CommRingCat.moduleCatExtendScalarsPseudofunctor_mapId]
  erw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  erw [ModuleCat.extendScalars_η]
  exact ((AlgebraTensorModule.rid_tmul (R := (R : Type u)) (A := (R : Type u))
    m (1 : (R : Type u))).trans ((smul_eq_mul m 1).trans (mul_one m))).symm

/-- The clause `mapId_δ` at `qcohAff`. -/
theorem qcohAff_mapId_δ (R : CommRingCat.{u}) (X Y : qcohAff.obj ⟨R⟩) :
    (qcohAff.mapId ⟨R⟩).hom.toNatTrans.app (X ⊗ Y) =
      letI := qcohAffMonoidalMap (𝟙 R)
      δ (qcohAff.map (𝟙 R).toLoc).toFunctor X Y ≫
        ((qcohAff.mapId ⟨R⟩).hom.toNatTrans.app X ⊗ₘ
          (qcohAff.mapId ⟨R⟩).hom.toNatTrans.app Y) :=
  extendScalarsId_δ (R : Type u) X Y

/-- The clause `mapComp_η` at `qcohAff`. -/
theorem qcohAff_mapComp_η {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    letI := qcohAffMonoidalMap f; letI := qcohAffMonoidalMap g
    letI := qcohAffMonoidalMap (f ≫ g)
    η (qcohAff.map (f ≫ g).toLoc).toFunctor =
      (qcohAff.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (𝟙_ _) ≫
        (qcohAff.map g.toLoc).toFunctor.map (η (qcohAff.map f.toLoc).toFunctor) ≫
          η (qcohAff.map g.toLoc).toFunctor :=
  extendScalarsComp_η f.hom g.hom

/-- The clause `mapComp_δ` at `qcohAff`. -/
theorem qcohAff_mapComp_δ {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (X Y : qcohAff.obj ⟨R⟩) :
    letI := qcohAffMonoidalMap f; letI := qcohAffMonoidalMap g
    letI := qcohAffMonoidalMap (f ≫ g)
    δ (qcohAff.map (f ≫ g).toLoc).toFunctor X Y ≫
        ((qcohAff.mapComp f.toLoc g.toLoc).hom.toNatTrans.app X ⊗ₘ
          (qcohAff.mapComp f.toLoc g.toLoc).hom.toNatTrans.app Y) =
      (qcohAff.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (X ⊗ Y) ≫
        (qcohAff.map g.toLoc).toFunctor.map (δ (qcohAff.map f.toLoc).toFunctor X Y) ≫
          δ (qcohAff.map g.toLoc).toFunctor _ _ :=
  extendScalarsComp_δ f.hom g.hom X Y

/-- In `ℚ ⊗_ℤ ℤ/2` every generator `1 ⊗ m` vanishes. -/
theorem one_tmul_zmod_two (m : ZMod 2) :
    ((1 : ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] (m : ModuleCat.of ℤ (ZMod 2)) :
      (ModuleCat.extendScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℤ (ZMod 2))) = 0 := by
  have h2 : ((2 : ℤ) • m : ZMod 2) = 0 := by
    rw [zsmul_eq_mul]
    exact (mul_eq_zero_of_left (by decide) m)
  have e := ModuleCat.ExtendScalars.smul_tmul (f := Int.castRingHom ℚ)
    (M := ModuleCat.of ℤ (ZMod 2)) (1 / 2 : ℚ) (2 : ℚ) m
  rw [show (1 / 2 : ℚ) * 2 = 1 by norm_num] at e
  erw [← e]
  have e2 : ((2 : ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] (m : ModuleCat.of ℤ (ZMod 2)) :
      (ModuleCat.extendScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℤ (ZMod 2))) =
      (1 : ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] ((2 : ℤ) • m : ModuleCat.of ℤ (ZMod 2)) := by
    rw [← TensorProduct.smul_tmul]
    congr 1
    change (2 : ℚ) = (Int.castRingHom ℚ 2) • (1 : ℚ)
    simp
  erw [e2, h2]
  erw [TensorProduct.tmul_zero]
  exact smul_zero (M := ℚ)
    (A := ↑((ModuleCat.extendScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℤ (ZMod 2))))
    (1 / 2 : ℚ)

/-- The pullback of the nonzero `ℤ`-module `ℤ/2` along `ℤ → ℚ` is zero: `ℚ ⊗_ℤ ℤ/2 = 0`. -/
theorem extendScalars_zmod_two_subsingleton :
    Subsingleton ((ModuleCat.extendScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℤ (ZMod 2))) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | add a b ha hb =>
    rw [ha, hb]
    exact add_zero _
  | tmul q m =>
    have e := ModuleCat.ExtendScalars.smul_tmul (f := Int.castRingHom ℚ)
      (M := ModuleCat.of ℤ (ZMod 2)) q (1 : ℚ) m
    erw [mul_one] at e
    erw [← e, one_tmul_zmod_two]
    exact smul_zero (M := ℚ)
      (A := ↑((ModuleCat.extendScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℤ (ZMod 2)))) q

end Canon.Models.ExtendScalarsMonoidal
