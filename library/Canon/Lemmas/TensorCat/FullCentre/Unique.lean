/-
Module categories with isomorphic full centres are equivalent.
-/
import Canon.Lemmas.TensorCat.FullCentre.Basic
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Uniqueness
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The full centre determines the module category

* `TensorCat.FullCentre.IsCounit.natTransfer`: an isomorphism of the full centres of two module
  categories gives a transfer between the natural transformations out of the actions.
* `TensorCat.FullCentre.IsCounit.isModuleEquivalent`: finite semisimple module categories over a
  multifusion category that have isomorphic full centres are equivalent (the injectivity in
  Davydov, Müger, Nikshych and Ostrik, Proposition 4.8, by transfers of transformations).
-/

universe w w' v u v₃ u₃ v₄ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace TensorCat.FullCentre

open DrinfeldCenter (forget)
open ModFunctor (toCenter)
open KongZheng (pullNat mulNat natApp natApp_ext natApp_pullNat unitNat natApp_unitNat IsActionEnd
  NatTransfer)
open CenterInduction (IsSplitSemisimple)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [ActionLinear k C N] [∀ X : C, PreservesFiniteColimits (actionLeft N X)]

/-- The restriction of the action of `L` along the zero morphism is zero. -/
theorem pullNat_zero {L : DrinfeldCenter C}
    (e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)) :
    pullNat (0 : 𝟙_ C ⟶ (forget C).obj L) (toNat e) = unitNat C 0 := by
  refine natApp_ext fun p => ?_
  have : (actionRight C p).Additive :=
    ⟨fun {_ _ f f'} => ActionLinear.add_actionHomLeft (k := k) f f' p⟩
  rw [natApp_pullNat, natApp_unitNat]
  change (actionRight C p).map 0 ≫ _ = _ ≫ (0 : (𝟭 M).obj p ⟶ (𝟭 M).obj p)
  rw [Functor.map_zero]
  exact zero_comp.trans comp_zero.symm

/-- The endomorphism of the identity given by a morphism from the unit of the centre to an
algebra acting on the module category. -/
def endOfHom {L : DrinfeldCenter C} (e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M))
    (g : 𝟙_ (DrinfeldCenter C) ⟶ L) : 𝟭 M ⟶ 𝟭 M :=
  ModuleEnd.natTrans ((centerUnitIso k (C := C) M).hom ≫
    centerMap k M (Z := 𝟙_ (Center C)) (Z' := toCenter L) g ≫ e)

/-- The endomorphisms `endOfHom` commute with the action. -/
theorem isActionEnd_endOfHom {L : DrinfeldCenter C}
    (e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)) (g : 𝟙_ (DrinfeldCenter C) ⟶ L) :
    IsActionEnd C (endOfHom e g) := fun c p =>
  (Category.id_comp _).symm.trans
    ((ModuleEnd.δₗ_natTrans ((centerUnitIso k (C := C) M).hom ≫
      centerMap k M (Z := 𝟙_ (Center C)) (Z' := toCenter L) g ≫ e) c p).trans
        (Category.comp_id _))

/-- Restriction along a morphism from the unit of the centre gives its endomorphism. -/
theorem pullNat_forget_map {L : DrinfeldCenter C}
    (e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)) (g : 𝟙_ (DrinfeldCenter C) ⟶ L) :
    pullNat ((forget C).map g) (toNat e) = unitNat C (endOfHom e g) := by
  refine natApp_ext fun p => ?_
  exact ((λₗ[C] p).hom_inv_id_assoc _).symm

namespace IsCounit

variable {L : DrinfeldCenter C} [MonObj L]
  {e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)} (he : IsCounit L e)

include he in
/-- Every endomorphism of the identity that commutes with the action comes from the centre. -/
theorem exists_eq_endOfHom (e₀ : 𝟭 M ⟶ 𝟭 M) (h₀ : IsActionEnd C e₀) :
    ∃ g : 𝟙_ (DrinfeldCenter C) ⟶ L, endOfHom e g = e₀ := by
  let f : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ _ := ⟨e₀, fun c p => by
    change 𝟙 _ ≫ c ⊴ₗ e₀.app p = e₀.app (c ⊙ₗ p) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact h₀ c p⟩
  obtain ⟨g, hg⟩ := (he.bijective (𝟙_ (DrinfeldCenter C))).2
    ((centerUnitIso k (C := C) M).inv ≫ f)
  exact ⟨g, congrArg ModuleEnd.natTrans
    ((congrArg ((centerUnitIso k (C := C) M).hom ≫ ·) hg).trans (Iso.hom_inv_id_assoc _ _))⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [HasFiniteBiproducts C]
  {ι : Type w'} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  (h : IsSplitSemisimple k X) {L' : DrinfeldCenter C} [MonObj L']
  {e' : centerObj k N (toCenter L') ⟶ 𝟙_ (ModuleEnd k C N)} (he' : IsCounit L' e')
  (f : L ≅ L') [IsMonHom f.hom]

/-- The bijection between the transformations given by an isomorphism of the full centres. -/
def transferEquiv (V : C) : (actionLeft M V ⟶ 𝟭 M) ≃ (actionLeft N V ⟶ 𝟭 N) :=
  (he.natEquiv X' h V).symm.trans
    ((Iso.homCongr (Iso.refl V) ((forget C).mapIso f)).trans (he'.natEquiv X' h V))

omit [IsMonHom f.hom] in
/-- The bijection on the restriction along a morphism. -/
theorem transferEquiv_pullNat {V : C} (u : V ⟶ (forget C).obj L) :
    he.transferEquiv X' h he' f V (pullNat u (toNat e)) =
      pullNat (u ≫ (forget C).map f.hom) (toNat e') := by
  rw [transferEquiv, Equiv.trans_apply, Equiv.trans_apply, ← he.natEquiv_apply X' h,
    Equiv.symm_apply_apply, Iso.homCongr_apply, natEquiv_apply]
  simp

/-- **An isomorphism of full centres gives a transfer.** -/
def natTransfer : NatTransfer C M N where
  equiv := he.transferEquiv X' h he' f
  map_pullNat {V V'} w ν := by
    obtain ⟨u, rfl⟩ := (he.bijective_pullNat X' h V').2 ν
    rw [← KongZheng.pullNat_comp, transferEquiv_pullNat, transferEquiv_pullNat,
      ← KongZheng.pullNat_comp, Category.assoc]
  map_mulNat {V V'} ν' ν := by
    obtain ⟨u, rfl⟩ := (he.bijective_pullNat X' h V).2 ν
    obtain ⟨u', rfl⟩ := (he.bijective_pullNat X' h V').2 ν'
    dsimp only
    rw [KongZheng.mulNat_pullNat, ← he.map_mul]
    erw [← KongZheng.pullNat_comp, transferEquiv_pullNat]
    rw [transferEquiv_pullNat, transferEquiv_pullNat, KongZheng.mulNat_pullNat, ← he'.map_mul]
    erw [← KongZheng.pullNat_comp]
    refine congrArg (pullNat · (toNat e')) ?_
    rw [← tensorHom_comp_tensorHom]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (((forget C).map_comp _ _).symm.trans
      ((congrArg (forget C).map (IsMonHom.mul_hom f.hom)).trans ((forget C).map_comp _ _)))
  map_zero := by
    rw [← pullNat_zero e, transferEquiv_pullNat, zero_comp, pullNat_zero]
  map_isActionEnd e₀ h₀ := by
    obtain ⟨g, rfl⟩ := he.exists_eq_endOfHom e₀ h₀
    refine ⟨endOfHom e' (g ≫ f.hom), isActionEnd_endOfHom _ _, ?_⟩
    rw [← pullNat_forget_map, ← pullNat_forget_map, Functor.map_comp]
    exact he.transferEquiv_pullNat X' h he' f _
  symm_isActionEnd e₀ h₀ := by
    obtain ⟨g, rfl⟩ := he'.exists_eq_endOfHom e₀ h₀
    refine ⟨endOfHom e (g ≫ f.inv), isActionEnd_endOfHom _ _, ?_⟩
    rw [← pullNat_forget_map, ← pullNat_forget_map]
    refine (he.transferEquiv_pullNat X' h he' f _).trans (congrArg (pullNat · (toNat e')) ?_)
    refine ((forget C).map_comp _ _).symm.trans (congrArg (forget C).map ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end IsCounit

section Multifusion

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C] [IsFiniteAbelian k M] [IsSemisimple M] [IsFiniteAbelian k N]
  [IsSemisimple N] {L : DrinfeldCenter C} [MonObj L]
  {e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)}
  {L' : DrinfeldCenter C} [MonObj L']
  {e' : centerObj k N (toCenter L') ⟶ 𝟙_ (ModuleEnd k C N)}

/-- **Module categories with isomorphic full centres are equivalent.** -/
theorem IsCounit.isModuleEquivalent (he : IsCounit L e) (he' : IsCounit L' e') (f : L ≅ L')
    [IsMonHom f.hom] : IsModuleEquivalent k C M N := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  exact KongZheng.isModuleEquivalent_of_natTransfer k
    (he.natTransfer (fun a : SimpleClass C => (a.outᘁ : C))
      (MoritaCentre.isSplitSemisimple_out_of_isMultifusion k C) he' f)

end Multifusion

end TensorCat.FullCentre
