import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LevelDelay
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Restriction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PowerSystem
import Canon.StatementNotions.WebsterWilliamson.Charts.ConstructibleSheaf

/-!
# Torsion of the maps from restricted sheaves

Let the restriction from the charts of the next level be divisible by `ℓ` for a sheaf `M`. Then `ℓ`
kills the maps from the restrictions of `M`, extended by zero, to the shifts of a constructible
sheaf.

## Main results

* `WebsterWilliamson.smul_derivedRestriction_eq_zero`
-/

open CategoryTheory Limits DerivedCategory Abelian StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {R : Type*} [CommRing R] {r : R}

/-- A scalar that kills the maps between the images of two objects under a faithful functor kills
the maps between the objects. -/
theorem smul_eq_zero_of_map {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] [Linear R A] [Linear R B] (G : A ⥤ B) [G.Additive] [G.Linear R] [G.Faithful]
    {X Y : A} {X' Y' : B} (e : G.obj X ≅ X') (e' : G.obj Y ≅ Y') (h : ∀ f : X' ⟶ Y', r • f = 0)
    (f : X ⟶ Y) : r • f = 0 := by
  refine G.map_injective ((cancel_epi e.inv).1 ((cancel_mono e'.hom).1 ?_))
  rw [G.map_smul, Linear.comp_smul, Linear.smul_comp, h, G.map_zero, comp_zero, zero_comp]

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [Linear R B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- A scalar that kills the extensions kills the maps in the derived category. -/
theorem smul_eq_zero_of_ext [HasExt B] {X Y : B} (h : ∀ {n : ℕ} (x : Ext X Y n), r • x = 0) (n : ℤ)
    (f : (Plus.singleFunctor B 0).obj X ⟶ ((Plus.singleFunctor B 0).obj Y)⟦n⟧) : r • f = 0 := by
  have key (f : (singleFunctor B 0).obj X ⟶ ((singleFunctor B 0).obj Y)⟦n⟧) : r • f = 0 := by
    obtain hn | hn := lt_or_ge n 0
    · have := TStructure.t.isGE_shift ((singleFunctor _ 0).obj Y) 0 n (-n) (by lia)
      rw [TStructure.t.zero f 0 (-n) (by lia), smul_zero]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      obtain ⟨x, rfl⟩ := Ext.homEquiv.surjective f
      exact (Ext.smul_hom x _).symm.trans ((congrArg Ext.hom (h x)).trans (Ext.zero_hom ..))
  exact smul_eq_zero_of_map (X' := (singleFunctor B 0).obj X) (Y' := ((singleFunctor B 0).obj Y)⟦n⟧)
    Plus.ι (Iso.refl _) ((Plus.ι.commShiftIso n).app ((Plus.singleFunctor B 0).obj Y)) key f

/-- A scalar that kills the extensions between objects of an equivalent category kills the maps in
the derived category. -/
theorem smul_eq_zero_of_ext_obj {C : Type*} [Category* C] [Abelian C] [Linear R C]
    [HasDerivedCategory C] [HasExt C] (E : A ⥤ B) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] (T : B ⥤ C) [T.Additive] [T.Linear R] [T.IsEquivalence] {M : A}
    {V : B} (h : ∀ {n : ℕ} (x : Ext (T.obj (E.obj M)) (T.obj V) n), r • x = 0) (n : ℤ)
    (f : E.mapDerivedPlus.obj ((Plus.singleFunctor A 0).obj M) ⟶
      ((Plus.singleFunctor B 0).obj V)⟦n⟧) : r • f = 0 :=
  smul_eq_zero_of_map T.mapDerivedPlus
    (T.mapDerivedPlus.mapIso ((singlePlusIso E).app M) ≪≫ (singlePlusIso T).app _)
    ((T.mapDerivedPlus.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso ((singlePlusIso T).app V))
    (smul_eq_zero_of_ext h n) f

end

/-- A scalar that kills the extensions between objects of an equivalent category kills the maps from
the restrictions of a sheaf to the shifts of another sheaf. -/
theorem smul_derivedRestriction_eq_zero_of_ext {C : Type 1} [Category.{0} C]
    [EssentiallySmall.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R] {r : R}
    [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))] {B : Type*} [Category* B] [Abelian B]
    [Linear R B] [HasDerivedCategory B] [HasExt B] (T : Sheaf J (ModuleCat.{0} R) ⥤ B) [T.Additive]
    [T.Linear R] [T.IsEquivalence] {M V : Sheaf J (ModuleCat.{0} R)} {X : C}
    (h : ∀ {n : ℕ} (x : Ext (T.obj (((extendedRestriction J R).obj X).obj M)) (T.obj V) n),
      r • x = 0) (n : ℤ)
    (f : ((derivedRestriction J R).obj X).obj ((Plus.singleFunctor _ 0).obj M) ⟶
      ((Plus.singleFunctor _ 0).obj V)⟦n⟧) : r • f = 0 := by
  have key {K L : Plus (Sheaf J (ModuleCat.{0} R))}
    (h : ∀ f : ((extendedRestriction J R).obj X).mapDerivedPlus.obj K ⟶ L, r • f = 0)
    (f : ((derivedRestriction J R).obj X).obj K ⟶ L) : r • f = 0 := h f
  exact key (smul_eq_zero_of_ext_obj ((extendedRestriction J R).obj X) T h n) f

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- If the map from a Weil system `V` to the delayed system is divisible by `ℓ`, then `ℓ` kills the
extensions of `V` by constructible systems. -/
theorem smul_ext_eq_zero_of_delay {V W : WeilSystem S F R} {α : V ⟶ (delaySystem S F R).obj V}
    (hα : (toDelaySystem S F R).app V = (ℓ : R) • α) (hW : Weil.IsConstructible ℓ W.obj.a)
    [HasExt (WeilSystem S F R)] {n : ℕ} (x : Ext V W n) : (ℓ : R) • x = 0 := by
  obtain ⟨ι, hι⟩ := exists_toDelaySystem_comp hW
  exact smul_ext_eq_zero (exists_sub_delaySystem_eq α) (toDelaySystem S F R) hα (ι := ι)
    (by rw [hι, Nat.cast_smul_eq_nsmul]) x

/-- If the restriction from the charts of the next level is divisible by `ℓ` for a sheaf `M`, then
`ℓ` kills the maps from the restrictions of `M` to the shifts of constructible sheaves. -/
theorem smul_derivedRestriction_eq_zero {M V : WeilSheaf S F R}
    {β : ((nextLevel S F).sheafPushforwardContinuous _ _ _).obj M ⟶ M}
    (hβ : transition (toNextLevel S F) M = (ℓ : R) • β) (hV : IsConstructible ℓ V) (X : Chart S F)
    (n : ℤ) (f : ((derivedRestriction _ R).obj X).obj ((Plus.singleFunctor _ 0).obj M) ⟶
      ((Plus.singleFunctor _ 0).obj V)⟦n⟧) : (ℓ : R) • f = 0 := by
  obtain ⟨β', hβ'⟩ := exists_transition_eq_smul (toNextLevel S F) hβ X
  have : HasExt.{1} (WeilSystem S F R) := hasExt_of_enoughInjectives _
  have : (toSystem S F R).Linear R := ⟨fun _ _ ↦ rfl⟩
  exact smul_derivedRestriction_eq_zero_of_ext (toSystem S F R)
    (smul_ext_eq_zero_of_delay (W := (toSystem S F R).obj V) (toDelaySystem_eq_smul hβ') hV) n f

end WebsterWilliamson
