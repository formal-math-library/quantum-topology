/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Bimod.lean
  Copyright (c) 2022 Kim Morrison. Authors: Kim Morrison, Oleksandr Manzyuk
-/
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Coevaluation

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace DualPlaneBimod

section General

variable {C : Type*} [Category C] [MonoidalCategory C]

variable (C) in
/-- The trivial monoid on the unit object `𝟙_ C` (Mathlib's `Mon.trivial C`, reducible here). -/
abbrev unitMon : Mon C := Mon.mk (𝟙_ C)

variable (C) in
/-- `unitMon C` is Mathlib's trivial monoid. -/
theorem unitMon_eq_trivial : unitMon C = Mon.trivial C := rfl

/-- An object `X` as a bimodule over the trivial monoid `𝟙_ C`, both actions the unitors. -/
@[reducible, simps]
def unitBimod (X : C) : Bimod (unitMon C) (unitMon C) where
  X := X
  actLeft := (λ_ X).hom
  actRight := (ρ_ X).hom
  one_actLeft := by simp [unitMon]
  left_assoc := by simp [unitMon]
  actRight_one := by simp [unitMon]
  right_assoc := by simp [unitMon]; monoidal
  middle_assoc := by monoidal

variable [HasCoequalizers C]

/-- The balanced tensor product `X ⊗_{𝟙} Y` of two objects over the trivial monoid. -/
abbrev balanced (X Y : C) : C := Bimod.TensorBimod.X (unitBimod X) (unitBimod Y)

/-- A pairing `e : X ⊗ Y ⟶ 𝟙_ C` descends to the balanced tensor product `X ⊗_{𝟙} Y`. -/
def pairingDesc {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) :
    Bimod.TensorBimod.X (unitBimod X) (unitBimod Y) ⟶ 𝟙_ C :=
  coequalizer.desc e (by dsimp; rw [triangle])

/-- The map `pairingDesc e`, read on the plain tensor product, is `e`. -/
theorem π_pairingDesc {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) :
    coequalizer.π _ _ ≫ pairingDesc e = e :=
  coequalizer.π_desc _ _

/-- Over the trivial monoid the two maps coequalized in `X ⊗_{𝟙} Y` are equal (the triangle
law), so the quotient map from the plain tensor product `X ⊗ Y` is an isomorphism. -/
theorem isIso_π_balanced (X Y : C) :
    IsIso (coequalizer.π ((unitBimod X).actRight ▷ (unitBimod Y).X)
      ((α_ _ _ _).hom ≫ ((unitBimod X).X ◁ (unitBimod Y).actLeft))) :=
  coequalizer.π_of_eq (by dsimp; rw [triangle])

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A pairing `e : X ⊗ Y ⟶ 𝟙_ C` descends to a bimodule map `X ⊗_{𝟙} Y ⟶ 𝟙_ C` out of the
balanced tensor product. -/
def pairingBimodHom {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) :
    (unitBimod X).tensorBimod (unitBimod Y) ⟶ Bimod.regular (unitMon C) where
  hom := pairingDesc e
  left_act_hom := by
    refine (cancel_epi ((tensorLeft _).map (coequalizer.π _ _))).1 ?_
    have h1 : ((unitMon C).X ◁ coequalizer.π _ _) ≫
        Bimod.TensorBimod.actLeft (unitBimod X) (unitBimod Y) =
          (α_ _ _ _).inv ≫ ((unitBimod X).actLeft ▷ Y) ≫ coequalizer.π _ _ :=
      Bimod.TensorBimod.whiskerLeft_π_actLeft _ _
    calc _ = (((unitMon C).X ◁ coequalizer.π _ _) ≫
            Bimod.TensorBimod.actLeft (unitBimod X) (unitBimod Y)) ≫ pairingDesc e :=
          (Category.assoc _ _ _).symm
      _ = ((α_ _ _ _).inv ≫ ((unitBimod X).actLeft ▷ Y) ≫ coequalizer.π _ _) ≫
            pairingDesc e := congrArg (· ≫ pairingDesc e) h1
      _ = (α_ _ _ _).inv ≫ ((λ_ X).hom ▷ Y) ≫ coequalizer.π _ _ ≫ pairingDesc e :=
            (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
      _ = (α_ _ _ _).inv ≫ ((λ_ X).hom ▷ Y) ≫ e :=
            congrArg (fun t => (α_ _ _ _).inv ≫ ((λ_ X).hom ▷ Y) ≫ t) (π_pairingDesc e)
      _ = (𝟙_ C ◁ e) ≫ (λ_ _).hom := by monoidal
      _ = (𝟙_ C ◁ (coequalizer.π _ _ ≫ pairingDesc e)) ≫ (λ_ _).hom := by
            rw [π_pairingDesc]
      _ = _ := (congrArg (· ≫ (λ_ (𝟙_ C)).hom) (whiskerLeft_comp _ _ _)).trans
            (Category.assoc _ _ _)
  right_act_hom := by
    refine (cancel_epi ((tensorRight _).map (coequalizer.π _ _))).1 ?_
    have h1 : (coequalizer.π _ _ ▷ (unitMon C).X) ≫
        Bimod.TensorBimod.actRight (unitBimod X) (unitBimod Y) =
          (α_ _ _ _).hom ≫ (X ◁ (unitBimod Y).actRight) ≫ coequalizer.π _ _ :=
      Bimod.TensorBimod.π_tensor_id_actRight _ _
    calc _ = ((coequalizer.π _ _ ▷ (unitMon C).X) ≫
            Bimod.TensorBimod.actRight (unitBimod X) (unitBimod Y)) ≫ pairingDesc e :=
          (Category.assoc _ _ _).symm
      _ = ((α_ _ _ _).hom ≫ (X ◁ (unitBimod Y).actRight) ≫ coequalizer.π _ _) ≫
            pairingDesc e := congrArg (· ≫ pairingDesc e) h1
      _ = (α_ _ _ _).hom ≫ (X ◁ (ρ_ Y).hom) ≫ coequalizer.π _ _ ≫ pairingDesc e :=
            (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
      _ = (α_ _ _ _).hom ≫ (X ◁ (ρ_ Y).hom) ≫ e :=
            congrArg (fun t => (α_ _ _ _).hom ≫ (X ◁ (ρ_ Y).hom) ≫ t) (π_pairingDesc e)
      _ = (e ▷ 𝟙_ C) ≫ (λ_ _).hom := by monoidal
      _ = ((coequalizer.π _ _ ≫ pairingDesc e) ▷ 𝟙_ C) ≫ (λ_ _).hom := by
            rw [π_pairingDesc]
      _ = _ := (congrArg (· ≫ (λ_ (𝟙_ C)).hom) (comp_whiskerRight _ _ _)).trans
            (Category.assoc _ _ _)

/-- A copairing `c : 𝟙_ C ⟶ Y ⊗ X` followed by the quotient map is a bimodule map
`𝟙_ C ⟶ Y ⊗_{𝟙} X` into the balanced tensor product. -/
def copairingBimodHom {X Y : C} (c : 𝟙_ C ⟶ Y ⊗ X) :
    Bimod.regular (unitMon C) ⟶ (unitBimod Y).tensorBimod (unitBimod X) where
  hom := c ≫ coequalizer.π _ _
  left_act_hom := by
    change (λ_ (𝟙_ C)).hom ≫ c ≫ coequalizer.π _ _ =
      (unitMon C).X ◁ (c ≫ coequalizer.π _ _) ≫
        Bimod.TensorBimod.actLeft (unitBimod Y) (unitBimod X)
    have h1 : ((unitMon C).X ◁ coequalizer.π _ _) ≫
        Bimod.TensorBimod.actLeft (unitBimod Y) (unitBimod X) =
          (α_ _ _ _).inv ≫ ((unitBimod Y).actLeft ▷ X) ≫ coequalizer.π _ _ :=
      Bimod.TensorBimod.whiskerLeft_π_actLeft _ _
    have hc : (λ_ (𝟙_ C)).hom ≫ c = (𝟙_ C ◁ c) ≫ (α_ _ _ _).inv ≫ ((λ_ Y).hom ▷ X) := by
      monoidal
    calc ((λ_ (𝟙_ C)).hom ≫ c ≫ coequalizer.π _ _ :
          𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X)
        = (((λ_ (𝟙_ C)).hom ≫ c) ≫ coequalizer.π _ _ :
          𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) := (Category.assoc _ _ _).symm
      _ = (((𝟙_ C ◁ c) ≫ (α_ _ _ _).inv ≫ ((λ_ Y).hom ▷ X)) ≫ coequalizer.π _ _ :
          𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) :=
            congrArg (· ≫ coequalizer.π _ _) hc
      _ = ((𝟙_ C ◁ c) ≫ ((unitMon C).X ◁ coequalizer.π _ _) ≫
            Bimod.TensorBimod.actLeft (unitBimod Y) (unitBimod X) : 𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) :=
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h1.symm))
      _ = ((unitMon C).X ◁ (c ≫ coequalizer.π _ _) ≫
            Bimod.TensorBimod.actLeft (unitBimod Y) (unitBimod X) : 𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (whiskerLeft_comp _ _ _).symm)
  right_act_hom := by
    change (λ_ (𝟙_ C)).hom ≫ c ≫ coequalizer.π _ _ =
      (c ≫ coequalizer.π _ _) ▷ (unitMon C).X ≫
        Bimod.TensorBimod.actRight (unitBimod Y) (unitBimod X)
    have h1 : (coequalizer.π _ _ ▷ (unitMon C).X) ≫
        Bimod.TensorBimod.actRight (unitBimod Y) (unitBimod X) =
          (α_ _ _ _).hom ≫ (Y ◁ (unitBimod X).actRight) ≫ coequalizer.π _ _ :=
      Bimod.TensorBimod.π_tensor_id_actRight _ _
    have hc : (λ_ (𝟙_ C)).hom ≫ c = (c ▷ 𝟙_ C) ≫ (α_ _ _ _).hom ≫ (Y ◁ (ρ_ X).hom) := by
      monoidal
    calc ((λ_ (𝟙_ C)).hom ≫ c ≫ coequalizer.π _ _ :
          𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X)
        = (((λ_ (𝟙_ C)).hom ≫ c) ≫ coequalizer.π _ _ :
          𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) := (Category.assoc _ _ _).symm
      _ = (((c ▷ 𝟙_ C) ≫ (α_ _ _ _).hom ≫ (Y ◁ (ρ_ X).hom)) ≫ coequalizer.π _ _ :
          𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) :=
            congrArg (· ≫ coequalizer.π _ _) hc
      _ = ((c ▷ 𝟙_ C) ≫ (coequalizer.π _ _ ▷ (unitMon C).X) ≫
            Bimod.TensorBimod.actRight (unitBimod Y) (unitBimod X) : 𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) :=
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h1.symm))
      _ = ((c ≫ coequalizer.π _ _) ▷ (unitMon C).X ≫
            Bimod.TensorBimod.actRight (unitBimod Y) (unitBimod X) : 𝟙_ C ⊗ 𝟙_ C ⟶ balanced Y X) :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_whiskerRight _ _ _).symm)

/-- The map out of the balanced tensor product built from a pairing `e`, read on the plain
tensor product, is `e`. -/
theorem π_pairingBimodHom {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) :
    coequalizer.π _ _ ≫ (pairingBimodHom e).hom = e :=
  π_pairingDesc e

/-- The map into the balanced tensor product built from a copairing `c` is `c` followed by the
quotient map. -/
theorem copairingBimodHom_hom {X Y : C} (c : 𝟙_ C ⟶ Y ⊗ X) :
    (copairingBimodHom c).hom = c ≫ coequalizer.π _ _ :=
  rfl

end General

section Rational

open TensorProduct

/-- `V = ℚ²`, the free `ℚ`-module of rank two. -/
abbrev V : Type := Fin 2 → ℚ

/-- The evaluation pairing `Hom_ℚ(ℚ², ℚ) ⊗ ℚ² → ℚ` is non-zero: it sends `e₀* ⊗ e₀` to `1`. -/
theorem contractLeft_ne_zero : contractLeft ℚ V ≠ 0 := by
  intro h
  have : (Pi.single 0 1 : V) 0 = 0 :=
    LinearMap.congr_fun h (LinearMap.proj 0 ⊗ₜ Pi.single 0 1)
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

/-- The evaluation of `ℚ²` is not the zero morphism of `ModuleCat ℚ`. -/
theorem ofHom_contractLeft_ne_zero :
    ModuleCat.ofHom (contractLeft ℚ V) ≠ 0 := by
  intro h
  exact contractLeft_ne_zero (congrArg ModuleCat.Hom.hom h)

/-- `Hom_ℚ(ℚ², ℚ)` has rank two, while the unit `ℚ` has rank one. -/
theorem finrank_dual_V : Module.finrank ℚ (Module.Dual ℚ V) = 2 := by
  rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]

/-- `Hom_ℚ(ℚ², ℚ)` is not isomorphic to `ℚ` as a `ℚ`-module (ranks two and one). -/
theorem not_nonempty_dual_V_equiv : IsEmpty (Module.Dual ℚ V ≃ₗ[ℚ] ℚ) := by
  refine ⟨fun e => ?_⟩
  have := e.finrank_eq
  rw [finrank_dual_V, Module.finrank_self] at this
  exact absurd this (by decide)

/-- The evaluation `Hom_ℚ(ℚ², ℚ) ⊗ ℚ² → ℚ` is not an isomorphism of `ModuleCat ℚ`: its source has
rank four and its target rank one. -/
theorem not_isIso_ofHom_contractLeft : ¬ IsIso (ModuleCat.ofHom (contractLeft ℚ V)) := by
  intro h
  have := (asIso (ModuleCat.ofHom (contractLeft ℚ V))).toLinearEquiv.finrank_eq
  change Module.finrank ℚ (Module.Dual ℚ V ⊗[ℚ] V) = Module.finrank ℚ ℚ at this
  rw [Module.finrank_tensorProduct, finrank_dual_V, Module.finrank_fin_fun,
    Module.finrank_self] at this
  exact absurd this (by decide)

/-- The zigzag equations of the evaluation and coevaluation of `ℚ²`, on plain tensor products:
`(ε ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ η) = λ⁻¹ ∘ ρ` on `V* ⊗ ℚ`, and `(1 ⊗ ε) ∘ α ∘ (η ⊗ 1) = ρ⁻¹ ∘ λ`
on `ℚ ⊗ V`. -/
theorem zigzag_V :
    (contractLeft ℚ V).rTensor _ ∘ₗ (TensorProduct.assoc ℚ _ _ _).symm.toLinearMap ∘ₗ
        (coevaluation ℚ V).lTensor (Module.Dual ℚ V) =
      (TensorProduct.lid ℚ _).symm.toLinearMap ∘ₗ (TensorProduct.rid ℚ _).toLinearMap ∧
    (contractLeft ℚ V).lTensor _ ∘ₗ (TensorProduct.assoc ℚ _ _ _).toLinearMap ∘ₗ
        (coevaluation ℚ V).rTensor V =
      (TensorProduct.rid ℚ _).symm.toLinearMap ∘ₗ (TensorProduct.lid ℚ _).toLinearMap :=
  ⟨contractLeft_assoc_coevaluation ℚ V, contractLeft_assoc_coevaluation' ℚ V⟩

/-- The coevaluation of `ℚ²` is not the zero map: by the second zigzag equation it would make
the identity of `ℚ²` zero. -/
theorem coevaluation_ne_zero : coevaluation ℚ V ≠ 0 := by
  intro h
  have h2 := congrArg (TensorProduct.rid ℚ V)
    (LinearMap.congr_fun zigzag_V.2 ((1 : ℚ) ⊗ₜ Pi.single 0 1))
  simp only [h, LinearMap.rTensor_zero, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_tmul, one_smul] at h2
  exact absurd (congrFun h2.symm 0) (by simp only [Pi.single_eq_same, Pi.zero_apply]; decide)

/-- The coevaluation of `ℚ²` is not the zero morphism of `ModuleCat ℚ`. -/
theorem ofHom_coevaluation_ne_zero :
    ModuleCat.ofHom (coevaluation ℚ V) ≠ 0 := by
  intro h
  exact coevaluation_ne_zero (congrArg ModuleCat.Hom.hom h)

end Rational

end DualPlaneBimod
