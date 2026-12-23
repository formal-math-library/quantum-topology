import Canon.Lemmas.TensorCat.BosonOrbit
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.Orbit.Halves
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TensorCat.UnitSummand
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A simple object fixed by a boson splits into two invertible objects

Let `b` be a boson, with object `Z`, of a braided fusion category `C` over an algebraically
closed field `k` in which `2` is invertible, such that there is no nonzero morphism from the
unit object to `Z`. Let `Y` be a simple object with `Y ⊗ Z ≅ Y` such that the unit object
occurs once in `Y ⊗ Y` and the endomorphisms of `Y ⊗ Y` have dimension at most three.

`TensorCat.Boson.exists_invertible_halves_img`: in the idempotent completion of the orbit
category of the central involution of `b`, the image of `Y`, with `ℤˣ` acting through any
character, is a direct sum of two objects each of which has a two-sided tensor inverse.

This is `TensorCat.Orbit.exists_invertible_halves` for the category of objects of `C` with an
action of `ℤˣ`: between objects on which `ℤˣ` acts through the same character the morphisms are
those of `C`, so the hypotheses are statements about `C`.

* The isomorphism `Y ≅ Y ⊗ Z`, rescaled by a square root, has contracted square the identity
  (`TensorCat.Boson.exists_comp_whiskerRight_comp_contract_eq_id`).
* A nonzero morphism `𝟙 ⟶ Y ⊗ Y` has a retraction, and spans the morphisms `𝟙 ⟶ Y ⊗ Y`.
* The morphisms `Y ⊗ Y ⟶ Y ⊗ Y` and `Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ Z` together have dimension at most
  `3 + 3`, because `(Y ⊗ Y) ⊗ Z ≅ Y ⊗ Y`.
-/

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance] CategoryTheory.Idempotents.Karoubi.monoidalCategoryStruct
  CategoryTheory.Idempotents.Karoubi.monoidalCategory

namespace TensorCat

open CategoryTheory.Idempotents

section Retraction

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

variable [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

include k in
/-- A simple object `Y` of a fusion category over an algebraically closed field that is fixed by
a boson `Z` has a morphism `φ : Y ⟶ Y ⊗ Z` whose square, contracted by `Z ⊗ Z ≅ 𝟙`, is the
identity: an isomorphism `Y ≅ Y ⊗ Z` rescaled by a square root. -/
theorem Boson.exists_comp_whiskerRight_comp_contract_eq_id (b : Boson C) (Y : C) [Simple Y]
    (e : Y ⊗ b.Z ≅ Y) :
    ∃ φ : Y ⟶ Y ⊗ b.Z,
      φ ≫ φ ▷ b.Z ≫ (α_ Y b.Z b.Z).hom ≫ Y ◁ b.ι.hom ≫ (ρ_ Y).hom = 𝟙 Y := by
  obtain ⟨u, hu⟩ : ∃ u : Y ⟶ Y,
      u = e.inv ≫ e.inv ▷ b.Z ≫ (α_ Y b.Z b.Z).hom ≫ Y ◁ b.ι.hom ≫ (ρ_ Y).hom := ⟨_, rfl⟩
  have hiso : IsIso u := by
    rw [hu]
    infer_instance
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsLocallyFinite.bijective_algebraMap_end k Y).2 u
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have h1 : inv u ≫ u = inv u ≫ 0 := congrArg (fun f => inv u ≫ f) hc
    exact id_nonzero Y ((IsIso.inv_hom_id u).symm.trans (h1.trans Limits.comp_zero))
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self c⁻¹
  refine ⟨d • e.inv, ?_⟩
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul,
    ← hu, hc, smul_smul, smul_smul, ← hd, inv_mul_cancel₀ hc0, one_smul]

end Retraction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable [IsAlgClosed k] [IsFusion k C]

/-- Let `Y` be a simple object fixed by a boson that is not isomorphic to the unit object, with
`Hom(𝟙, Y ⊗ Y)` of dimension one and `End(Y ⊗ Y)` of dimension at most three. Then the image of
`Y` in the idempotent-completed orbit category is a direct sum of two objects each of which has
a two-sided tensor inverse. -/
theorem Boson.exists_invertible_halves_img (h2 : (2 : k) ≠ 0) (b : Boson C)
    (hb : ∀ f : 𝟙_ C ⟶ b.Z, f = 0) (χ : ℤˣ →* k) (Y : C) [Simple Y]
    (hYZ : Nonempty (Y ⊗ b.Z ≅ Y)) (hY1 : Module.finrank k (𝟙_ C ⟶ Y ⊗ Y) = 1)
    (hY3 : Module.finrank k (Y ⊗ Y ⟶ Y ⊗ Y) ≤ 3) :
    ∃ (P₁ P₂ : Karoubi (Orbit b.involution)) (r₁ : (b.img χ).obj Y ⟶ P₁)
      (p₁ : P₁ ⟶ (b.img χ).obj Y) (r₂ : (b.img χ).obj Y ⟶ P₂) (p₂ : P₂ ⟶ (b.img χ).obj Y),
      p₁ ≫ r₁ = 𝟙 P₁ ∧ p₂ ≫ r₂ = 𝟙 P₂ ∧ r₁ ≫ p₁ + r₂ ≫ p₂ = 𝟙 _ ∧
        (∃ S' : Karoubi (Orbit b.involution),
          Nonempty (P₁ ⊗ S' ≅ 𝟙_ _) ∧ Nonempty (S' ⊗ P₁ ≅ 𝟙_ _)) ∧
        ∃ S' : Karoubi (Orbit b.involution),
          Nonempty (P₂ ⊗ S' ≅ 𝟙_ _) ∧ Nonempty (S' ⊗ P₂ ≅ 𝟙_ _) := by
  obtain ⟨e⟩ := hYZ
  have hfin : ∀ V W : C, Module.Finite k (V ⟶ W) := fun V W =>
    IsLocallyFinite.finite_hom (k := k) V W
  -- the characters of the objects involved
  have hYχ : IsScalarAction χ (scalarAction χ Y) := isScalarAction_scalarAction χ Y
  have hZ1 : IsScalarAction (1 : ℤˣ →* k) b.involution.Z.1 := isScalarAction_one b.Z
  have hYZχ : IsScalarAction χ (scalarAction χ Y ⊗ b.involution.Z.1) := by
    have h := hYχ.tensor hZ1
    rwa [mul_one] at h
  have hχ : χ * χ = 1 := by
    ext g
    rw [MonoidHom.mul_apply, ← map_mul, Int.units_mul_self, map_one, MonoidHom.one_apply]
  have hYY : IsScalarAction (1 : ℤˣ →* k) (scalarAction χ Y ⊗ scalarAction χ Y) := by
    have h := hYχ.tensor hYχ
    rwa [hχ] at h
  have hYYZ : IsScalarAction (1 : ℤˣ →* k)
      ((scalarAction χ Y ⊗ scalarAction χ Y) ⊗ b.involution.Z.1) := by
    have h := hYY.tensor hZ1
    rwa [mul_one] at h
  have hI : IsScalarAction (1 : ℤˣ →* k) (𝟙_ (Action C ℤˣ)) := isScalarAction_unit
  -- the unit object
  have h1 : 𝟙 (𝟙_ (Action C ℤˣ)) ≠ 0 := by
    intro h
    exact id_ne_zero_of_injective_algebraMap (IsFusion.unit_end (k := k) (C := C)).1
      (congrArg Action.Hom.hom h)
  have hZ : ∀ f : 𝟙_ (Action C ℤˣ) ⟶ b.involution.Z.1, f = 0 := fun f =>
    Action.Hom.ext (hb f.hom)
  -- the isomorphism of `Y` with `Y ⊗ Z`
  obtain ⟨φ₀, hφ₀⟩ := b.exists_comp_whiskerRight_comp_contract_eq_id k Y e
  have hφ : (homEquivOfIsScalarAction hYχ hYZχ).symm φ₀ ≫
      (homEquivOfIsScalarAction hYχ hYZχ).symm φ₀ ▷ b.involution.Z.1 ≫
        Orbit.contract b.involution (scalarAction χ Y) = 𝟙 (scalarAction χ Y) := by
    apply Action.Hom.ext
    simp only [Orbit.contract, Action.comp_hom, Action.whiskerRight_hom,
      Action.associator_hom_hom, Action.whiskerLeft_hom, Action.rightUnitor_hom_hom,
      Boson.involution_ι_hom_hom, Action.id_hom]
    exact hφ₀
  -- the unit object in `Y ⊗ Y`
  obtain ⟨η₀, hη₀, hspan⟩ := finrank_eq_one_iff'.1 hY1
  obtain ⟨ε₀, hηε₀⟩ := exists_comp_eq_id_of_unit_hom_ne_zero k hη₀
  have hηε : (homEquivOfIsScalarAction hI hYY).symm η₀ ≫
      (homEquivOfIsScalarAction hYY hI).symm ε₀ = 𝟙 (𝟙_ (Action C ℤˣ)) :=
    Action.Hom.ext hηε₀
  have hη : ∀ f : 𝟙_ (Action C ℤˣ) ⟶ scalarAction χ Y ⊗ scalarAction χ Y,
      ∃ c : k, f = c • (homEquivOfIsScalarAction hI hYY).symm η₀ := by
    intro f
    obtain ⟨c, hc⟩ := hspan f.hom
    exact ⟨c, Action.Hom.ext hc.symm⟩
  -- the dimension count
  have hdim : ∀ v : Fin 7 → (scalarAction χ Y ⊗ scalarAction χ Y ⟶
        scalarAction χ Y ⊗ scalarAction χ Y) ×
      (scalarAction χ Y ⊗ scalarAction χ Y ⟶
        (scalarAction χ Y ⊗ scalarAction χ Y) ⊗ b.involution.Z.1),
      ¬ LinearIndependent k v := by
    intro v hv
    let L := (homEquivOfIsScalarAction hYY hYY).prodCongr (homEquivOfIsScalarAction hYY hYYZ)
    have hfinL : Module.Finite k ((Y ⊗ Y ⟶ Y ⊗ Y) × (Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ b.Z)) :=
      inferInstance
    have hfinS : Module.Finite k ((scalarAction χ Y ⊗ scalarAction χ Y ⟶
          scalarAction χ Y ⊗ scalarAction χ Y) ×
        (scalarAction χ Y ⊗ scalarAction χ Y ⟶
          (scalarAction χ Y ⊗ scalarAction χ Y) ⊗ b.involution.Z.1)) :=
      Module.Finite.equiv L.symm
    have h7 : 7 ≤ Module.finrank k ((Y ⊗ Y ⟶ Y ⊗ Y) × (Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ b.Z)) := by
      rw [← Fintype.card_fin 7]
      exact hv.fintype_card_le_finrank.trans L.finrank_eq.le
    have hiso : Module.finrank k (Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ b.Z) = Module.finrank k (Y ⊗ Y ⟶ Y ⊗ Y) :=
      (Linear.homCongr k (Iso.refl (Y ⊗ Y)) (α_ Y Y b.Z ≪≫ whiskerLeftIso Y e)).finrank_eq
    have h6 : Module.finrank k ((Y ⊗ Y ⟶ Y ⊗ Y) × (Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ b.Z)) ≤ 6 := by
      rw [Module.finrank_prod, hiso]
      omega
    omega
  exact Orbit.exists_invertible_halves b.involution h2 h1 hZ (scalarAction χ Y) _ hφ _ _ hηε hη
    hdim

end TensorCat
