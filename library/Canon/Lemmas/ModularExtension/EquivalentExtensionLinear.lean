import Canon.Lemmas.ModularExtension.EquivalentExtension
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Equivalence of extensions: additivity and linearity are automatic

`TensorCat.IsEquivalentExtension ι ι'` asks the braided monoidal equivalence `F` with
`ι ⋙ F ≅ ι'` to be additive and `ℂ`-linear.  For linear `ι` and `ι'` both properties follow:

* `CategoryTheory.Functor.additive_of_isEquivalence`: an equivalence of preadditive
  categories is additive when its source has binary biproducts;
* `CategoryTheory.Functor.linear_of_comp_iso`: a monoidal functor `F` with `ι ⋙ F ≅ ι'`, for
  linear monoidal functors `ι` and `ι'`, is linear: it fixes the scalar endomorphisms of the
  unit object, which are images of scalar endomorphisms under `ι`, and every scalar multiple
  of an identity is a tensor product with one of these;
* `TensorCat.isEquivalentExtension_iff_exists_braided_equivalence`,
  `TensorCat.ModularExtension.isEquivalentExtension_iff_exists_braided_equivalence`: two linear
  extensions, in particular two modular extensions, are equivalent exactly when there are a
  braided monoidal equivalence `F` and a monoidal natural isomorphism `ι ⋙ F ≅ ι'`.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory Limits

/-- An equivalence between preadditive categories is additive when its source has binary
biproducts. -/
theorem Functor.additive_of_isEquivalence {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    {N : Type u₃} [Category.{v₃} N] [Preadditive N] [HasBinaryBiproducts M] (F : M ⥤ N)
    [F.IsEquivalence] : F.Additive :=
  F.additive_of_preserves_binary_products

variable {k : Type w} [Semiring k] {B : Type u₁} [Category.{v₁} B] [Preadditive B]
  [CategoryTheory.Linear k B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [CategoryTheory.Linear k M] [MonoidalCategory M]

/-- A linear monoidal functor carries scalar endomorphisms of the unit object to scalar
endomorphisms: conjugating `ι (c • 𝟙)` by the unit isomorphism of `ι` gives `c • 𝟙`. -/
theorem Functor.ε_comp_map_smul_id_comp_η (ι : B ⥤ M) [ι.Monoidal] [ι.Additive] [ι.Linear k]
    (c : k) : LaxMonoidal.ε ι ≫ ι.map (c • 𝟙 (𝟙_ B)) ≫ OplaxMonoidal.η ι = c • 𝟙 (𝟙_ M) := by
  rw [ι.map_smul, ι.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Monoidal.ε_η]

variable [MonoidalPreadditive M] [MonoidalLinear k M] {N : Type u₃} [Category.{v₃} N]
  [Preadditive N] [CategoryTheory.Linear k N] [MonoidalCategory N] [MonoidalPreadditive N]
  [MonoidalLinear k N]

/-- A scalar multiple of an identity is the tensor product of the scalar endomorphism of the
unit object with that identity, up to the left unitor. -/
theorem Linear.smul_id_eq_leftUnitor_comp (c : k) (X : M) :
    c • 𝟙 X = (λ_ X).inv ≫ (c • 𝟙 (𝟙_ M)) ▷ X ≫ (λ_ X).hom := by
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

/-- Let `ι : B ⥤ M` and `ι' : B ⥤ N` be linear monoidal functors and `F : M ⥤ N` an additive
monoidal functor with a natural isomorphism `ι ⋙ F ≅ ι'`.  Then `F` is linear. -/
theorem Functor.linear_of_comp_iso (ι : B ⥤ M) [ι.Monoidal] [ι.Additive] [ι.Linear k] (ι' : B ⥤ N)
    [ι'.Additive] [ι'.Linear k] (F : M ⥤ N) [F.Monoidal] [F.Additive] (e : ι ⋙ F ≅ ι') :
    F.Linear k := by
  -- `F` fixes the scalar endomorphisms of `ι 𝟙`
  have h1 : ∀ c : k, F.map (ι.map (c • 𝟙 (𝟙_ B))) = c • 𝟙 (F.obj (ι.obj (𝟙_ B))) := by
    intro c
    have h := e.hom.naturality (c • 𝟙 (𝟙_ B))
    rw [ι'.map_smul, ι'.map_id, Linear.comp_smul, Category.comp_id] at h
    have h' : (ι ⋙ F).map (c • 𝟙 (𝟙_ B)) =
        (c • e.hom.app (𝟙_ B)) ≫ e.inv.app (𝟙_ B) := by
      rw [← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [Linear.smul_comp, Iso.hom_inv_id_app] at h'
    exact h'
  -- hence the scalar endomorphisms of the unit object
  have h2 : ∀ c : k, F.map (c • 𝟙 (𝟙_ M)) = c • 𝟙 (F.obj (𝟙_ M)) := by
    intro c
    rw [← ε_comp_map_smul_id_comp_η ι c, F.map_comp, F.map_comp, h1, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, ← F.map_comp, Monoidal.ε_η, F.map_id]
  -- hence all scalar multiples of identities
  have h3 : ∀ (c : k) (X : M), F.map (c • 𝟙 X) = c • 𝟙 (F.obj X) := by
    intro c X
    rw [Linear.smul_id_eq_leftUnitor_comp c X, F.map_comp, F.map_comp,
      Monoidal.map_whiskerRight, h2, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Linear.comp_smul,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Monoidal.δ_μ, Category.id_comp,
      ← F.map_comp, Iso.inv_hom_id, F.map_id]
  refine ⟨fun {X Y} f c => ?_⟩
  have h4 : c • f = (c • 𝟙 X) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
  rw [h4, F.map_comp, h3, Linear.smul_comp, Category.id_comp]

end CategoryTheory

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- **Equivalence of linear extensions without the linearity clauses.**  Let `ι : B ⥤ M` and
`ι' : B ⥤ N` be additive and `ℂ`-linear braided functors into braided `ℂ`-linear monoidal
categories whose tensor products are bilinear, where `M` has binary biproducts.  Then `(M, ι)`
and `(N, ι')` are equivalent extensions exactly when there are a braided monoidal functor
`F : M ⥤ N` that is an equivalence of categories and a monoidal natural isomorphism
`ι ⋙ F ≅ ι'`: such an `F` is additive and `ℂ`-linear. -/
theorem isEquivalentExtension_iff_exists_braided_equivalence {B : Type u₁} [Category.{v₁} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [MonoidalPreadditive M] [MonoidalLinear ℂ M] [HasBinaryBiproducts M] {N : Type u₃}
    [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N] [BraidedCategory N]
    [MonoidalPreadditive N] [MonoidalLinear ℂ N] (ι : B ⥤ M) [ι.Braided] [ι.Additive]
    [ι.Linear ℂ] (ι' : B ⥤ N) [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ] :
    IsEquivalentExtension ι ι' ↔ ∃ (F : M ⥤ N) (_ : F.Braided),
      F.IsEquivalence ∧ ∃ e : ι ⋙ F ≅ ι', NatTrans.IsMonoidal e.hom := by
  constructor
  · rintro ⟨F, hF, hEq, -, -, e, he⟩
    exact ⟨F, hF, hEq, e, he⟩
  · rintro ⟨F, hF, hEq, e, he⟩
    have hAdd : F.Additive := F.additive_of_isEquivalence
    exact ⟨F, hF, hEq, hAdd, Functor.linear_of_comp_iso ι ι' F e, e, he⟩

/-- **Equivalence of modular extensions without the linearity clauses.**  Two modular
extensions `(M, ι)` and `(N, ι')` of `B` are equivalent extensions exactly when there are a
braided monoidal functor `F : M ⥤ N` that is an equivalence of categories and a monoidal
natural isomorphism `ι ⋙ F ≅ ι'`. -/
theorem ModularExtension.isEquivalentExtension_iff_exists_braided_equivalence {B : Type u₁}
    [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    (E₁ E₂ : ModularExtension B) :
    IsEquivalentExtension E₁.ι E₂.ι ↔ ∃ (F : E₁.carrier ⥤ E₂.carrier) (_ : F.Braided),
      F.IsEquivalence ∧ ∃ e : E₁.ι ⋙ F ≅ E₂.ι, NatTrans.IsMonoidal e.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E₁.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E₁.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E₂.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E₂.carrier)
  have := E₁.isMinimalExtension.additive
  have := E₁.isMinimalExtension.linear
  have := E₂.isMinimalExtension.additive
  have := E₂.isMinimalExtension.linear
  have : HasFiniteBiproducts E₁.carrier := IsLocallyFinite.hasFiniteBiproducts ℂ E₁.carrier
  have : HasBinaryBiproducts E₁.carrier := hasBinaryBiproducts_of_finite_biproducts _
  exact TensorCat.isEquivalentExtension_iff_exists_braided_equivalence E₁.ι E₂.ι

end TensorCat
