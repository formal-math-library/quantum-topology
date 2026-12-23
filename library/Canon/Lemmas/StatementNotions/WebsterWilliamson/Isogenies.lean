import Canon.AlgebraicGeometry.Perverse.Adic.Sheaf
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Isogenies

An additive functor preserves isogenies. The isogenies of a triangulated category are the morphisms
whose cones are killed by a power of `ℓ`.

## Main results

* `WebsterWilliamson.isogenies_comp`, `WebsterWilliamson.isogenies_map`
* `WebsterWilliamson.ObjectProperty.trW_primaryTorsion`: the cones of the isogenies.
-/

open CategoryTheory Limits Pretriangulated

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] {ℓ : ℕ}

open MorphismProperty in
theorem isogenies_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : isogenies C ℓ f)
    (hg : isogenies C ℓ g) : isogenies C ℓ (f ≫ g) := by
  obtain ⟨f', m, h₁, h₂⟩ := hf
  obtain ⟨g', n, h₃, h₄⟩ := hg
  refine ⟨g' ≫ f', n + m, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% h₃, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, h₁, smul_smul, pow_add]
  · rw [Category.assoc, reassoc_of% h₂, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, h₄, smul_smul, add_comm, pow_add]

open MorphismProperty in
/-- An additive functor preserves isogenies. -/
theorem isogenies_map {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive] {X Y : C}
    {f : X ⟶ Y} (hf : isogenies C ℓ f) : isogenies D ℓ (G.map f) := by
  obtain ⟨g, n, h₁, h₂⟩ := hf
  exact ⟨G.map g, n, by rw [← G.map_comp, h₁, G.map_nsmul, G.map_id],
    by rw [← G.map_comp, h₂, G.map_nsmul, G.map_id]⟩

variable (C ℓ) in
/-- The objects that a power of `ℓ` kills. -/
def ObjectProperty.primaryTorsion : ObjectProperty C :=
  fun X ↦ ∃ n : ℕ, ℓ ^ n • 𝟙 X = 0

theorem comp_nsmul_id_eq_zero {X Y : C} {n : ℕ} (h : n • 𝟙 X = 0) (f : X ⟶ Y) :
    f ≫ (n • 𝟙 Y) = 0 := by
  rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp f, ← Preadditive.nsmul_comp, h,
    zero_comp]

instance : (ObjectProperty.primaryTorsion C ℓ).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨n, hn⟩ ↦ ⟨n, by simpa using congr(e.inv ≫ $hn ≫ e.hom)⟩

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

open ZeroObject in
instance : (ObjectProperty.primaryTorsion C ℓ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, 0, (isZero_zero C).eq_of_src _ _⟩
  isStableUnderShiftBy a := ⟨fun X ⟨n, hn⟩ ↦ ⟨n, by simpa using congr((shiftFunctor C a).map $hn)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by
    have h₁ : (ℓ ^ n • 𝟙 T.obj₂) ≫ T.mor₂ = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id T.mor₂,
        ← Preadditive.comp_nsmul, hn, comp_zero]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT _ h₁
    have h₂ := congr(ℓ ^ m • $hg)
    rw [smul_smul, ← pow_add, ← Preadditive.comp_nsmul] at h₂
    rw [h₂, ← Category.id_comp T.mor₁, ← Preadditive.nsmul_comp, hm, zero_comp, comp_zero]⟩

/-- The isogenies are the morphisms whose cones are killed by a power of `ℓ`. -/
theorem ObjectProperty.trW_primaryTorsion :
    (ObjectProperty.primaryTorsion C ℓ).trW = MorphismProperty.isogenies C ℓ := by
  ext X Y f
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ((ObjectProperty.primaryTorsion C ℓ).trW_iff_of_distinguished _ hT).trans ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    change ℓ ^ n • 𝟙 Z = 0 at hn
    have h₁ : (ℓ ^ n • 𝟙 Y) ≫ g = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id g,
        ← Preadditive.comp_nsmul, hn, comp_zero]
    have hn' : ℓ ^ n • 𝟙 (Z⟦(-1 : ℤ)⟧) = 0 := by
      simpa using congr((shiftFunctor C (-1 : ℤ)).map $hn)
    have h₂ : (Triangle.mk f g h).invRotate.mor₁ ≫ (ℓ ^ n • 𝟙 X) = 0 := comp_nsmul_id_eq_zero hn' _
    obtain ⟨u, hu⟩ : ∃ u : Y ⟶ X, ℓ ^ n • 𝟙 Y = u ≫ f := Triangle.coyoneda_exact₂ _ hT _ h₁
    obtain ⟨v, hv⟩ : ∃ v : Y ⟶ X, ℓ ^ n • 𝟙 X = f ≫ v :=
      Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _ h₂
    refine ⟨ℓ ^ n • u, n + n, ?_, ?_⟩
    · have huv : ℓ ^ n • u = ℓ ^ n • v := by
        rw [← Category.comp_id u, ← Preadditive.comp_nsmul, hv, ← Category.assoc, ← hu,
          Preadditive.nsmul_comp, Category.id_comp]
      rw [huv, Preadditive.comp_nsmul, ← hv, smul_smul, pow_add]
    · rw [Preadditive.nsmul_comp, ← hu, smul_smul, pow_add]
  · rintro ⟨u, n, h₁, h₂⟩
    refine ⟨n + n, ?_⟩
    change ℓ ^ (n + n) • 𝟙 Z = 0
    have h₃ : ℓ ^ n • g = 0 := by
      rw [← Category.id_comp g, ← Preadditive.nsmul_comp, ← h₂, Category.assoc, hfg, comp_zero]
    have h₄ : (ℓ ^ n • 𝟙 Z) ≫ h = 0 := by
      have : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id h,
        ← CategoryTheory.Functor.map_id, ← Preadditive.comp_nsmul, ← Functor.map_nsmul, ← h₁,
        Functor.map_comp, reassoc_of% this, zero_comp]
    obtain ⟨v, hv⟩ : ∃ v : Z ⟶ Y, ℓ ^ n • 𝟙 Z = v ≫ g := Triangle.coyoneda_exact₃ _ hT _ h₄
    rw [pow_add, mul_smul, hv, ← Preadditive.comp_nsmul, h₃, comp_zero]

end WebsterWilliamson
