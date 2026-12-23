/-
Endomorphisms of the unit object in categories of finite dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.VecTensor
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Endomorphisms of the unit object of `FGModuleCat k`

The endomorphisms of the line in the category of finite dimensional vector spaces over a field
`k` are the multiples of the identity by the scalars of `k`, so this ring of endomorphisms has
no zero divisors. The identity of the unit object of a category of families of finite
dimensional vector spaces is not zero.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u

variable (k : Type u) [Field k]

/-- An endomorphism of the line is the multiple of the identity by its value at `1`. -/
theorem fgModuleCat_unit_end_eq_smul_id (φ : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    φ = (φ.hom.hom (1 : k) : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  ext
  change φ.hom.hom (1 : k) = φ.hom.hom (1 : k) • (1 : k)
  rw [smul_eq_mul, mul_one]

/-- The multiple of the identity of the line by a scalar `a` takes the value `a` at `1`. -/
theorem fgModuleCat_smul_id_unit_hom_one (a : k) :
    (a • 𝟙 (𝟙_ (FGModuleCat.{u} k))).hom.hom (1 : k) = a := by
  change a • (1 : k) = a
  rw [smul_eq_mul, mul_one]

/-- The multiples of the identity of the line determine the scalar. -/
theorem fgModuleCat_smul_id_unit_eq_iff (a b : k) :
    a • 𝟙 (𝟙_ (FGModuleCat.{u} k)) = b • 𝟙 (𝟙_ (FGModuleCat.{u} k)) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (fun g : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) => g.hom.hom (1 : k)) h
  simpa only [fgModuleCat_smul_id_unit_hom_one] using this

/-- The ring of endomorphisms of the line has no zero divisors. -/
theorem fgModuleCat_unit_end_eq_zero_or_eq_zero
    (e f : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) (h : e ≫ f = 0) : e = 0 ∨ f = 0 := by
  rw [fgModuleCat_unit_end_eq_smul_id k e, fgModuleCat_unit_end_eq_smul_id k f,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h
  have h0 : (e.hom.hom (1 : k) * f.hom.hom (1 : k) : k) = 0 :=
    (fgModuleCat_smul_id_unit_eq_iff k _ 0).1 (by rw [h, zero_smul])
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact Or.inl (by rw [fgModuleCat_unit_end_eq_smul_id k e, h1, zero_smul])
  · exact Or.inr (by rw [fgModuleCat_unit_end_eq_smul_id k f, h1, zero_smul])

/-- An idempotent endomorphism of the line is zero or the identity. -/
theorem fgModuleCat_unit_end_eq_zero_or_eq_id
    (e : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) (h : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h1 : e ≫ (𝟙 (𝟙_ (FGModuleCat.{u} k)) - e) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, h, sub_self]
  rcases fgModuleCat_unit_end_eq_zero_or_eq_zero k _ _ h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (sub_eq_zero.1 h2).symm

/-- The identity of the unit object of the category of families, indexed by a nonempty type,
of finite dimensional vector spaces is not zero. -/
theorem discreteFunctor_id_unit_ne_zero (J : Type u) [Nonempty J] :
    𝟙 (𝟙_ (Discrete J ⥤ FGModuleCat.{u} k)) ≠ 0 := by
  intro h
  obtain ⟨j⟩ := ‹Nonempty J›
  have h1 := congrArg (fun t : 𝟙_ (Discrete J ⥤ FGModuleCat.{u} k) ⟶
    𝟙_ (Discrete J ⥤ FGModuleCat.{u} k) => t.app ⟨j⟩) h
  exact fgModuleCat_id_unit_ne_zero k h1

end TensorCat
