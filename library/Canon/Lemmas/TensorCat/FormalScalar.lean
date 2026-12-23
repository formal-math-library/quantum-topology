/-
Scalar series in the formal extension of a linear category.
-/
import Canon.Lemmas.TensorCat.FormalExt
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Scalar series in the formal extension of a linear category

For a `K`-linear category `C`, a power series `a = ∑ aₙ xⁿ` over `K` gives the series
`∑ (aₙ • 𝟙) xⁿ` of endomorphisms of each object of `TensorCat.FormalExt C`
(`TensorCat.FormalExt.scalar`).  These series are central, multiply as the power series do,
and are preserved by the coefficientwise whiskerings; composing with them is the Cauchy
product action of `K[[x]]` on series of morphisms.
-/

namespace TensorCat

namespace FormalExt

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Scalar

variable (K : Type w) [CommRing K] [Linear K C]

/-- The power series `a = ∑ aₙ xⁿ` over `K` as the series `∑ (aₙ • 𝟙) xⁿ` of endomorphisms of
an object of the formal extension. -/
noncomputable def scalar (a : PowerSeries K) (X : FormalExt C) : X ⟶ X :=
  fun n => PowerSeries.coeff n a • 𝟙 X.as

variable {K}

/-- The coefficients of a scalar series. -/
theorem scalar_apply (a : PowerSeries K) (X : FormalExt C) (n : ℕ) :
    scalar K a X n = PowerSeries.coeff n a • 𝟙 X.as := rfl

/-- Composing with a scalar series on the left: the Cauchy product with the scalars. -/
theorem scalar_comp_apply (a : PowerSeries K) {X Y : FormalExt C} (f : X ⟶ Y) (n : ℕ) :
    (scalar K a X ≫ f) n = ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • f p.2 := by
  rw [comp_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [scalar_apply, Linear.smul_comp, Category.id_comp]

/-- Composing with a scalar series on the right: the Cauchy product with the scalars. -/
theorem comp_scalar_apply (a : PowerSeries K) {X Y : FormalExt C} (f : X ⟶ Y) (n : ℕ) :
    (f ≫ scalar K a Y) n = ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • f p.2 := by
  rw [comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [scalar_apply, Linear.comp_smul, Category.comp_id]

/-- The scalar series are central: they commute with every series of morphisms. -/
theorem scalar_comp (a : PowerSeries K) {X Y : FormalExt C} (f : X ⟶ Y) :
    scalar K a X ≫ f = f ≫ scalar K a Y :=
  hom_ext fun n => (scalar_comp_apply a f n).trans (comp_scalar_apply a f n).symm

/-- The scalar series of the power series `1` is the identity. -/
theorem scalar_one (X : FormalExt C) : scalar K (1 : PowerSeries K) X = 𝟙 X := by
  apply hom_ext
  intro n
  rw [scalar_apply, id_apply, PowerSeries.coeff_one]
  by_cases h : n = 0 <;> simp [h]

/-- The scalar series of a product of power series is the composite of the scalar series. -/
theorem scalar_mul (a b : PowerSeries K) (X : FormalExt C) :
    scalar K (a * b) X = scalar K a X ≫ scalar K b X := by
  apply hom_ext
  intro n
  rw [scalar_comp_apply, scalar_apply, PowerSeries.coeff_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p _
  rw [scalar_apply, smul_smul]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Tensoring a scalar series with an object on the left gives the scalar series. -/
theorem whiskerLeft_scalar (X : C) (a : PowerSeries K) (Y : C) :
    whiskerLeft X (scalar K a (of Y)) = scalar K a (of (X ⊗ Y)) := by
  apply hom_ext
  intro n
  change X ◁ (PowerSeries.coeff n a • 𝟙 Y) = PowerSeries.coeff n a • 𝟙 (X ⊗ Y)
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]

/-- Tensoring a scalar series with an object on the right gives the scalar series. -/
theorem whiskerRight_scalar (a : PowerSeries K) (X Y : C) :
    whiskerRight (scalar K a (of X)) Y = scalar K a (of (X ⊗ Y)) := by
  apply hom_ext
  intro n
  change (PowerSeries.coeff n a • 𝟙 X) ▷ Y = PowerSeries.coeff n a • 𝟙 (X ⊗ Y)
  rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight]

end Scalar

end FormalExt

end TensorCat
