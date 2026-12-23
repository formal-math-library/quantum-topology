/-
The regular module category of a fusion category: it is indecomposable, and its normalised
Frobenius–Perron dimension is the Frobenius–Perron dimension of objects.
-/
import Canon.Lemmas.TensorCat.StrongFrobenius.Dimension

/-!
# The regular module category of a fusion category

A fusion category `C` acts on itself by its tensor product.

* `TensorCat.isIndecomposableAction_regular`: this module category is indecomposable, since the
  unit object is simple and every object is the product of itself with the unit object.
* `TensorCat.isNormalizedFPdim_regular`: the Frobenius–Perron dimension of objects is a
  normalised Frobenius–Perron dimension on it.
* `TensorCat.IsNormalizedFPdim.eq_FPdim_regular`: it is the only one.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v u

section Indecomposable

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- The regular module category of a fusion category is indecomposable: in a decomposition
into two module subcategories the simple unit object lies, up to isomorphism, in one of them,
and then so does every object, being its own product with the unit object. -/
theorem isIndecomposableAction_regular : IsIndecomposableAction C C :=
  ⟨⟨𝟙_ C, @Simple.not_isZero _ _ _ _ (IsFusion.simple_unit k C)⟩,
    fun P Q hP hQ hdec hPQ hQP =>
      isZero_or_isZero_of_regular_decomposition k C P Q hP hQ (hdec (𝟙_ C)) hPQ hQP⟩

end Indecomposable

section Dimension

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- On the regular module category of a fusion category, the Frobenius–Perron dimension of
objects is a normalised Frobenius–Perron dimension. -/
theorem isNormalizedFPdim_regular : IsNormalizedFPdim k C C (FPdim : C → ℝ) :=
  IsNormalizedFPdim.intro (fun m hm => FPdim_pos_of_simple k m hm)
    (fun _ _ b hb => FPdim_bicone k b hb) (fun X m => FrobeniusPerron.FPdim_tensor k X m) rfl

variable {k C} in
/-- On the regular module category of a fusion category the normalised Frobenius–Perron
dimension is unique: it is the Frobenius–Perron dimension of objects. Indeed
`d X = FPdim X * d 𝟙`, and the normalisation gives `d 𝟙 = 1`. -/
theorem IsNormalizedFPdim.eq_FPdim_regular {d : C → ℝ} (h : IsNormalizedFPdim k C C d) (X : C) :
    d X = FPdim X := by
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hX : ∀ Y : C, d Y = FPdim Y * d (𝟙_ C) := fun Y => by
    rw [← h.actionObj Y (𝟙_ C)]
    exact h.eq_of_iso (ρ_ Y)
  have h1 : 0 < d (𝟙_ C) := h.pos _ hunit
  have hsum : (∑ᶠ a : SimpleClass C, FPdim a.out ^ 2) * d (𝟙_ C) ^ 2 = FPdimCat k C := by
    rw [← h.sum_sq, finsum_mul]
    exact finsum_congr fun a => by rw [hX a.out, mul_pow]
  have hpos : 0 < FPdimCat k C := FPdimCat_pos k C
  have hd : d (𝟙_ C) ^ 2 = 1 := by
    have : FPdimCat k C * d (𝟙_ C) ^ 2 = FPdimCat k C := hsum
    exact mul_left_cancel₀ hpos.ne' (by rw [this, mul_one])
  have hd1 : d (𝟙_ C) = 1 := by nlinarith
  rw [hX X, hd1, mul_one]

end Dimension

end TensorCat
