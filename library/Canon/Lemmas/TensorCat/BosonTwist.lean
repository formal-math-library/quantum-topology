/-
The twist of an invertible object of order two.
-/
import Canon.Lemmas.ModularExtension.FermionTwist
import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra

/-!
# The twist of an object of order two, and of the algebra of a boson

In a braided fusion category with a ribbon structure `θ`, let `X` be an object with
`X ⊗ X ≅ 𝟙` whose braiding with itself is a scalar `c`.  Closing the inverse braiding removes a
kink at the cost of an inverse twist, so `c⁻¹ (dim X)² = θ_X⁻¹ dim X` with `(dim X)² = 1`: the
twist of `X` is `c` times its dimension.

* `TensorCat.IsRibbon.twistScalar_eq_mul_ribbonScalarDim`: the statement.
* `TensorCat.IsPositiveTwist.app_eq_smul_of_braiding_eq_smul`: for a ribbon structure with
  positive dimensions, the twist of `X` is `c`.
* `TensorCat.IsBosonSum.twist_app_eq_id`: a ribbon structure with positive dimensions is the
  identity on the algebra `𝟙 ⊕ X` of a boson `X` of order two.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Ribbon

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  [RightRigidCategory C]

/-- In a braided fusion category with a ribbon structure, an object `X` with `X ⊗ X ≅ 𝟙`
whose braiding with itself is the scalar `c` has a dimension of square `1`, and its twist is
`c` times its dimension. -/
theorem IsRibbon.twistScalar_eq_mul_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) {X : C}
    (e : X ⊗ X ≅ 𝟙_ C) {c : k} (hβ : (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    ribbonScalarDim k θ X ^ 2 = 1 ∧ twistScalar k θ X = c * ribbonScalarDim k θ X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hX : IsInvertible X := (exists_exactPairing_isIso_iff X).2 ⟨X, ⟨e⟩, ⟨e⟩⟩
  have hsX' : Simple (𝟙_ C ⊗ X) := hX.simple_tensor_right k (𝟙_ C)
  have hsX : Simple X := Simple.of_iso (λ_ X).symm
  have hbX := IsLocallyFinite.bijective_algebraMap_end k X
  have hb1 : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  -- the dimension of `X ⊗ X` is `1`, and it is the square of the dimension of `X`
  have hdXX : ribbonScalarDim k θ (X ⊗ X) = 1 := by
    rw [ribbonScalarDim_eq_of_iso k θ e, hR.1.ribbonScalarDim_unit k h1]
  have hd2 : ribbonScalarDim k θ X * ribbonScalarDim k θ X = 1 := by
    rw [← hR.1.ribbonScalarDim_tensor k hb1 X X, hdXX]
  -- the scalar `c` is not zero
  have hXX : 𝟙 (X ⊗ X) ≠ 0 := fun h0 => h1 (by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, h0, Limits.zero_comp, Limits.comp_zero])
  have hc : c ≠ 0 := fun h0 => hXX (by
    rw [← (β_ X X).hom_inv_id, hβ, h0, zero_smul, Limits.zero_comp])
  -- the inverse braiding is `c⁻¹`, and the inverse twist is the inverse scalar
  have hinv : (β_ X X).inv = c⁻¹ • 𝟙 (X ⊗ X) := by
    have h := (β_ X X).hom_inv_id
    rw [hβ, Linear.smul_comp, Category.id_comp] at h
    rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have ht := twistScalar_smul_id k θ hbX
  have ht0 := twistScalar_ne_zero k θ hbX
  have hθinv : θ.inv.app X = (twistScalar k θ X)⁻¹ • 𝟙 X := by
    have h := θ.hom_inv_id_app X
    simp only [Functor.id_obj] at h
    rw [← ht, Linear.smul_comp, Category.id_comp] at h
    rw [← h, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  -- closing the inverse braiding removes a kink at the cost of an inverse twist
  have htr := hR.ribbonTrace_braiding_inv_self X
  rw [hinv, hθinv, ribbonTrace_smul, ribbonTrace_smul] at htr
  have hsc := congrArg (endScalar k) htr
  rw [endScalar_smul hb1, endScalar_smul hb1] at hsc
  change c⁻¹ * ribbonScalarDim k θ (X ⊗ X) = (twistScalar k θ X)⁻¹ * ribbonScalarDim k θ X
    at hsc
  rw [hdXX, mul_one] at hsc
  refine ⟨by rw [sq, hd2], ?_⟩
  have h2 : twistScalar k θ X * c⁻¹ = ribbonScalarDim k θ X := by
    rw [hsc, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  rw [← h2, mul_comm c, mul_assoc, inv_mul_cancel₀ hc, mul_one]

end Ribbon

section Positive

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- For a ribbon structure with positive dimensions, the twist of an object `X` with
`X ⊗ X ≅ 𝟙` whose braiding with itself is the scalar `c` is the scalar `c`. -/
theorem IsPositiveTwist.app_eq_smul_of_braiding_eq_smul {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) {X : C} (e : X ⊗ X ≅ 𝟙_ C) {c : ℂ}
    (hβ : (β_ X X).hom = c • 𝟙 (X ⊗ X)) : θ.hom.app X = c • 𝟙 X := by
  have hF : IsFusion ℂ C := hθ.1.1
  obtain ⟨hd, ht⟩ := hθ.1.2.twistScalar_eq_mul_ribbonScalarDim ℂ e hβ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hX : IsInvertible X := (exists_exactPairing_isIso_iff X).2 ⟨X, ⟨e⟩, ⟨e⟩⟩
  have hsX' : Simple (𝟙_ C ⊗ X) := hX.simple_tensor_right ℂ (𝟙_ C)
  have hsX : Simple X := Simple.of_iso (λ_ X).symm
  obtain ⟨r, hr, hdr⟩ := ((isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).1 hθ).2 X hsX
  have hr1 : r = 1 := by
    have h2 : ((r ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← hdr, RingHom.id_apply, hd, Complex.ofReal_one]
    have h3 : r ^ 2 = 1 := Complex.ofReal_injective h2
    nlinarith
  have hd1 : ribbonScalarDim ℂ θ X = 1 := by
    rw [← RingHom.id_apply (ribbonScalarDim ℂ θ X), hdr, hr1, Complex.ofReal_one]
  have hbX := IsLocallyFinite.bijective_algebraMap_end ℂ X
  rw [← twistScalar_smul_id ℂ θ hbX, ht, hd1, mul_one]

open MonObj in
/-- A ribbon structure with positive dimensions is the identity on the algebra `𝟙 ⊕ X` of an
object `X` with `X ⊗ X ≅ 𝟙` whose braiding with itself is the identity. -/
theorem IsBosonSum.twist_app_eq_id {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    {A : C} [MonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X} {ε : X ⊗ X ≅ 𝟙_ C}
    (h : IsBosonSum A r p q ε) (hβ : (β_ X X).hom = 𝟙 (X ⊗ X)) : θ.hom.app A = 𝟙 A := by
  have hX : θ.hom.app X = 𝟙 X := by
    rw [hθ.app_eq_smul_of_braiding_eq_smul ε (c := 1) (by rw [hβ, one_smul]), one_smul]
  have h1 : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := hθ.1.2.1.app_unit
  have hη : η[A] ≫ θ.hom.app A = η[A] := by
    have := θ.hom.naturality η[A]
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [this, h1, Category.id_comp]
  have hr : r ≫ θ.hom.app A = r := by
    have := θ.hom.naturality r
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [this, hX, Category.id_comp]
  calc θ.hom.app A = (p ≫ η[A] + q ≫ r) ≫ θ.hom.app A := by
        rw [h.total]
        exact (Category.id_comp _).symm
    _ = 𝟙 A := by rw [Preadditive.add_comp, Category.assoc, Category.assoc, hη, hr, h.total]

end Positive

end TensorCat
