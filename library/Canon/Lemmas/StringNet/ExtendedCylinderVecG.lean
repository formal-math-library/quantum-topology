import Canon.Lemmas.StringNet.ExtendedCylinderUnit
import Canon.Lemmas.StringNet.VecGWeights
import Canon.Lemmas.StringNet.VecGWord
import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Mathlib.RingTheory.IntegralDomain

/-!
# Half-braidings of the unit object of graded vector spaces and state sums

A character `χ` of a group `G` gives a half-braiding on the unit object of the category
`Vec_G^ω` of graded vector spaces: the unit isomorphisms times `χ g` on the objects of degree
`g` (`TensorCat.VecG.exists_halfBraiding_unit`). This file gives the scalars by which such a
half-braiding crosses the duals of the chosen simple objects, and the sums of these scalars,
for the values of state sums over cylinders of extended surfaces.

## Main statements

* `TensorCat.VecG.isCrossScalar_of_single`: the scalar of the crossing at the dual of a chosen
  simple object.
* `TensorCat.VecG.mean_character_mul`: the mean of the product of two characters over a finite
  group is `1` if the product is trivial and `0` otherwise.
-/

universe v u

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory StringNet

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The sum of a function of the degree over the classes of simple objects of `Vec_G^ω` is the
sum over the group. -/
theorem finsum_classDeg (f : G → k) :
    ∑ᶠ i : SimpleClass (VecG k ω), f (classDeg k ω i) = ∑ᶠ g : G, f g :=
  finsum_comp_equiv (simpleClassEquiv k ω).symm (f := f)

/-- A half-braiding of the unit object that is `χ g` times the unit isomorphisms on the
one-dimensional object of degree `g`, for all `g`, crosses the dual of the chosen simple object
of degree `g` by the scalar `(χ g⁻¹)⁻¹`. -/
theorem isCrossScalar_of_single (χ : G → kˣ) (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (i : SimpleClass (VecG k ω)) :
    IsCrossScalar k (some β) ((i.out)ᘁ) ((((χ (classDeg k ω i)⁻¹)⁻¹ : kˣ) : k)) := by
  obtain ⟨e⟩ := nonempty_signed_out_iso_single false i
  have e' : (i.out)ᘁ ≅ single k ω (classDeg k ω i)⁻¹ := e
  exact halfBraiding_unit_inv_of_iso_single β (hβ _) e'

variable [Finite G]

/-- The sum of the values of a character of a finite group that is not trivial is zero. -/
theorem finsum_character (χ : G →* kˣ) (hχ : χ ≠ 1) : ∑ᶠ g : G, ((χ g : kˣ) : k) = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype]
  refine sum_hom_units_eq_zero ((Units.coeHom k).comp χ) fun h => hχ ?_
  ext g
  exact congrArg (fun f : G →* k => f g) h

/-- The mean over a finite group of the product of two characters is `1` if the product is
trivial and `0` otherwise. -/
theorem mean_character_mul [CharZero k] (χ₀ χ₁ : G →* kˣ) :
    (χ₀ * χ₁ = 1 → (Nat.card G : k)⁻¹ * ∑ᶠ g : G, ((χ₀ g : kˣ) : k) * ((χ₁ g : kˣ) : k) = 1) ∧
      (χ₀ * χ₁ ≠ 1 → (Nat.card G : k)⁻¹ * ∑ᶠ g : G, ((χ₀ g : kˣ) : k) * ((χ₁ g : kˣ) : k) = 0) := by
  have hmul : ∀ g : G, ((χ₀ g : kˣ) : k) * ((χ₁ g : kˣ) : k) = (((χ₀ * χ₁) g : kˣ) : k) :=
    fun g => by rw [MonoidHom.mul_apply, Units.val_mul]
  simp only [hmul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let _ : Fintype G := Fintype.ofFinite G
    rw [h, finsum_eq_sum_of_fintype]
    simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_one, Nat.card_eq_fintype_card]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · rw [finsum_character _ h, mul_zero]

/-- The sum of the squares of the dimensions of the chosen simple objects of `Vec_G^ω` is the
order of `G`. -/
theorem finsum_scalarDim_sq :
    ∑ᶠ i : SimpleClass (VecG k ω), PivotalCategoryB.scalarDim k i.out ^ 2 = (Nat.card G : k) := by
  have hfin : Finite (SimpleClass (VecG k ω)) := Finite.of_equiv G (simpleClassEquiv k ω)
  let _ : Fintype (SimpleClass (VecG k ω)) := Fintype.ofFinite _
  simp only [scalarDim_simpleClass_out, one_pow]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    ← Nat.card_eq_fintype_card, Nat.card_congr (simpleClassEquiv k ω)]

end VecG

end TensorCat
