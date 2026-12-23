/-
Inversion of the scalars of a pointed category: a monoidal equivalence that need not be additive.
-/
import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Inversion of scalars on pointed categories

On the pointed category of a bicharacter over a field, `f ↦ f⁻¹` on scalars is multiplicative,
so it gives a monoidal equivalence `TensorCat.Pointed.invScalars b`. In characteristic two it
commutes with the scalars of `ZMod 2`, and over `RatFunc (ZMod 2)` it is not additive.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} [AddCommGroup G] {K : Type v} [Field K]

/-- The endofunctor of a pointed category that keeps the objects and inverts the non-zero
scalars of morphisms. -/
def invScalars (b : Bicharacter G K) : Pointed b ⥤ Pointed b where
  obj x := x
  map f := ⟨(Pointed.scalar f)⁻¹, fun h => by rw [Pointed.scalar_eq_zero f h, inv_zero]⟩
  map_id _ := Pointed.hom_ext inv_one
  map_comp _ _ := Pointed.hom_ext (mul_inv _ _)

/-- Inversion of scalars is multiplicative, so the functor is monoidal with identity structure
morphisms. -/
instance invScalarsMonoidal (b : Bicharacter G K) : (invScalars b).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f _ => Pointed.hom_ext (by
        show (Pointed.scalar f)⁻¹ * 1 = 1 * (Pointed.scalar f)⁻¹; ring)
      μIso_hom_natural_right := fun _ f => Pointed.hom_ext (by
        show (Pointed.scalar f)⁻¹ * 1 = 1 * (Pointed.scalar f)⁻¹; ring)
      associativity := fun _ _ _ => Pointed.hom_ext (by
        show (1:K) * (1 * (1:K)⁻¹) = 1 * (1 * 1); simp)
      left_unitality := fun _ => Pointed.hom_ext (by
        show (1:K) = 1 * (1 * (1:K)⁻¹); simp)
      right_unitality := fun _ => Pointed.hom_ext (by
        show (1:K) = 1 * (1 * (1:K)⁻¹); simp) }

/-- Inversion of scalars is an equivalence of categories: it is its own inverse. -/
theorem invScalars_isEquivalence (b : Bicharacter G K) : (invScalars b).IsEquivalence :=
  { faithful := ⟨fun h => Pointed.hom_ext (inv_injective (congrArg Pointed.scalar h))⟩
    full := ⟨fun {x y} f => ⟨⟨(Pointed.scalar f)⁻¹, fun h => by
      rw [Pointed.scalar_eq_zero f h, inv_zero]⟩, Pointed.hom_ext (inv_inv (Pointed.scalar f))⟩⟩
    essSurj := ⟨fun y => ⟨y, ⟨Iso.refl _⟩⟩⟩ }

/-- A pointed category over a field of characteristic two is linear over the field with two
elements. It is not an instance: the category is already linear over its own scalars. -/
@[instance_reducible]
def linearZModTwo [Algebra (ZMod 2) K] (b : Bicharacter G K) : Linear (ZMod 2) (Pointed b) where
  homModule x y := (Pointed.scalar_injective x y).module (ZMod 2)
    { toFun := Pointed.scalar, map_zero' := rfl, map_add' := fun _ _ => rfl } (fun _ _ => rfl)
  smul_comp _ _ _ _ _ _ := Pointed.hom_ext (smul_mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := Pointed.hom_ext (mul_smul_comm _ _ _)

/-- Inversion of scalars commutes with the scalars of the field with two elements. -/
theorem invScalars_linear_zmod_two [Algebra (ZMod 2) K] (b : Bicharacter G K) :
    letI := linearZModTwo b
    (invScalars b).Linear (ZMod 2) :=
  letI := linearZModTwo b
  ⟨fun {x y} f a => Pointed.hom_ext (by
    change (a • Pointed.scalar f)⁻¹ = a • (Pointed.scalar f)⁻¹
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · simp
    · simp)⟩

/-- Over the rational functions over `ZMod 2` inversion of scalars is not additive:
`1 / (1 + X)` differs from `1 + 1 / X`. -/
theorem not_additive_invScalars_ratFunc {G : Type u} [AddCommGroup G]
    (b : Bicharacter G (RatFunc (ZMod 2))) : ¬ (invScalars b).Additive := by
  intro h
  have e := congrArg Pointed.scalar ((invScalars b).map_add
    (f := Pointed.ofScalar (x := 𝟙_ (Pointed b)) (y := 𝟙_ (Pointed b)) 1 rfl)
    (g := Pointed.ofScalar RatFunc.X rfl))
  change ((1 + RatFunc.X : RatFunc (ZMod 2)))⁻¹ = (1 : RatFunc (ZMod 2))⁻¹ + RatFunc.X⁻¹ at e
  have hX : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
  by_cases h1 : (1 + RatFunc.X : RatFunc (ZMod 2)) = 0
  · have h4 := congrArg RatFunc.num (eq_neg_of_add_eq_zero_right h1)
    simp [RatFunc.num_X, CharTwo.neg_eq] at h4
    simpa using congrArg (fun p => Polynomial.coeff p 0) h4
  field_simp at e
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have h3 : RatFunc.X ^ 2 + RatFunc.X + 1 = (0 : RatFunc (ZMod 2)) := by linear_combination -e
  rw [← RatFunc.algebraMap_X,
    ← map_one (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))), ← map_pow, ← map_add,
    ← map_add, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h3
  simpa using congrArg (fun p => Polynomial.coeff p 0) h3

end Pointed

end TensorCat
