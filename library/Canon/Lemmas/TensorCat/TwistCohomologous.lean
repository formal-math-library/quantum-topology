/-
Twists of a graded linear monoidal category by cohomologous 3-cocycles are tensor equivalent.
-/
import Canon.TensorCat.CocycleTwist
import Canon.Lemmas.TensorCat.CoboundaryTwist
import Canon.Lemmas.TensorCat.Functor
import Mathlib.Tactic.Abel

/-!
# Twists by cohomologous cocycles

Let `C` be a `k`-linear monoidal category graded by a group `G`, and let `ω`, `ω'` be 3-cocycles
on `G` with values in `kˣ` that differ by the coboundary of a 2-cochain `ψ`:
`ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c`.

* `TensorCat.Grading.Twist.comparison`: the identity of `C`, read as a functor from the twist by
  `ω` to the twist by `ω'`; it is additive, linear and an equivalence of categories.
* `TensorCat.Grading.Twist.comparisonCoreMonoidal`: its monoidal structure, which multiplies the
  tensor product of the parts of degrees `a`, `b` by `ψ a b` and the unit object by `(ψ 1 1)⁻¹`.
* `TensorCat.Grading.Twist.isTensorEquivalent_of_cohomologous`: over a field, the two twists are
  tensor equivalent.
* `TensorCat.Grading.Twist.exists_isNormalized_isTensorEquivalent`: every twist is tensor
  equivalent to the twist by a normalized cocycle.
-/

namespace TensorCat

namespace Grading

namespace Twist

open CategoryTheory MonoidalCategory groupCohomology

universe w' w v u

section Comparison

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) (ω ω' : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) (hω' : IsMulCocycle₃B ω')

/-- The identity of `C`, read as a functor from the twist of `C` by `ω` to its twist by `ω'`. -/
noncomputable def comparison : (γ.Twist ω hω).1 ⥤ (γ.Twist ω' hω').1 where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `comparison` is additive. -/
instance comparison_additive : (comparison γ ω ω' hω hω').Additive where
  map_add := rfl

/-- The functor `comparison` is linear over `k`. -/
instance comparison_linear : (comparison γ ω ω' hω hω').Linear k where
  map_smul _ _ := rfl

/-- The functor `comparison` is an equivalence of categories. -/
instance comparison_isEquivalence : (comparison γ ω ω' hω hω').IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩

omit [DecidableEq G] in
variable {ω ω'} in
/-- The unit scalars of two cohomologous cocycles on the left: `(ω' 1 1 a)⁻¹` is
`(ψ 1 1)⁻¹ * (ψ 1 a * (ω 1 1 a)⁻¹)`. -/
theorem val_inv_one_one_of_cohomologous (ψ : G → G → kˣ)
    (h : ∀ a b c : G, ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c) (a : G) :
    (((ω' 1 1 a)⁻¹ : kˣ) : k) =
      (((ψ 1 1)⁻¹ : kˣ) : k) * ((ψ 1 a : k) * (((ω 1 1 a)⁻¹ : kˣ) : k)) := by
  have h1 := h 1 1 a
  rw [one_mul, one_mul] at h1
  have h2 : ω' 1 1 a = ω 1 1 a * ψ 1 1 * (ψ 1 a)⁻¹ := by
    rw [← mul_right_cancel h1, mul_inv_cancel_right]
  rw [h2, ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_left_comm]

omit [DecidableEq G] in
variable {ω ω'} in
/-- The unit scalars of two cohomologous cocycles on the right: `ω' a 1 1` is
`(ψ 1 1)⁻¹ * (ψ a 1 * ω a 1 1)`. -/
theorem val_one_one_of_cohomologous (ψ : G → G → kˣ)
    (h : ∀ a b c : G, ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c) (a : G) :
    (ω' a 1 1 : k) = (((ψ 1 1)⁻¹ : kˣ) : k) * ((ψ a 1 : k) * (ω a 1 1 : k)) := by
  have h1 := h a 1 1
  rw [mul_one, mul_one] at h1
  have h2 : ω' a 1 1 = ω a 1 1 * ψ a 1 * (ψ 1 1)⁻¹ := by
    have h3 : ω' a 1 1 * ψ 1 1 = ω a 1 1 * ψ a 1 := mul_right_cancel h1
    rw [← h3, mul_inv_cancel_right]
  rw [h2, ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [mul_comm, mul_comm (ω a 1 1)]

/-- The monoidal structure of the comparison functor between the twists by two cocycles `ω`,
`ω'` that differ by the coboundary of `ψ`: the tensor product of the parts of degrees `a`, `b` is
multiplied by `ψ a b`, and the unit object by `(ψ 1 1)⁻¹`. -/
noncomputable def comparisonCoreMonoidal (ψ : G → G → kˣ)
    (h : ∀ a b c : G, ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c) :
    (comparison γ ω ω' hω hω').CoreMonoidal where
  εIso := Twist.scalarIso (ψ 1 1)⁻¹ (𝟙_ C)
  μIso X Y := Twist.scale₂Iso γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ψ X Y
  μIso_hom_natural_left f X' :=
    Twist.whiskerRight_comp_scale₂ γ.proj γ.degrees (proj_naturality γ) (proj_comp_proj γ)
      (sum_degrees_proj γ) (fun a b => (ψ a b : k)) f X'
  μIso_hom_natural_right X' f :=
    Twist.whiskerLeft_comp_scale₂ γ.proj γ.degrees (proj_naturality γ) (proj_comp_proj γ)
      (sum_degrees_proj γ) (fun a b => (ψ a b : k)) X' f
  associativity X Y Z :=
    Twist.scale₂_associativity γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ)
      (tensorHom_proj_comp_proj γ) ω ω' (fun a b => (ψ a b : k)) (fun a b c => by
        have h1 := congrArg Units.val (h a b c)
        simp only [Units.val_mul] at h1
        rw [← mul_assoc, h1, mul_comm (ω a b c : k), mul_assoc, mul_comm (ω a b c : k)]) X Y Z
  left_unitality X :=
    Twist.scale₂_left_unitality γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ)
      (proj_one_unit γ) _ _ _ (fun a b => (ψ a b : k))
      (val_inv_one_one_of_cohomologous ψ h) X
  right_unitality X :=
    Twist.scale₂_right_unitality γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ)
      (proj_one_unit γ) _ _ _ (fun a b => (ψ a b : k)) (val_one_one_of_cohomologous ψ h) X

end Comparison

section Field

variable {k : Type w'} [Field k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) {ω ω' : G → G → G → kˣ} (hω : IsMulCocycle₃B ω) (hω' : IsMulCocycle₃B ω')

/-- Cohomologous cocycles give tensor equivalent twists: if the 3-cocycles `ω` and `ω'` differ
by the coboundary of a 2-cochain `ψ`, then the twists of `C` by `ω` and by `ω'` are tensor
equivalent. -/
theorem isTensorEquivalent_of_cohomologous (ψ : G → G → kˣ)
    (h : ∀ a b c : G, ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c) :
    IsTensorEquivalent k (γ.Twist ω hω).1 (γ.Twist ω' hω').1 :=
  letI := (comparisonCoreMonoidal γ ω ω' hω hω' ψ h).toMonoidal
  ⟨comparison γ ω ω' hω hω', (comparisonCoreMonoidal γ ω ω' hω hω' ψ h).toMonoidal,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- Every twist is tensor equivalent to the twist by a normalized cocycle: the cocycle `ω`
divided by the coboundary of `(x, y) ↦ (ω x 1 1)⁻¹ * ω 1 1 y`. -/
theorem exists_isNormalized_isTensorEquivalent :
    ∃ (ω' : G → G → G → kˣ) (hω' : IsNormalizedMulCocycle₃ ω'),
      IsTensorEquivalent k (γ.Twist ω hω).1 (γ.Twist ω' hω'.1).1 := by
  let ψ : G → G → kˣ := fun x y => (ω x 1 1)⁻¹ * ω 1 1 y
  have hd : IsMulCocycle₃B
      (fun a b c => ψ a b * ψ (a * b) c * (ψ b c)⁻¹ * (ψ a (b * c))⁻¹) := by
    intro a b c d
    simp only [mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hω' : IsNormalizedMulCocycle₃
      (ω * fun a b c => ψ a b * ψ (a * b) c * (ψ b c)⁻¹ * (ψ a (b * c))⁻¹) := by
    refine ⟨hω.mul hd, fun g h => ?_⟩
    simp only [Pi.mul_apply, ψ, mul_one, one_mul, hω.map_one_mid g h, hω.map_one_one_one,
      inv_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  refine ⟨_, hω', isTensorEquivalent_of_cohomologous γ hω hω'.1 ψ fun a b c => ?_⟩
  simp only [Pi.mul_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end Field

end Twist

end Grading

end TensorCat
