/-
A linear structure on the representations of the group of order two for which the tensor
product is additive but not linear.
-/
import Canon.Lemmas.TensorCat.SignRep
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Scalars acting through the parity of a representation

On the finite-dimensional complex representations of the group `ℤˣ` of order two, the element
`-1` acts on every object by an involution that commutes with all morphisms. Letting a complex
number `a` act on morphisms as `a` on the part where `-1` acts trivially, and as the complex
conjugate of `a` on the part where `-1` acts by `-1`, gives a second linear structure over the
complex numbers, `TensorCat.parityLinear`, on the same additive monoidal category. For it the
morphism spaces are still finite dimensional (`TensorCat.parityLinear_finite_hom`) and the
endomorphisms of the unit object are still the scalars
(`TensorCat.parityLinear_unit_end_bijective`), but the tensor product is not linear: the
scalar `i` acts as `-i` on the identity of the sign line, and as `i` on the identity of its
tensor square (`TensorCat.parityLinear_not_monoidalLinear`).

Everything is stated over Mathlib alone.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section Ring

open scoped IsMulCommutative in
/-- For a commutative ring `A` with a ring homomorphism `ι` from the complex numbers and an
element `s` with `s * s = 1`, the map `a ↦ ι (re a) + ι (im a * i) * s` is a ring
homomorphism: it is `ι` on the summand of `A` where `s = 1`, and `ι` after complex
conjugation on the summand where `s = -1`. -/
def involutionTwist {A : Type*} [Ring A] [IsMulCommutative A] (ι : ℂ →+* A) (s : A)
    (hs : s * s = 1) : ℂ →+* A where
  toFun a := ι (a.re : ℂ) + ι (a.im * Complex.I) * s
  map_one' := by simp
  map_mul' a b := by
    have h : ∀ x y z w : A,
        (x + y * s) * (z + w * s) = (x * z + y * w) + (x * w + y * z) * s := by
      intro x y z w
      linear_combination (y * w) * hs
    rw [h, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
    congr 2
    · apply Complex.ext <;> simp [sub_eq_add_neg]
    · congr 1
      apply Complex.ext <;> simp
  map_zero' := by simp
  map_add' a b := by
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add, map_add, add_mul]
    ring

/-- The values of the twisted homomorphism: `a` goes to `ι (re a) + ι (im a * i) * s`. -/
theorem involutionTwist_apply {A : Type*} [Ring A] [IsMulCommutative A] (ι : ℂ →+* A) (s : A)
    (hs : s * s = 1) (a : ℂ) :
    involutionTwist ι s hs a = ι (a.re : ℂ) + ι (a.im * Complex.I) * s := rfl

/-- Two complex vector space structures on an additive group in which the real numbers act
alike are both finite dimensional as soon as one of them is. -/
theorem finite_of_real_smul_eq {H : Type*} [AddCommGroup H] (m₁ m₂ : Module ℂ H)
    (h : ∀ (r : ℝ) (f : H), (letI := m₂; (r : ℂ) • f) = (letI := m₁; (r : ℂ) • f))
    (hfin : @Module.Finite ℂ H _ _ m₁) : @Module.Finite ℂ H _ _ m₂ := by
  let mr : Module ℝ H := @Module.compHom ℂ ℝ H _ _ m₁ _ (algebraMap ℝ ℂ)
  have t₁ : @IsScalarTower ℝ ℂ H _ m₁.toSMul mr.toSMul :=
    @IsScalarTower.of_algebraMap_smul ℝ ℂ H _ _ _ m₁.toMulAction mr.toSMul fun r f => rfl
  have t₂ : @IsScalarTower ℝ ℂ H _ m₂.toSMul mr.toSMul :=
    @IsScalarTower.of_algebraMap_smul ℝ ℂ H _ _ _ m₂.toMulAction mr.toSMul fun r f => h r f
  have f₁ : @Module.Finite ℝ H _ _ mr :=
    @Module.Finite.trans ℝ ℂ H _ _ _ _ mr m₁ t₁ _ hfin
  exact @Module.Finite.of_restrictScalars_finite ℝ ℂ H _ _ _ mr m₂ _ t₂ f₁

end Ring

section Center

variable {K : Type u} [Field K] {G : Type v} [CommMonoid G]

/-- The action of an element of a commutative monoid on all its finite-dimensional
representations, as an element of the centre of their category. -/
def fdRepActionCenter (K : Type u) [Field K] {G : Type v} [CommMonoid G] (g : G) :
    CatCenter (FDRep K G) where
  app X := fdRepActionEnd X g
  naturality _ _ f := Action.Hom.ext (f.comm g).symm

/-- The component at a representation of the central element given by `g` is the action of `g` on
it. -/
theorem fdRepActionCenter_app (g : G) (X : FDRep K G) :
    (fdRepActionCenter K g).app X = fdRepActionEnd X g := rfl

/-- An element of square one acts by an involution. -/
theorem fdRepActionCenter_mul_self {g : G} (hg : g * g = 1) :
    fdRepActionCenter K g * fdRepActionCenter K g = 1 := by
  refine CatCenter.ext _ _ fun X => ?_
  rw [CatCenter.mul_app]
  apply Action.Hom.ext
  change Action.ρ X g * Action.ρ X g = 1
  rw [← map_mul, hg, map_one]

/-- On the line of a character `χ`, an element `g` acts as the scalar `χ g`. -/
theorem fdRepActionEnd_characterLine (χ : G →* K) (g : G) :
    fdRepActionEnd (characterLine χ) g = χ g • 𝟙 (characterLine χ) := by
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  refine LinearMap.ext_ring ?_
  change χ g * 1 = χ g • (1 : K)
  simp

/-- An element acts on a tensor product of representations as the tensor product of its
actions. -/
theorem fdRepActionEnd_tensor (X Y : FDRep K G) (g : G) :
    fdRepActionEnd (X ⊗ Y) g = fdRepActionEnd X g ⊗ₘ fdRepActionEnd Y g :=
  Action.Hom.ext rfl

/-- Every element acts trivially on the unit object. -/
theorem fdRepActionEnd_unit (g : G) :
    fdRepActionEnd (𝟙_ (FDRep K G)) g = 𝟙 (𝟙_ (FDRep K G)) :=
  Action.Hom.ext rfl

end Center

section Parity

/-- The ring homomorphism from the complex numbers to the centre of the category of
finite-dimensional complex representations of the group `ℤˣ` of order two that sends `a` to
`a` on the representations on which `-1` acts trivially and to the conjugate of `a` on those
on which `-1` acts by `-1`. -/
noncomputable def parityCenter : ℂ →+* CatCenter (FDRep ℂ ℤˣ) :=
  involutionTwist (Linear.toCatCenter ℂ (FDRep ℂ ℤˣ)) (fdRepActionCenter ℂ (-1))
    (fdRepActionCenter_mul_self (Int.units_mul_self _))

/-- The linear structure over the complex numbers on the finite-dimensional complex
representations of the group `ℤˣ` of order two in which a complex number acts on morphisms
as itself on the part where `-1` acts trivially and as its conjugate on the part where `-1`
acts by `-1`. -/
@[instance_reducible]
noncomputable def parityLinear : Linear ℂ (FDRep ℂ ℤˣ) :=
  Linear.ofRingMorphism parityCenter

/-- The component of `parityCenter a` at a representation: the real part of `a` times the identity
plus `i` times the imaginary part of `a` times the action of `-1`. -/
theorem parityCenter_app (a : ℂ) (X : FDRep ℂ ℤˣ) :
    (parityCenter a).app X =
      (a.re : ℂ) • 𝟙 X + (a.im * Complex.I) • fdRepActionEnd X (-1) := by
  change (a.re : ℂ) • 𝟙 X + fdRepActionEnd X (-1) ≫ ((a.im * Complex.I) • 𝟙 X) = _
  rw [Linear.comp_smul, Category.comp_id]

/-- A real number acts through `parityCenter` as the multiple of the identity. -/
theorem parityCenter_ofReal_app (r : ℝ) (X : FDRep ℂ ℤˣ) :
    (parityCenter (r : ℂ)).app X = (r : ℂ) • 𝟙 X := by
  simp [parityCenter_app]

/-- The number `i` acts through `parityCenter` as `i` times the action of `-1`. -/
theorem parityCenter_I_app (X : FDRep ℂ ℤˣ) :
    (parityCenter Complex.I).app X = Complex.I • fdRepActionEnd X (-1) := by
  simp [parityCenter_app]

/-- The morphism spaces are finite dimensional for the parity linear structure. -/
theorem parityLinear_finite_hom (X Y : FDRep ℂ ℤˣ) :
    @Module.Finite ℂ (X ⟶ Y) _ _ (parityLinear.homModule X Y) := by
  refine finite_of_real_smul_eq inferInstance (parityLinear.homModule X Y) (fun r f => ?_)
    inferInstance
  change (parityCenter (r : ℂ)).app X ≫ f = (r : ℂ) • f
  rw [parityCenter_ofReal_app, Linear.smul_comp, Category.id_comp]

/-- For the parity linear structure, the endomorphisms of the unit object are the scalars:
the complex numbers act on them as usual. -/
theorem parityLinear_unit_end_bijective :
    Function.Bijective (@algebraMap ℂ (End (𝟙_ (FDRep ℂ ℤˣ))) _ _
      (@Linear.instAlgebraEnd (FDRep ℂ ℤˣ) _ _ ℂ _ parityLinear _)) := by
  have h : ∀ a : ℂ, @algebraMap ℂ (End (𝟙_ (FDRep ℂ ℤˣ))) _ _
      (@Linear.instAlgebraEnd (FDRep ℂ ℤˣ) _ _ ℂ _ parityLinear _) a =
      algebraMap ℂ (End (𝟙_ (FDRep ℂ ℤˣ))) a := by
    intro a
    change (parityCenter a).app (𝟙_ (FDRep ℂ ℤˣ)) ≫ 𝟙 _ = a • 𝟙 (𝟙_ (FDRep ℂ ℤˣ))
    rw [parityCenter_app, fdRepActionEnd_unit, Category.comp_id, ← add_smul]
    congr 1
    exact Complex.re_add_im a
  rw [funext h]
  exact fdRep_unit_end_bijective ℂ ℤˣ

/-- The tensor product of finite-dimensional complex representations of the group of order
two is not linear in its first variable for the parity linear structure: on the identity of
the sign line tensored with the sign line, the scalar `i` acts as `-i` before tensoring and
as `i` after. -/
theorem parityLinear_not_monoidalLinear (h : MonoidalPreadditive (FDRep ℂ ℤˣ)) :
    ¬ @MonoidalLinear ℂ _ (FDRep ℂ ℤˣ) _ _ parityLinear _ h := by
  intro hML
  let L : FDRep ℂ ℤˣ := characterLine (intUnitsSign ℂ)
  have hL : fdRepActionEnd L (-1) = (-1 : ℂ) • 𝟙 L := by
    rw [fdRepActionEnd_characterLine, intUnitsSign_neg_one]
  have hLL : fdRepActionEnd (L ⊗ L) (-1) = 𝟙 (L ⊗ L) := by
    rw [fdRepActionEnd_tensor, hL]
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Category.comp_id, smul_smul]
    norm_num
  have e1 := @MonoidalLinear.smul_whiskerRight ℂ _ (FDRep ℂ ℤˣ) _ _ parityLinear _ h hML
    Complex.I L L (𝟙 L) L
  change ((parityCenter Complex.I).app L ≫ 𝟙 L) ▷ L =
    (parityCenter Complex.I).app (L ⊗ L) ≫ (𝟙 L ▷ L) at e1
  rw [parityCenter_I_app, parityCenter_I_app, hL, hLL] at e1
  simp only [Category.comp_id, id_whiskerRight, smul_smul,
    MonoidalLinear.smul_whiskerRight] at e1
  have e2 : (2 * Complex.I) • 𝟙 (L ⊗ L) = 0 := by
    have h2 : 2 * Complex.I = Complex.I - Complex.I * -1 := by ring
    rw [h2, sub_smul, ← e1, sub_self]
  have e3 : 𝟙 (L ⊗ L) = 0 := by
    rcases smul_eq_zero.1 e2 with h0 | h0
    · exact absurd h0 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact h0
  obtain ⟨e⟩ := characterLine_intUnitsSign_tensor_self ℂ
  have := fdRep_simple_unit (k := ℂ) (G := ℤˣ)
  refine id_nonzero (𝟙_ (FDRep ℂ ℤˣ)) ?_
  rw [← e.inv_hom_id, ← Category.id_comp e.hom, e3, zero_comp, comp_zero]

end Parity

end TensorCat
