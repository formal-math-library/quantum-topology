import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.Unitary.NormSq
import Mathlib.Data.Int.Order.Units

/-!
# The sign function of a proper monoidal dagger

In a fusion category `C` with a proper monoidal dagger (so `f ≫ f† = 0` only for `f = 0`) the
Hermitian form on the morphisms from a simple object `A` to an object `Y`
is definite, so it has a sign `homSign A Y`.  This file shows that these signs come from a single
sign function on objects: there is `t : C → {±1}` with `t 𝟙 = 1`, multiplicative on the tensor
products that are not zero, such that `t A * t Y` is the sign of the form on the morphisms
`A ⟶ Y` for every simple `A`.

The argument compares signs through tensor products.  For simple `P`, `Q` with duals `P'`, `Q'`
and non-zero `f : P ⟶ Y`, `g : Q ⟶ Y`, the morphisms `η_P ≫ (f ⊗ i)` and `η_Q ≫ (g ⊗ j)` from
the unit object to `Y ⊗ (P' ⊞ Q')` have squared norms of the same sign, so the product of the
signs of `f` and `g` does not depend on `Y`.

## Main definitions

* `TensorCat.homSign A Y`: the sign of the squared norms of the morphisms `A ⟶ Y`.
* `TensorCat.objSign Y`: the sign of the object `Y`.

## Main results

* `TensorCat.objSign_mul_daggerNormSq_pos`: `objSign S * objSign Y` is the sign of the squared
  norm of every non-zero morphism `S ⟶ Y` from a simple object.
* `TensorCat.objSign_tensor`: the sign is multiplicative on non-zero tensor products.
* `TensorCat.exists_sign_function`: the existence statement.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory Limits FurtherNotions

section Signs

/-- A sign whose product with a positive real number is positive is `1`. -/
theorem intUnits_eq_one_of_mul_pos {s : ℤˣ} {x : ℝ} (h : 0 < (((s : ℤ) : ℝ)) * x)
    (hx : 0 < x) : s = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rfl
  · exfalso
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
    linarith

/-- If `κ * x` and `κ * y` are positive then `x * y` is positive. -/
theorem mul_pos_of_mul_pos_of_mul_pos {κ x y : ℝ} (hx : 0 < κ * x) (hy : 0 < κ * y) :
    0 < x * y := by
  have h : 0 < κ ^ 2 * (x * y) := by
    have := mul_pos hx hy
    calc 0 < κ * x * (κ * y) := this
      _ = κ ^ 2 * (x * y) := by ring
  have hκ : κ ≠ 0 := by
    rintro rfl
    simp at hx
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h

end Signs

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

omit [DaggerCategory C] in
/-- A fusion category over `ℂ` has binary biproducts. -/
theorem hasBinaryBiproducts_of_isFusion : HasBinaryBiproducts C :=
  haveI := IsLocallyFinite.hasFiniteBiproducts ℂ C
  hasBinaryBiproducts_of_finite_biproducts C

attribute [local instance] hasBinaryBiproducts_of_isFusion

omit [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] in
/-- The first inclusion into a biproduct is not zero when its source is not. -/
theorem biprod_inl_ne_zero {X Y : C} [HasBinaryBiproduct X Y] (hX : 𝟙 X ≠ 0) :
    (biprod.inl : X ⟶ X ⊞ Y) ≠ 0 := fun h =>
  hX (by rw [← biprod.inl_fst (X := X) (Y := Y), h, zero_comp])

omit [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] in
/-- The second inclusion into a biproduct is not zero when its source is not. -/
theorem biprod_inr_ne_zero {X Y : C} [HasBinaryBiproduct X Y] (hY : 𝟙 Y ≠ 0) :
    (biprod.inr : Y ⟶ X ⊞ Y) ≠ 0 := fun h =>
  hY (by rw [← biprod.inr_snd (X := X) (Y := Y), h, zero_comp])

open Classical in
/-- The sign of the Hermitian form on the morphisms `A ⟶ Y`: `-1` if some morphism has a
negative squared norm, and `1` otherwise.  For a simple object `A` and a proper monoidal
dagger it is the common sign of the squared norms of all non-zero morphisms `A ⟶ Y`. -/
noncomputable def homSign (A Y : C) : ℤˣ :=
  if ∃ f : A ⟶ Y, daggerNormSq f < 0 then -1 else 1

variable [IsProperMonoidalDagger C]

/-- The squared norm of a non-zero morphism `A ⟶ Y` from a simple object has the sign
`homSign A Y`. -/
theorem homSign_mul_daggerNormSq_pos {A Y : C} [Simple A] {f : A ⟶ Y} (hf : f ≠ 0) :
    0 < (((homSign A Y : ℤˣ) : ℤ) : ℝ) * daggerNormSq f := by
  have h2 : daggerNormSq f ≠ 0 := fun h0 => hf ((daggerNormSq_eq_zero_iff f).1 h0)
  unfold homSign
  split_ifs with h
  · obtain ⟨g, hg⟩ := h
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [daggerNormSq_zero] at hg
      exact lt_irrefl _ hg
    have h3 := daggerNormSq_mul_pos hf hg0
    have hneg : daggerNormSq f < 0 := by
      by_contra hge
      have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hge) hg.le
      linarith
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linarith
  · have h1 : 0 ≤ daggerNormSq f := not_lt.1 fun hlt => h ⟨f, hlt⟩
    simp only [Units.val_one, Int.cast_one, one_mul]
    exact lt_of_le_of_ne h1 (Ne.symm h2)

/-- A sign `s` such that `s` times the squared norm of some non-zero morphism `A ⟶ Y` is
positive is `homSign A Y`. -/
theorem homSign_eq_of_pos {A Y : C} [Simple A] {f : A ⟶ Y} (hf : f ≠ 0) {s : ℤˣ}
    (h : 0 < (((s : ℤ) : ℝ)) * daggerNormSq f) : homSign A Y = s := by
  have h' := homSign_mul_daggerNormSq_pos hf
  have h1 : 0 < ((((homSign A Y * s : ℤˣ) : ℤ) : ℝ)) * daggerNormSq f ^ 2 := by
    have := mul_pos h' h
    rw [Units.val_mul, Int.cast_mul]
    calc 0 < _ := this
      _ = _ := by ring
  have h2 : daggerNormSq f ≠ 0 := fun h0 => hf ((daggerNormSq_eq_zero_iff f).1 h0)
  have h3 := intUnits_eq_one_of_mul_pos h1 (by positivity)
  calc homSign A Y = homSign A Y * s * s := by rw [mul_assoc, Int.units_mul_self, mul_one]
    _ = s := by rw [h3, one_mul]

/-- The squared norms of the non-zero morphisms from a simple object to itself are positive. -/
theorem homSign_self (A : C) [Simple A] : homSign A A = 1 :=
  homSign_eq_of_pos (id_nonzero A) (by
    rw [daggerNormSq_id, Units.val_one, Int.cast_one, one_mul]
    exact one_pos)

/-- For simple objects `P` and `Q` there is a real constant `κ` such that `κ` times the product
of the squared norms of `f : P ⟶ Y` and `g : Q ⟶ Y` is positive for all non-zero `f`, `g` and
all `Y`: with duals `P'`, `Q'` of `P`, `Q`, the morphisms `η_P ≫ (f ⊗ i)` and `η_Q ≫ (g ⊗ j)`
from the unit object to `Y ⊗ (P' ⊞ Q')` have squared norms of the same sign. -/
theorem exists_mul_daggerNormSq_mul_pos (P Q : C) [Simple P] [Simple Q] :
    ∃ κ : ℝ, ∀ {Y : C} (f : P ⟶ Y) (g : Q ⟶ Y), f ≠ 0 → g ≠ 0 →
      0 < κ * (daggerNormSq f * daggerNormSq g) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨P', ⟨_⟩⟩ := IsMultitensor.exists_rightDual ℂ P
  obtain ⟨Q', ⟨_⟩⟩ := IsMultitensor.exists_rightDual ℂ Q
  have hP' : Simple P' := simple_of_exactPairing_left ℂ P P'
  have hQ' : Simple Q' := simple_of_exactPairing_left ℂ Q Q'
  have hηP : daggerNormSq (η_ P P') ≠ 0 := fun h =>
    Semisimple.coevaluation_ne_zero P P' (id_nonzero P) ((daggerNormSq_eq_zero_iff _).1 h)
  have hηQ : daggerNormSq (η_ Q Q') ≠ 0 := fun h =>
    Semisimple.coevaluation_ne_zero Q Q' (id_nonzero Q) ((daggerNormSq_eq_zero_iff _).1 h)
  have hi : daggerNormSq (biprod.inl : P' ⟶ P' ⊞ Q') ≠ 0 := fun h =>
    biprod_inl_ne_zero (id_nonzero P') ((daggerNormSq_eq_zero_iff _).1 h)
  have hj : daggerNormSq (biprod.inr : Q' ⟶ P' ⊞ Q') ≠ 0 := fun h =>
    biprod_inr_ne_zero (id_nonzero Q') ((daggerNormSq_eq_zero_iff _).1 h)
  refine ⟨daggerNormSq (η_ P P') * daggerNormSq (biprod.inl : P' ⟶ P' ⊞ Q') *
    (daggerNormSq (η_ Q Q') * daggerNormSq (biprod.inr : Q' ⟶ P' ⊞ Q')), fun {Y} f g hf hg => ?_⟩
  have hf' : daggerNormSq f ≠ 0 := fun h => hf ((daggerNormSq_eq_zero_iff f).1 h)
  have hg' : daggerNormSq g ≠ 0 := fun h => hg ((daggerNormSq_eq_zero_iff g).1 h)
  have h1 := daggerNormSq_comp_tensorHom (η_ P P') f (biprod.inl : P' ⟶ P' ⊞ Q')
  have h2 := daggerNormSq_comp_tensorHom (η_ Q Q') g (biprod.inr : Q' ⟶ P' ⊞ Q')
  have u1 : η_ P P' ≫ (f ⊗ₘ (biprod.inl : P' ⟶ P' ⊞ Q')) ≠ 0 := fun h => by
    rw [h, daggerNormSq_zero] at h1
    exact mul_ne_zero (mul_ne_zero hηP hf') hi h1.symm
  have u2 : η_ Q Q' ≫ (g ⊗ₘ (biprod.inr : Q' ⟶ P' ⊞ Q')) ≠ 0 := fun h => by
    rw [h, daggerNormSq_zero] at h2
    exact mul_ne_zero (mul_ne_zero hηQ hg') hj h2.symm
  have h3 := daggerNormSq_mul_pos u1 u2
  rw [h1, h2] at h3
  calc 0 < _ := h3
    _ = _ := by ring

/-- For simple objects `P` and `Q`, the product of the signs of the forms on the morphisms
`P ⟶ Y` and `Q ⟶ Y` is the same for all objects `Y` that receive non-zero morphisms from
both. -/
theorem homSign_mul_homSign_eq {P Q Y₁ Y₂ : C} [Simple P] [Simple Q] {f₁ : P ⟶ Y₁}
    {g₁ : Q ⟶ Y₁} {f₂ : P ⟶ Y₂} {g₂ : Q ⟶ Y₂} (hf₁ : f₁ ≠ 0) (hg₁ : g₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hg₂ : g₂ ≠ 0) : homSign P Y₁ * homSign Q Y₁ = homSign P Y₂ * homSign Q Y₂ := by
  obtain ⟨κ, hκ⟩ := exists_mul_daggerNormSq_mul_pos P Q
  have hN := mul_pos_of_mul_pos_of_mul_pos (hκ f₁ g₁ hf₁ hg₁) (hκ f₂ g₂ hf₂ hg₂)
  have h1 : 0 < ((((homSign P Y₁ * homSign Q Y₁ * (homSign P Y₂ * homSign Q Y₂) : ℤˣ) : ℤ) : ℝ)) *
      (daggerNormSq f₁ * daggerNormSq g₁ * (daggerNormSq f₂ * daggerNormSq g₂)) := by
    have := mul_pos (mul_pos (homSign_mul_daggerNormSq_pos hf₁) (homSign_mul_daggerNormSq_pos hg₁))
      (mul_pos (homSign_mul_daggerNormSq_pos hf₂) (homSign_mul_daggerNormSq_pos hg₂))
    simp only [Units.val_mul, Int.cast_mul]
    calc 0 < _ := this
      _ = _ := by ring
  have h2 := intUnits_eq_one_of_mul_pos h1 hN
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h2
  exact h2

/-- The sign of a simple object `A`: the product of the signs of the forms on the morphisms
from the unit object and from `A` to `𝟙 ⊞ A`. -/
noncomputable def simpleSign (A : C) : ℤˣ :=
  homSign (𝟙_ C) (𝟙_ C ⊞ A) * homSign A (𝟙_ C ⊞ A)

/-- For simple objects `A` and `B` and an object `Y` receiving non-zero morphisms from both,
the product of the signs of the forms on the morphisms `A ⟶ Y` and `B ⟶ Y` is the product of
the signs of `A` and `B`. -/
theorem homSign_mul_homSign_eq_simpleSign_mul {A B Y : C} [Simple A] [Simple B] {f : A ⟶ Y}
    {g : B ⟶ Y} (hf : f ≠ 0) (hg : g ≠ 0) :
    homSign A Y * homSign B Y = simpleSign A * simpleSign B := by
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hj₀ : (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ (A ⊞ B)) ≠ 0 := biprod_inl_ne_zero (id_nonzero _)
  have hj₁ : (biprod.inl ≫ biprod.inr : A ⟶ 𝟙_ C ⊞ (A ⊞ B)) ≠ 0 := fun h =>
    id_nonzero A (by
      have h1 : (biprod.inl ≫ biprod.inr : A ⟶ 𝟙_ C ⊞ (A ⊞ B)) ≫ biprod.snd ≫ biprod.fst = 𝟙 A := by
        simp
      rw [← h1, h, zero_comp])
  have hj₂ : (biprod.inr ≫ biprod.inr : B ⟶ 𝟙_ C ⊞ (A ⊞ B)) ≠ 0 := fun h =>
    id_nonzero B (by
      have h1 : (biprod.inr ≫ biprod.inr : B ⟶ 𝟙_ C ⊞ (A ⊞ B)) ≫ biprod.snd ≫ biprod.snd = 𝟙 B := by
        simp
      rw [← h1, h, zero_comp])
  have e1 := homSign_mul_homSign_eq hf hg hj₁ hj₂
  have e2 := homSign_mul_homSign_eq (biprod_inl_ne_zero (Y := A) (id_nonzero (𝟙_ C)))
    (biprod_inr_ne_zero (X := 𝟙_ C) (id_nonzero A)) hj₀ hj₁
  have e3 := homSign_mul_homSign_eq (biprod_inl_ne_zero (Y := B) (id_nonzero (𝟙_ C)))
    (biprod_inr_ne_zero (X := 𝟙_ C) (id_nonzero B)) hj₀ hj₂
  rw [e1, simpleSign, simpleSign, e2, e3, mul_mul_mul_comm, Int.units_mul_self, one_mul]

open Classical in
/-- The sign of an object `Y` for a proper monoidal dagger: for a simple object `A` with a
non-zero morphism to `Y`, the sign of the form on the morphisms `A ⟶ Y` times the sign of `A`;
it does not depend on `A`.  The sign of a zero object is `1`. -/
noncomputable def objSign (Y : C) : ℤˣ :=
  if h : ∃ A : C, Simple A ∧ ∃ f : A ⟶ Y, f ≠ 0 then homSign h.choose Y * simpleSign h.choose
  else 1

/-- The sign of the form on the morphisms from a simple object `B` to `Y`, when there is a
non-zero one, is the product of the signs of `B` and of `Y`. -/
theorem homSign_eq_simpleSign_mul_objSign {B Y : C} [Simple B] {g : B ⟶ Y} (hg : g ≠ 0) :
    homSign B Y = simpleSign B * objSign Y := by
  have h : ∃ A : C, Simple A ∧ ∃ f : A ⟶ Y, f ≠ 0 := ⟨B, inferInstance, g, hg⟩
  rw [objSign, dif_pos h]
  obtain ⟨hA, f, hf⟩ := h.choose_spec
  have e := homSign_mul_homSign_eq_simpleSign_mul hf hg
  calc homSign B Y = homSign h.choose Y * (homSign h.choose Y * homSign B Y) := by
        rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = homSign h.choose Y * (simpleSign h.choose * simpleSign B) := by rw [e]
    _ = simpleSign B * (homSign h.choose Y * simpleSign h.choose) := by
        rw [mul_comm (simpleSign h.choose), mul_left_comm]

/-- The sign of a simple object, as an object, is its sign as a simple object. -/
theorem objSign_eq_simpleSign (B : C) [Simple B] : objSign B = simpleSign B := by
  have h := homSign_eq_simpleSign_mul_objSign (id_nonzero B)
  rw [homSign_self] at h
  calc objSign B = simpleSign B * (simpleSign B * objSign B) := by
        rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = simpleSign B := by rw [← h, mul_one]

/-- The sign of the form on the morphisms from a simple object `S` to `Y`, when there is a
non-zero one, is the product of the signs of the objects `S` and `Y`. -/
theorem homSign_eq_objSign_mul {S Y : C} [Simple S] {g : S ⟶ Y} (hg : g ≠ 0) :
    homSign S Y = objSign S * objSign Y := by
  rw [objSign_eq_simpleSign, homSign_eq_simpleSign_mul_objSign hg]

/-- The squared norm of a non-zero morphism `g : S ⟶ Y` from a simple object has the sign
`objSign S * objSign Y`. -/
theorem objSign_mul_daggerNormSq_pos {S Y : C} [Simple S] {g : S ⟶ Y} (hg : g ≠ 0) :
    0 < ((((objSign S * objSign Y : ℤˣ) : ℤ) : ℝ)) * daggerNormSq g := by
  rw [← homSign_eq_objSign_mul hg]
  exact homSign_mul_daggerNormSq_pos hg

/-- The sign of the unit object is `1`. -/
theorem objSign_unit : objSign (𝟙_ C) = 1 := by
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  rw [objSign_eq_simpleSign, simpleSign, Int.units_mul_self]

/-- The sign of `𝟙 ⊗ 𝟙` is `1`: the unitor `𝟙 ⟶ 𝟙 ⊗ 𝟙` has squared norm `1`. -/
theorem objSign_unit_tensor_unit : objSign (𝟙_ C ⊗ 𝟙_ C) = 1 := by
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have h1 : daggerNormSq (λ_ (𝟙_ C)).inv = 1 :=
    daggerNormSq_eq_one (by
      rw [dagger_inv_of_dagger_hom _ (IsProperMonoidalDagger.dagger_leftUnitor _), Iso.inv_hom_id])
  have hne : (λ_ (𝟙_ C)).inv ≠ 0 := fun h => by
    rw [h, daggerNormSq_zero] at h1
    exact zero_ne_one h1
  have h2 := objSign_mul_daggerNormSq_pos hne
  rw [h1, objSign_unit, one_mul] at h2
  exact intUnits_eq_one_of_mul_pos h2 one_pos

/-- For simple objects `P`, `A`, `B` and non-zero morphisms `k : P ⟶ A ⊗ B`, `f : A ⟶ X`,
`g : B ⟶ Y`, the morphism `k ≫ (f ⊗ₘ g)` is not zero and the sign of the form on the morphisms
`P ⟶ X ⊗ Y` is the product of the signs for `P ⟶ A ⊗ B`, `A ⟶ X` and `B ⟶ Y`. -/
theorem homSign_tensor {P A B X Y : C} [Simple P] [Simple A] [Simple B] {k : P ⟶ A ⊗ B}
    {f : A ⟶ X} {g : B ⟶ Y} (hk : k ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    k ≫ (f ⊗ₘ g) ≠ 0 ∧
      homSign P (X ⊗ Y) = homSign P (A ⊗ B) * homSign A X * homSign B Y := by
  have hM := daggerNormSq_comp_tensorHom k f g
  have h3 := mul_pos (mul_pos (homSign_mul_daggerNormSq_pos hk) (homSign_mul_daggerNormSq_pos hf))
    (homSign_mul_daggerNormSq_pos hg)
  have h4 : 0 < ((((homSign P (A ⊗ B) * homSign A X * homSign B Y : ℤˣ) : ℤ) : ℝ)) *
      daggerNormSq (k ≫ (f ⊗ₘ g)) := by
    rw [hM]
    simp only [Units.val_mul, Int.cast_mul]
    calc 0 < _ := h3
      _ = _ := by ring
  have hne : k ≫ (f ⊗ₘ g) ≠ 0 := fun h => by
    rw [h, daggerNormSq_zero, mul_zero] at h4
    exact lt_irrefl _ h4
  exact ⟨hne, homSign_eq_of_pos hne h4⟩

/-- For simple objects `A`, `B` with non-zero morphisms to `X`, `Y`, the defect of
multiplicativity of the sign at `(X, Y)` is the defect at `(A, B)`. -/
theorem objSign_tensor_mul_eq {A B X Y : C} [Simple A] [Simple B] {f : A ⟶ X} {g : B ⟶ Y}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    objSign (X ⊗ Y) * objSign X * objSign Y = objSign (A ⊗ B) * objSign A * objSign B := by
  have hAB : ¬ IsZero (A ⊗ B) :=
    not_isZero_tensor_of_isFusion ℂ (Simple.not_isZero A) (Simple.not_isZero B)
  obtain ⟨P, hP, k, p, hkp⟩ :=
    (IsSemisimple.isSemisimpleObject (A ⊗ B)).exists_simple_retract hAB
  have hk : k ≠ 0 := fun h => id_nonzero P (by rw [← hkp, h, zero_comp])
  obtain ⟨hne, e⟩ := homSign_tensor hk hf hg
  rw [homSign_eq_objSign_mul hne, homSign_eq_objSign_mul hk, homSign_eq_objSign_mul hf,
    homSign_eq_objSign_mul hg] at e
  have e' : objSign (X ⊗ Y) = objSign (A ⊗ B) * (objSign A * objSign X) *
      (objSign B * objSign Y) :=
    mul_left_cancel (a := objSign P) (by rw [e]; simp only [mul_assoc])
  rw [e']
  calc objSign (A ⊗ B) * (objSign A * objSign X) * (objSign B * objSign Y) * objSign X *
        objSign Y
      = objSign (A ⊗ B) * objSign A * objSign B * (objSign X * objSign X) *
        (objSign Y * objSign Y) := by simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = objSign (A ⊗ B) * objSign A * objSign B := by
        rw [Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]

/-- The sign of objects is multiplicative on the tensor products that are not zero. -/
theorem objSign_tensor {X Y : C} (h : ¬ IsZero (X ⊗ Y)) :
    objSign (X ⊗ Y) = objSign X * objSign Y := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hX : ¬ IsZero X := fun h0 => h (by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero X).1 h0,
      MonoidalPreadditive.zero_whiskerRight])
  have hY : ¬ IsZero Y := fun h0 => h (by
    rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero Y).1 h0,
      MonoidalPreadditive.whiskerLeft_zero])
  obtain ⟨A, hA, i, p, hip⟩ := (IsSemisimple.isSemisimpleObject X).exists_simple_retract hX
  obtain ⟨B, hB, j, q, hjq⟩ := (IsSemisimple.isSemisimpleObject Y).exists_simple_retract hY
  have hi : i ≠ 0 := fun h0 => id_nonzero A (by rw [← hip, h0, zero_comp])
  have hj : j ≠ 0 := fun h0 => id_nonzero B (by rw [← hjq, h0, zero_comp])
  have e1 := objSign_tensor_mul_eq hi hj
  have e2 := objSign_tensor_mul_eq (biprod_inr_ne_zero (X := 𝟙_ C) (id_nonzero A))
    (biprod_inr_ne_zero (X := 𝟙_ C) (id_nonzero B))
  have e3 := objSign_tensor_mul_eq (biprod_inl_ne_zero (Y := A) (id_nonzero (𝟙_ C)))
    (biprod_inl_ne_zero (Y := B) (id_nonzero (𝟙_ C)))
  rw [← e2, e3, objSign_unit_tensor_unit, objSign_unit, mul_one, mul_one, mul_assoc,
    mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at e1
  exact e1

/-- A proper monoidal dagger has a sign function on objects that is `1` on the unit object,
multiplicative on the tensor products that are not zero, and such that for every simple object
`S` and every non-zero `g : S ⟶ Y` the squared norm of `g` has the sign `t S * t Y`. -/
theorem exists_sign_function :
    ∃ t : C → ℤˣ, t (𝟙_ C) = 1 ∧ (∀ X Y : C, ¬ IsZero (X ⊗ Y) → t (X ⊗ Y) = t X * t Y) ∧
      ∀ (S Y : C) [Simple S] (g : S ⟶ Y), g ≠ 0 →
        0 < ((((t S * t Y : ℤˣ) : ℤ) : ℝ)) * daggerNormSq g :=
  ⟨objSign, objSign_unit, fun _ _ h => objSign_tensor h,
    fun _ _ _ _ hg => objSign_mul_daggerNormSq_pos hg⟩

end TensorCat
