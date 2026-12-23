import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The self-braiding scalars of a pointed braided fusion category

In a braided fusion category whose simple objects form a group `G` under the tensor product,
the braiding of the simple object of class `g` with itself is a scalar `q g`
(`TensorCat.IsGroupOfSimples.exists_units_braiding_self`).  The double braiding
of the objects of classes `g` and `h` is then the polar `q (g * h) / (q g * q h)`, which is
multiplicative in each variable, and `q g⁻¹ = q g`; so `q` is a quadratic form on `G`.

* `TensorCat.braiding_tensor_self_of_smul`: the braiding of `X ⊗ Y` with itself is the product
  of the two self-braidings and the double braiding of `X` and `Y`, when these are scalars.
* `TensorCat.IsGroupOfSimples.doubleBraiding_eq_polar`: the double braiding is the polar of `q`.
* `TensorCat.IsGroupOfSimples.polar_mul_left`, `TensorCat.IsGroupOfSimples.selfBraiding_inv`:
  the two laws of a quadratic form.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe t w v u

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- If the self-braidings of `X` and `Y` and the double braiding of `Y` with `X` are scalars,
the self-braiding of `X ⊗ Y` is the product of the three. -/
theorem braiding_tensor_self_of_smul {X Y : C} {a d m : k}
    (ha : (β_ X X).hom = a • 𝟙 (X ⊗ X)) (hd : (β_ Y Y).hom = d • 𝟙 (Y ⊗ Y))
    (hm : (β_ Y X).hom ≫ (β_ X Y).hom = m • 𝟙 (Y ⊗ X)) :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom = (a * d * m) • 𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
  have key : (β_ (X ⊗ Y) (X ⊗ Y)).hom = (a * d) •
      ((α_ X Y (X ⊗ Y)).hom ≫ X ◁ (α_ Y X Y).inv ≫
        X ◁ (((β_ Y X).hom ≫ (β_ X Y).hom) ▷ Y) ≫ X ◁ (α_ Y X Y).hom ≫
          (α_ X Y (X ⊗ Y)).inv) := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom, ha, hd]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      whiskerLeft_comp, comp_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
    congr 1
    monoidal
  rw [key, hm, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul]
  congr 1
  monoidal

end Scalar

namespace IsGroupOfSimples

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {G : Type t} [Group G] {x : G → C}

omit [BraidedCategory C] in
/-- Scalar multiples of the identity of the product of two simple objects agree only for equal
scalars. -/
theorem smul_id_tensor_injective (hx : IsGroupOfSimples x) (g h : G) {a b : k}
    (hab : a • 𝟙 (x g ⊗ x h) = b • 𝟙 (x g ⊗ x h)) : a = b := by
  have := hx.simple_tensor (hx.simple g) (hx.simple h)
  by_contra hne
  have h0 : (a - b) • 𝟙 (x g ⊗ x h) = 0 := by rw [sub_smul, hab, sub_self]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact hne (sub_eq_zero.1 h1)
  · exact id_nonzero _ h1

section AlgClosed

variable [IsAlgClosed k] [IsFusion k C]

omit [BraidedCategory C] in
/-- An automorphism of the product of two simple objects is a non-zero scalar. -/
theorem exists_units_smul_eq (hx : IsGroupOfSimples x) (g h : G)
    (f : x g ⊗ x h ≅ x g ⊗ x h) : ∃ c : kˣ, f.hom = (c : k) • 𝟙 (x g ⊗ x h) := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := hx.simple_tensor (hx.simple g) (hx.simple h)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f.hom
  refine ⟨Units.mk0 c fun h0 => id_nonzero (x g ⊗ x h) ?_, hc.symm⟩
  rw [← f.hom_inv_id, ← hc, h0, zero_smul, zero_comp]

variable {q : G → kˣ}

/-- The double braiding of the simple objects of classes `g` and `h` is the polar of the
self-braiding scalars at `(g, h)`. -/
theorem doubleBraiding_eq_polar (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (g h : G) :
    (β_ (x g) (x h)).hom ≫ (β_ (x h) (x g)).hom =
      ((q (g * h) / (q g * q h) : kˣ) : k) • 𝟙 (x g ⊗ x h) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨m, hm⟩ := hx.exists_units_smul_eq (k := k) g h (β_ (x g) (x h) ≪≫ β_ (x h) (x g))
  obtain ⟨i⟩ := hx.tensor_iso h g
  have hs := braiding_self_eq_smul_of_iso i
    (braiding_tensor_self_of_smul (hq h) (hq g) (show _ = _ from hm))
  rw [hq (h * g)] at hs
  have hv : q (h * g) = q h * q g * m :=
    Units.ext (hx.smul_id_tensor_injective _ _ hs)
  rw [show (β_ (x g) (x h)).hom ≫ (β_ (x h) (x g)).hom = _ from hm, hx.mul_comm g h, hv,
    _root_.mul_comm (q g) (q h), mul_div_cancel_left]

omit [IsAlgClosed k] in
/-- The self-braiding scalar of the unit class is `1`. -/
theorem selfBraiding_one (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) : q 1 = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨i⟩ := hx.unit_iso hx.simple_unit
  have h1 : (β_ (𝟙_ C) (𝟙_ C)).hom = (1 : k) • 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have h2 := braiding_self_eq_smul_of_iso i.symm h1
  rw [hq 1] at h2
  exact Units.ext (hx.smul_id_tensor_injective _ _ h2)

/-- The polar of the self-braiding scalars is multiplicative in its second variable. -/
theorem polar_mul_right (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (g h h' : G) :
    q (g * (h * h')) / (q g * q (h * h')) =
      q (g * h) / (q g * q h) * (q (g * h') / (q g * q h')) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨i⟩ := hx.tensor_iso h h'
  have h1 := doubleBraiding_of_retract_of_smul
    (⟨i.inv, i.hom, i.inv_hom_id⟩ : Retract (x (h * h')) (x h ⊗ x h'))
    (doubleBraiding_tensor_right_of_smul (hx.doubleBraiding_eq_polar hq g h)
      (hx.doubleBraiding_eq_polar hq g h'))
  rw [hx.doubleBraiding_eq_polar hq g (h * h')] at h1
  exact Units.ext ((hx.smul_id_tensor_injective _ _ h1).trans (Units.val_mul _ _).symm)

/-- The polar of the self-braiding scalars is multiplicative in its first variable. -/
theorem polar_mul_left (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (g g' h : G) :
    q (g * g' * h) / (q (g * g') * q h) =
      q (g * h) / (q g * q h) * (q (g' * h) / (q g' * q h)) := by
  have e := hx.polar_mul_right hq h g g'
  rw [hx.mul_comm h (g * g'), hx.mul_comm h g, hx.mul_comm h g', _root_.mul_comm (q h) (q (g * g')),
    _root_.mul_comm (q h) (q g), _root_.mul_comm (q h) (q g')] at e
  exact e

/-- The polar of the self-braiding scalars on the diagonal is the square of the scalar. -/
theorem polar_self (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (g : G) :
    q (g * g) / (q g * q g) = q g * q g := by
  have h1 : (β_ (x g) (x g)).hom ≫ (β_ (x g) (x g)).hom =
      ((q g : k) * q g) • 𝟙 (x g ⊗ x g) := by
    rw [hq g, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  rw [hx.doubleBraiding_eq_polar hq g g] at h1
  exact Units.ext ((hx.smul_id_tensor_injective _ _ h1).trans (Units.val_mul _ _).symm)

/-- Inverse classes have the same self-braiding scalar. -/
theorem selfBraiding_inv (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (g : G) : q g⁻¹ = q g := by
  have e := hx.polar_mul_right hq g g g⁻¹
  have hone : q (g * 1) / (q g * q 1) = 1 := by
    rw [_root_.mul_one, hx.selfBraiding_one hq, _root_.mul_one, div_self']
  rw [mul_inv_cancel, hone, hx.polar_self hq, hx.selfBraiding_one hq] at e
  have e' : q g * q g⁻¹ = q g * q g := by
    rw [mul_one_div] at e
    exact (div_eq_one.1 e.symm).symm
  exact mul_left_cancel e'

end AlgClosed

end IsGroupOfSimples

end TensorCat
