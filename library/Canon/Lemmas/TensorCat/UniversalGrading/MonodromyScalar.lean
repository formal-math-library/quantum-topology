/-
The scalar by which the double braiding of an invertible object with a simple object acts.
-/
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple

/-!
# The monodromy scalar of an invertible object and a simple object

In a braided fusion category over an algebraically closed field the double braiding of an
invertible object `g` with a simple object `X` is a scalar multiple of the identity of `g ⊗ X`,
the scalar `TensorCat.monodromyScalar`.  It is not zero, it is multiplicative in `g`, it is
multiplicative in `X` along constituents of tensor products, and it is `1` exactly when `g` and
`X` centralize each other.

* `TensorCat.monodromyScalar_spec`
* `TensorCat.monodromyScalar_ne_zero`
* `TensorCat.monodromyScalar_eq_one_iff`
* `TensorCat.monodromyScalar_tensor_left`
* `TensorCat.monodromyScalar_eq_mul_of_hom`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe w v u

namespace TensorCat

section Conjugate

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- If the double braiding of `X` with `Y` is a scalar, so is that of `Y` with `X`, with the
same scalar: the two are conjugate by the braiding. -/
theorem doubleBraiding_swap_of_smul {X Y : C} {a : k}
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = a • 𝟙 (X ⊗ Y)) :
    (β_ Y X).hom ≫ (β_ X Y).hom = a • 𝟙 (Y ⊗ X) := by
  rw [← cancel_mono (β_ Y X).hom, Category.assoc, h]
  simp

omit [MonoidalCategory C] [BraidedCategory C] in
/-- Two scalars that give the same multiple of the identity of an object that is not zero are
equal. -/
theorem smul_id_inj {X : C} (hX : 𝟙 X ≠ 0) {a b : k} (h : a • 𝟙 X = b • 𝟙 X) : a = b := by
  have h0 : (a - b) • 𝟙 X = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hX)

end Conjugate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

open Classical in
/-- The scalar of the double braiding of `g` with `X`, when this double braiding is a scalar
multiple of the identity, as it is for invertible `g` and simple `X`; otherwise `0`. -/
noncomputable def monodromyScalar (g X : C) : k :=
  if h : ∃ c : k, (β_ g X).hom ≫ (β_ X g).hom = c • 𝟙 (g ⊗ X) then h.choose else 0

variable {k} [IsAlgClosed k] [IsFusion k C]

/-- The double braiding of an invertible object with a simple object is the monodromy scalar
times the identity. -/
theorem monodromyScalar_spec {g : C} (hg : IsInvertible g) (X : C) [Simple X] :
    (β_ g X).hom ≫ (β_ X g).hom = monodromyScalar k g X • 𝟙 (g ⊗ X) := by
  have := hg.simple_tensor_left k X
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hex : ∃ c : k, (β_ g X).hom ≫ (β_ X g).hom = c • 𝟙 (g ⊗ X) := by
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k ((β_ g X).hom ≫ (β_ X g).hom)
    exact ⟨c, hc.symm⟩
  rw [monodromyScalar, dif_pos hex]
  exact hex.choose_spec

/-- A scalar giving the double braiding of an invertible object with a simple object is the
monodromy scalar. -/
theorem monodromyScalar_eq_of_smul {g : C} (hg : IsInvertible g) {X : C} [Simple X] {c : k}
    (h : (β_ g X).hom ≫ (β_ X g).hom = c • 𝟙 (g ⊗ X)) : monodromyScalar k g X = c :=
  have := hg.simple_tensor_left k X
  smul_id_inj (id_nonzero _) ((monodromyScalar_spec hg X).symm.trans h)

/-- The monodromy scalar is not zero, the double braiding being an isomorphism. -/
theorem monodromyScalar_ne_zero {g : C} (hg : IsInvertible g) (X : C) [Simple X] :
    monodromyScalar k g X ≠ 0 := by
  intro h0
  have := hg.simple_tensor_left k X
  have h := monodromyScalar_spec (k := k) hg X
  rw [h0, zero_smul] at h
  exact id_nonzero (g ⊗ X)
    (calc 𝟙 (g ⊗ X) = ((β_ g X).hom ≫ (β_ X g).hom) ≫ (β_ X g).inv ≫ (β_ g X).inv := by simp
      _ = 0 := by rw [h, zero_comp])

/-- The monodromy scalar is `1` exactly when the two objects centralize each other. -/
theorem monodromyScalar_eq_one_iff {g : C} (hg : IsInvertible g) (X : C) [Simple X] :
    monodromyScalar k g X = 1 ↔ Centralize g X := by
  refine ⟨fun h => ?_, fun h => monodromyScalar_eq_of_smul hg ?_⟩
  · have h' := monodromyScalar_spec (k := k) hg X
    rw [h, one_smul] at h'
    exact h'
  · rw [one_smul]
    exact h

/-- The monodromy scalar depends only on the isomorphism class of the invertible object. -/
theorem monodromyScalar_congr_left {g g' : C} (e : g' ≅ g) (hg : IsInvertible g) (X : C)
    [Simple X] : monodromyScalar k g' X = monodromyScalar k g X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact monodromyScalar_eq_of_smul (hg.of_iso e.symm) (doubleBraiding_swap_of_smul
    (doubleBraiding_of_retract_of_smul ⟨e.hom, e.inv, e.hom_inv_id⟩
      (doubleBraiding_swap_of_smul (monodromyScalar_spec hg X))))

/-- The monodromy scalar is multiplicative in the invertible object. -/
theorem monodromyScalar_tensor_left {g h : C} (hg : IsInvertible g) (hh : IsInvertible h)
    (X : C) [Simple X] :
    monodromyScalar k (g ⊗ h) X = monodromyScalar k g X * monodromyScalar k h X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact monodromyScalar_eq_of_smul (hg.tensor hh) (doubleBraiding_swap_of_smul
    (doubleBraiding_tensor_right_of_smul (doubleBraiding_swap_of_smul (monodromyScalar_spec hg X))
      (doubleBraiding_swap_of_smul (monodromyScalar_spec hh X))))

/-- The monodromy scalar is multiplicative along constituents of tensor products: when a simple
`Z` has a non-zero morphism to `X ⊗ Y`, its scalar is the product of those of `X` and `Y`. -/
theorem monodromyScalar_eq_mul_of_hom {g : C} (hg : IsInvertible g) {X Y Z : C} [Simple X]
    [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) (hf : f ≠ 0) :
    monodromyScalar k g Z = monodromyScalar k g X * monodromyScalar k g Y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h := doubleBraiding_naturality_right g f
  rw [doubleBraiding_tensor_right_of_smul (monodromyScalar_spec (k := k) hg X) (monodromyScalar_spec (k := k) hg Y),
    reassoc_of% monodromyScalar_spec (k := k) hg Z, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at h
  by_contra hne
  have h0 : (monodromyScalar k g X * monodromyScalar k g Y - monodromyScalar k g Z) • g ◁ f
      = 0 := by
    rw [sub_smul, h, sub_self]
  have h1 : g ◁ f = 0 := (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨W, -, ⟨e⟩⟩ := (exists_exactPairing_isIso_iff g).1 hg
  refine hf ?_
  have h2 : (W ⊗ g) ◁ f = 0 := by
    rw [MonoidalCategory.tensor_whiskerLeft, h1, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
      comp_zero]
  have h3 : 𝟙_ C ◁ f = e.inv ▷ Z ≫ (W ⊗ g) ◁ f ≫ e.hom ▷ (X ⊗ Y) := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
  rw [h2, zero_comp, comp_zero, MonoidalCategory.id_whiskerLeft] at h3
  simpa using congrArg (fun t => (λ_ Z).inv ≫ t ≫ (λ_ (X ⊗ Y)).hom) h3

end TensorCat
