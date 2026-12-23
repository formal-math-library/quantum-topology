/-
The matrix `S̃` of a braided fusion category: values, independence of choices, subcategories.
-/
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Nondegenerate
import Canon.Lemmas.Matrix.KroneckerNondegenerate
import Canon.Lemmas.Pivotal.NormalizedLoop
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SubcategoryModular
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The matrix `S̃`: values, independence of choices, subcategories and products

The entry `s̃_{X,Y}` of the matrix `S̃` of a braided fusion category (EGNO Definition 8.19.1,
DGNO (11)) is defined with chosen duals and chosen isomorphisms `ψ` with the double duals.
Here it is computed from loops: if `Y'` is any two-sided dual of `Y`, the loop coloured `Y`
acts on the simple object `X` by a scalar `m`, and the right dimension of `Y` is `d`, then
`s̃_{X,Y} = m / d`.

* `TensorCat.sTildeOf_eq_leftTrace_encircle`: the definition in terms of loops and traces for
  the two-sided duals defined by the isomorphisms `ψ`.
* `TensorCat.sTildeOf_eq_div`, `TensorCat.sTildeOf_eq_div_of_simple`,
  `TensorCat.sTildeMatrix_eq_div`: the value `m / d`, for any two-sided dual of any object
  isomorphic to `Y`.
* `TensorCat.sTildeOf_eq_of_rightRigidCategory`,
  `TensorCat.sTildeMatrix_eq_of_rightRigidCategory`: the numbers `s̃_{X,Y}` do not depend on
  the isomorphisms `ψ` nor on the choice of the duals (EGNO p. 237).
* `TensorCat.sTildeMatrix_fullSubcategory_eq_div`,
  `TensorCat.sTildeMatrix_fullSubcategory_apply`: the matrix `S̃` of a fusion subcategory is
  the block of the matrix `S̃` of the ambient category on the classes of its simple objects.
* `TensorCat.sTildeMatrix_eq_mul_of_iso_tensor`,
  `TensorCat.sTildeMatrix_nondegenerate_iff_of_equiv_prod`: `S̃` is multiplicative on products
  of mutually centralizing simple objects, so that for two subcategories that centralize each
  other and whose simple objects multiply bijectively onto the simple objects of the category
  it is the Kronecker product of the two blocks.
* `TensorCat.isNondegenerate_iff_nondegenerate_sTildeMatrix`,
  `TensorCat.isNondegenerate_fullSubcategory_iff`, `TensorCat.isNondegenerate_iff_isUnit_det`,
  `TensorCat.isNondegenerate_fullSubcategory_iff_isUnit_det`,
  `TensorCat.isNondegenerate_iff_of_equiv_prod`,
  `TensorCat.isNondegenerate_iff_isNondegenerate_centralizer`: the corresponding statements
  about non-degenerate braided fusion categories (DGNO Theorem 3.13, EGNO Theorem 8.21.4: a
  braided fusion category with a non-degenerate fusion subcategory `K` that is the product of
  `K` and its centralizer is non-degenerate if and only if the centralizer is).

The statements on the numbers `s̃_{X,Y}` assume that simple objects have scalar endomorphisms
(`hsplit`); those on the matrix `S̃` and on non-degeneracy are over an algebraically closed
field, where this holds.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

namespace TensorCat

section Value

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The number `s̃_{X,Y}` in terms of loops: the left trace over the strand `X` of the loop
coloured `Y` around it, divided by the left dimension of `X` and the right dimension of `Y`,
for the two-sided duals `Xᘁ` and `Yᘁ` of `X` and `Y` defined by `ψ_X` and `ψ_Y`. -/
theorem sTildeOf_eq_leftTrace_encircle {X Y : C} (ψX : X ≅ ((Xᘁ : C)ᘁ : C))
    (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) :
    sTildeOf k ψX ψY =
      endScalar k (@Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψX)
        (@Pivotal.encircle C _ _ _ Y (Yᘁ : C) _ (exactPairingCongrRight ψY) X)) /
      (endScalar k (@Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψX) (𝟙 X)) *
        endScalar k
          (@Pivotal.rightTrace C _ _ Y (Yᘁ : C) _ (exactPairingCongrRight ψY) (𝟙 Y))) := by
  rw [Pivotal.leftTrace_exactPairingCongrRight, Pivotal.leftTrace_exactPairingCongrRight,
    Pivotal.rightTrace_exactPairingCongrRight, Category.comp_id, Category.id_comp]
  unfold Pivotal.encircle Pivotal.monodromy
  rw [Pivotal.rightPartialTrace_exactPairingCongrRight]
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The value of `s̃_{X,Y}`.** Let the unit object have scalar endomorphisms, let the left
dimension of `X` for `ψ_X` be non-zero and let `Y` have scalar endomorphisms. If, for some
two-sided dual `Y₂'` of an object `Y₂` isomorphic to `Y`, the loop coloured `Y₂` acts on `X` by
the scalar `m` and the right dimension of `Y₂` is `d ≠ 0`, then `s̃_{X,Y} = m / d`, whatever
the isomorphisms `ψ_X` and `ψ_Y` are. -/
theorem sTildeOf_eq_div (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C))
    (hdX : rightQuantumTrace ψX.inv ≠ 0) (hY : ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y)
    {Y₂ Y₂' : C} [ExactPairing Y₂ Y₂'] [ExactPairing Y₂' Y₂] (e : Y ≅ Y₂) {m d : k}
    (hm : Pivotal.encircle Y₂ Y₂' X = m • 𝟙 X)
    (hd : Pivotal.rightTrace Y₂ Y₂' (𝟙 Y₂) = d • 𝟙 (𝟙_ C)) (hd0 : d ≠ 0) :
    sTildeOf k ψX ψY = m / d := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hunit
  let _ : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψX
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight ψY
  obtain ⟨c, t, hc, ht, hnum, hden⟩ := Pivotal.exists_leftTrace_encircle_eq (k := k) X (Xᘁ : C)
    Y (Yᘁ : C) Y₂ Y₂' h1 (exists_eq_smul_id_of_surjective_algebraMap hunit.2) hY e hm hd hd0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, Pivotal.leftTrace_exactPairingCongrRight, Category.comp_id] at ht
    exact hdX ht
  rw [sTildeOf_eq_leftTrace_encircle, hnum, ht, hden, endScalar_smul_id k h1,
    endScalar_smul_id k h1, endScalar_smul_id k h1]
  field_simp

end Value

section Simple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsTensor k C]
  [IsSemisimple C]

/-- **The value of `s̃_{X,Y}` on simple objects.** In a braided semisimple tensor category
whose simple objects have scalar endomorphisms, let `X` and `Y` be simple. If, for some
two-sided dual `Y₂'` of an object `Y₂` isomorphic to `Y`, the loop coloured `Y₂` acts on `X` by
the scalar `m` and the right dimension of `Y₂` is `d`, then `s̃_{X,Y} = m / d`, whatever the
isomorphisms `ψ_X` and `ψ_Y` with the double duals are. -/
theorem sTildeOf_eq_div_of_simple
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {X Y : C} [Simple X]
    [Simple Y] (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) {Y₂ Y₂' : C}
    [ExactPairing Y₂ Y₂'] [ExactPairing Y₂' Y₂] (e : Y ≅ Y₂) {m d : k}
    (hm : Pivotal.encircle Y₂ Y₂' X = m • 𝟙 X)
    (hd : Pivotal.rightTrace Y₂ Y₂' (𝟙 Y₂) = d • 𝟙 (𝟙_ C)) :
    sTildeOf k ψX ψY = m / d := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Simple Y₂ := Simple.of_iso e.symm
  refine sTildeOf_eq_div k IsTensor.unit_end ψX ψY ?_ (hsplit Y inferInstance) e hm hd ?_
  · have h := @leftTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit X (Xᘁ : C) _ _
      (exactPairingCongrRight ψX)
    rwa [Pivotal.leftTrace_exactPairingCongrRight, Category.comp_id] at h
  · rintro rfl
    rw [zero_smul] at hd
    exact rightTrace_id_ne_zero_of_simple k hsplit Y₂ Y₂' hd

omit [RightRigidCategory C] in
/-- In a braided semisimple tensor category whose simple objects have scalar endomorphisms,
the number `s̃_{X,Y}` of two simple objects does not depend on the isomorphisms with the double
duals, nor on the choice of the duals: it is the same for any two right rigid structures `r₁`
and `r₂` and any isomorphisms of `X` and `Y` with their double duals in these structures. -/
theorem sTildeOf_eq_of_rightRigidCategory
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (r₁ r₂ : RightRigidCategory C) {X Y : C} [Simple X] [Simple Y]
    (ψX : letI := r₁; X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : letI := r₁; Y ≅ ((Yᘁ : C)ᘁ : C))
    (φX : letI := r₂; X ≅ ((Xᘁ : C)ᘁ : C)) (φY : letI := r₂; Y ≅ ((Yᘁ : C)ᘁ : C)) :
    @sTildeOf k _ C _ _ _ _ _ r₁ X Y ψX ψY = @sTildeOf k _ C _ _ _ _ _ r₂ X Y φX φY := by
  let p : ExactPairing (@HasRightDual.rightDual C _ _ Y (r₁.rightDual Y)) Y :=
    @exactPairingCongrRight C _ _ _ _ _ (r₁.rightDual _).exact ψY
  obtain ⟨m, hm⟩ := hsplit X inferInstance
    (@Pivotal.encircle C _ _ _ Y _ (r₁.rightDual Y).exact p X)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2
    (@Pivotal.rightTrace C _ _ Y _ (r₁.rightDual Y).exact p (𝟙 Y))
  rw [@sTildeOf_eq_div_of_simple k _ C _ _ _ _ _ r₁ _ _ hsplit X Y _ _ ψX ψY Y _
      (r₁.rightDual Y).exact p (Iso.refl Y) m d hm hd,
    @sTildeOf_eq_div_of_simple k _ C _ _ _ _ _ r₂ _ _ hsplit X Y _ _ φX φY Y _
      (r₁.rightDual Y).exact p (Iso.refl Y) m d hm hd]

end Simple

section Matrix

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- **The entries of `S̃`.** In a braided fusion category over an algebraically closed field,
let `Y₂'` be a two-sided dual of an object `Y₂` isomorphic to the representative of the class
`b`. If the loop coloured `Y₂` acts on the representative of the class `a` by the scalar `m`
and the right dimension of `Y₂` is `d`, then the entry `s̃_{a,b}` of the matrix `S̃` is
`m / d`. -/
theorem sTildeMatrix_eq_div (a b : SimpleClass C) {Y₂ Y₂' : C} [ExactPairing Y₂ Y₂']
    [ExactPairing Y₂' Y₂] (e : b.out ≅ Y₂) {m d : k}
    (hm : Pivotal.encircle Y₂ Y₂' a.out = m • 𝟙 a.out)
    (hd : Pivotal.rightTrace Y₂ Y₂' (𝟙 Y₂) = d • 𝟙 (𝟙_ C)) :
    sTildeMatrix k C a b = m / d := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have h : Nonempty (a.out ≅ ((a.outᘁ : C)ᘁ : C)) ∧ Nonempty (b.out ≅ ((b.outᘁ : C)ᘁ : C)) :=
    ⟨⟨asIso (drinfeldMorphism a.out)⟩, ⟨asIso (drinfeldMorphism b.out)⟩⟩
  unfold sTildeMatrix
  rw [dif_pos h]
  exact sTildeOf_eq_div_of_simple k hsplit _ _ e hm hd

omit [RightRigidCategory C] in
/-- In a braided fusion category over an algebraically closed field, the matrix `S̃` does not
depend on the choice of the duals: any two right rigid structures give the same matrix. -/
theorem sTildeMatrix_eq_of_rightRigidCategory
    (r₁ r₂ : RightRigidCategory C) :
    @sTildeMatrix k _ _ C _ _ _ _ _ r₁ _ = @sTildeMatrix k _ _ C _ _ _ _ _ r₂ _ := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  ext a b
  let p : ExactPairing (@HasRightDual.rightDual C _ _ b.out (r₁.rightDual b.out)) b.out :=
    @exactPairingCongrRight C _ _ _ _ _ (r₁.rightDual _).exact
      (@asIso _ _ _ _ (@drinfeldMorphism C _ _ _ r₁ b.out) (@isIso_drinfeldMorphism C _ _ _ r₁ _))
  obtain ⟨m, hm⟩ := hsplit a.out inferInstance
    (@Pivotal.encircle C _ _ _ b.out _ (r₁.rightDual b.out).exact p a.out)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2
    (@Pivotal.rightTrace C _ _ b.out _ (r₁.rightDual b.out).exact p (𝟙 b.out))
  rw [@sTildeMatrix_eq_div k _ _ C _ _ _ _ _ r₁ _ a b b.out _
      (r₁.rightDual b.out).exact p (Iso.refl _) m d hm hd,
    @sTildeMatrix_eq_div k _ _ C _ _ _ _ _ r₂ _ a b b.out _
      (r₁.rightDual b.out).exact p (Iso.refl _) m d hm hd]

end Matrix

section Subcategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] (K : ObjectProperty C)
  [IsThickMonoidal K] [IsFusion k K.FullSubcategory]

/-- **The entries of `S̃` of a fusion subcategory, computed in the ambient category.** Let `K` be a
fusion subcategory of a braided fusion category `C` over an algebraically closed field, and let `a`,
`b` be classes of simple objects of the full subcategory on `K`, with any choice of duals there. If
`Y₂'` is a two-sided dual in `C` of an object `Y₂` isomorphic to the representative of `b`, the loop
coloured `Y₂` acts on the representative of `a` by the scalar `m`, and the right dimension of `Y₂`
is `d`, then `s̃_{a,b} = m / d`. -/
theorem sTildeMatrix_fullSubcategory_eq_div
    [RightRigidCategory K.FullSubcategory] (a b : SimpleClass K.FullSubcategory) {Y₂ Y₂' : C}
    [ExactPairing Y₂ Y₂'] [ExactPairing Y₂' Y₂] (e : b.out.obj ≅ Y₂) {m d : k}
    (hm : Pivotal.encircle Y₂ Y₂' a.out.obj = m • 𝟙 a.out.obj)
    (hd : Pivotal.rightTrace Y₂ Y₂' (𝟙 Y₂) = d • 𝟙 (𝟙_ C)) :
    sTildeMatrix k K.FullSubcategory a b = m / d := by
  have hY₂ : K Y₂ := K.prop_of_iso e b.out.property
  have hY₂' : K Y₂' := IsThickMonoidal.prop_rightDual k K hY₂
  let Z₂ : K.FullSubcategory := ⟨Y₂, hY₂⟩
  let Z₂' : K.FullSubcategory := ⟨Y₂', hY₂'⟩
  let _ : ExactPairing Z₂ Z₂' := K.exactPairingFullSubcategory Z₂ Z₂'
  let _ : ExactPairing Z₂' Z₂ := K.exactPairingFullSubcategory Z₂' Z₂
  exact sTildeMatrix_eq_div k a b (Y₂ := Z₂) (Y₂' := Z₂') (K.isoMk e) (K.hom_ext hm)
    (K.hom_ext hd)

/-- **The matrix `S̃` of a fusion subcategory is a block of the matrix `S̃` of the ambient
category.** Let `K` be a fusion subcategory of a braided fusion category `C` over an
algebraically closed field, and let the classes of simple objects of the full
subcategory on `K` be matched with the classes of `C` lying in `K` by a bijection `e` that
preserves the representatives up to isomorphism. Then `s̃_{a,b}`, computed in the subcategory
with any choice of duals, is the entry `s̃_{e a, e b}` of `C`, for any choice of duals. -/
theorem sTildeMatrix_fullSubcategory_apply
    [RightRigidCategory C] [RightRigidCategory K.FullSubcategory]
    (e : SimpleClass K.FullSubcategory ≃ {a : SimpleClass C // K a.out})
    (he : ∀ a, Nonempty (a.out.obj ≅ (e a).1.out)) (a b : SimpleClass K.FullSubcategory) :
    sTildeMatrix k K.FullSubcategory a b = sTildeMatrix k C (e a).1 (e b).1 := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let Y : C := (e b).1.out
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight (asIso (drinfeldMorphism Y))
  obtain ⟨m, hm⟩ := hsplit (e a).1.out inferInstance
    (Pivotal.encircle Y (Yᘁ : C) (e a).1.out)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace Y (Yᘁ : C) (𝟙 Y))
  rw [sTildeMatrix_eq_div k (e a).1 (e b).1 (Iso.refl _) hm hd,
    sTildeMatrix_fullSubcategory_eq_div k K a b (he b).some
      (Pivotal.encircle_eq_smul_of_iso Y (Yᘁ : C) (he a).some.symm hm) hd]

end Subcategory

section Product

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- **Multiplicativity of `S̃`.** In a braided fusion category over an algebraically closed
field, let the representatives of the classes `a` and `b` be isomorphic to
the products `y ⊗ w` and `y₁ ⊗ w₁` of representatives of classes, where `y` centralizes `w₁`
and `w` centralizes `y₁`. Then `s̃_{a,b} = s̃_{y,y₁} * s̃_{w,w₁}`. -/
theorem sTildeMatrix_eq_mul_of_iso_tensor
    {a b y y₁ w w₁ : SimpleClass C} (ea : a.out ≅ y.out ⊗ w.out)
    (eb : b.out ≅ y₁.out ⊗ w₁.out) (h₁ : Centralize y.out w₁.out)
    (h₂ : Centralize w.out y₁.out) :
    sTildeMatrix k C a b = sTildeMatrix k C y y₁ * sTildeMatrix k C w w₁ := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let Y : C := y₁.out
  let Z : C := w₁.out
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight (asIso (drinfeldMorphism Y))
  let _ : ExactPairing (Zᘁ : C) Z := exactPairingCongrRight (asIso (drinfeldMorphism Z))
  obtain ⟨mY, hmY⟩ := hsplit y.out inferInstance (Pivotal.encircle Y (Yᘁ : C) y.out)
  obtain ⟨mZ, hmZ⟩ := hsplit w.out inferInstance (Pivotal.encircle Z (Zᘁ : C) w.out)
  obtain ⟨dY, hdY⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace Y (Yᘁ : C) (𝟙 Y))
  obtain ⟨dZ, hdZ⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace Z (Zᘁ : C) (𝟙 Z))
  have hm := Pivotal.encircle_tensor_tensor_eq_smul Y (Yᘁ : C) Z (Zᘁ : C) h₁ h₂ hmY hmZ
  have hd := Pivotal.rightTrace_id_tensor_eq_smul Y (Yᘁ : C) Z (Zᘁ : C) hdY hdZ
  rw [sTildeMatrix_eq_div k a b eb (Pivotal.encircle_eq_smul_of_iso _ _ ea.symm hm) hd,
    sTildeMatrix_eq_div k y y₁ (Iso.refl _) hmY hdY,
    sTildeMatrix_eq_div k w w₁ (Iso.refl _) hmZ hdZ, mul_div_mul_comm]

/-- **The matrix `S̃` of a product of two centralizing subcategories is a Kronecker product.**
In a braided fusion category over an algebraically closed field, with finitely many classes of
simple objects, let `K` and `L` be classes of objects that centralize each other, such
that `(y, w) ↦ y ⊗ w` induces a bijection `φ` from the pairs of a class of simple objects in `K`
and a class of simple objects in `L` onto the classes of simple objects. Then `S̃` is
non-degenerate if and only if its blocks on `K` and on `L` are. -/
theorem sTildeMatrix_nondegenerate_iff_of_equiv_prod
    [Finite (SimpleClass C)] (K L : ObjectProperty C)
    (hKL : ∀ X Y : C, K X → L Y → Centralize X Y)
    (φ : {a : SimpleClass C // K a.out} × {a : SimpleClass C // L a.out} ≃ SimpleClass C)
    (hφ : ∀ y w, Nonempty ((φ (y, w)).out ≅ y.1.out ⊗ w.1.out)) :
    (sTildeMatrix k C).Nondegenerate ↔
      ((sTildeMatrix k C).submatrix Subtype.val Subtype.val :
          Matrix {a : SimpleClass C // K a.out} {a : SimpleClass C // K a.out} k).Nondegenerate ∧
        ((sTildeMatrix k C).submatrix Subtype.val Subtype.val :
          Matrix {a : SimpleClass C // L a.out} {a : SimpleClass C // L a.out}
            k).Nondegenerate := by
  have hunit : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have : Nonempty {a : SimpleClass C // K a.out} := ⟨(φ.symm (SimpleClass.mk (𝟙_ C))).1⟩
  have : Nonempty {a : SimpleClass C // L a.out} := ⟨(φ.symm (SimpleClass.mk (𝟙_ C))).2⟩
  refine Matrix.nondegenerate_iff_of_apply_eq_mul φ _ _ _ fun y w y₁ w₁ => ?_
  exact sTildeMatrix_eq_mul_of_iso_tensor k (hφ y w).some (hφ y₁ w₁).some
    (hKL _ _ y.2 w₁.2) (hKL _ _ y₁.2 w.2).symm

end Product

section Nondegenerate

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A braided fusion category over an algebraically closed field is non-degenerate if and only
if its matrix `S̃`, for any choice of duals, is non-degenerate. -/
theorem isNondegenerate_iff_nondegenerate_sTildeMatrix
    [rC : RightRigidCategory C] [Finite (SimpleClass C)] :
    IsNondegenerate k C ↔ (sTildeMatrix k C).Nondegenerate := by
  constructor
  · rintro ⟨_, r, _, h⟩
    rwa [sTildeMatrix_eq_of_rightRigidCategory k r rC] at h
  · exact fun h => ⟨inferInstance, rC, inferInstance, h⟩

/-- **Non-degeneracy of a fusion subcategory, read in the ambient category.** A fusion
subcategory `K` of a braided fusion category `C` over an algebraically closed field
is non-degenerate, as a braided fusion category, if and only if the block of the matrix `S̃` of
`C` on the classes of simple objects lying in `K` is non-degenerate. -/
theorem isNondegenerate_fullSubcategory_iff
    [RightRigidCategory C] [Finite (SimpleClass C)] (K : ObjectProperty C)
    [IsThickMonoidal K] :
    IsNondegenerate k K.FullSubcategory ↔
      ((sTildeMatrix k C).submatrix Subtype.val Subtype.val :
        Matrix {a : SimpleClass C // K a.out} {a : SimpleClass C // K a.out} k).Nondegenerate := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k K
  have hK : IsFusion k K.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory_of_split k K hsplit
  have hfin : Finite (SimpleClass K.FullSubcategory) := Finite.of_equiv _ e.symm
  have key : ∀ r : RightRigidCategory K.FullSubcategory,
      @sTildeMatrix k _ _ K.FullSubcategory _ _ _ _ _ r hK =
        ((sTildeMatrix k C).submatrix Subtype.val Subtype.val :
          Matrix {a : SimpleClass C // K a.out} {a : SimpleClass C // K a.out} k).submatrix
            e e := by
    intro r
    ext a b
    exact sTildeMatrix_fullSubcategory_apply k K e he a b
  constructor
  · rintro ⟨_, r, _, h⟩
    rw [key r] at h
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).mp h
  · intro h
    let r : RigidCategory K.FullSubcategory := IsMultitensor.rigidCategory k K.FullSubcategory
    refine ⟨hK, inferInstance, hfin, ?_⟩
    rw [key]
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).mpr h

/-- **Non-degeneracy of a fusion subcategory in terms of loops.** Let `K` be a fusion
subcategory of a braided fusion category `C` over an algebraically closed field.
Choose a two-sided dual `X' a` of the representative of each class `a` of simple objects of
`C`, and let the loop coloured `i` act on `v` by the scalar `m v i` and `dR i` be the right
dimension of `i`. Then `K` is non-degenerate if and only if the matrix `m v i / dR i`, for
`v` and `i` in the finite set `Kf` of the classes lying in `K`, is invertible. -/
theorem isNondegenerate_fullSubcategory_iff_isUnit_det
    [DecidableEq (SimpleClass C)] (K : ObjectProperty C) [IsThickMonoidal K]
    (X' : SimpleClass C → C) [∀ a : SimpleClass C, ExactPairing a.out (X' a)]
    [∀ a : SimpleClass C, ExactPairing (X' a) a.out] (m : SimpleClass C → SimpleClass C → k)
    (hm : ∀ v i : SimpleClass C, Pivotal.encircle i.out (X' i) v.out = m v i • 𝟙 v.out)
    (dR : SimpleClass C → k)
    (hdR : ∀ i : SimpleClass C, Pivotal.rightTrace i.out (X' i) (𝟙 i.out) = dR i • 𝟙 (𝟙_ C))
    (Kf : Finset (SimpleClass C)) (hKf : ∀ a, a ∈ Kf ↔ K a.out) :
    IsNondegenerate k K.FullSubcategory ↔
      IsUnit (Matrix.of fun v i : Kf => m v i / dR i).det := by
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let e : Kf ≃ {a : SimpleClass C // K a.out} := Equiv.subtypeEquivRight hKf
  have hB : (Matrix.of fun v i : Kf => m v i / dR i) =
      ((sTildeMatrix k C).submatrix Subtype.val Subtype.val :
        Matrix {a : SimpleClass C // K a.out} {a : SimpleClass C // K a.out} k).submatrix
          e e := by
    ext v i
    exact (sTildeMatrix_eq_div k v.1 i.1 (Iso.refl _) (hm v.1 i.1) (hdR i.1)).symm
  rw [isNondegenerate_fullSubcategory_iff k K, hB, isUnit_iff_ne_zero,
    ← Matrix.nondegenerate_iff_det_ne_zero, Matrix.nondegenerate_submatrix_equiv_iff]

/-- **Non-degeneracy in terms of loops.** Let `C` be a braided fusion category over an
algebraically closed field. Choose a two-sided dual `X' a` of the representative of
each class `a` of simple objects, and let the loop coloured `i` act on `v` by the scalar
`m v i` and `dR i` be the right dimension of `i`. Then `C` is non-degenerate if and only if
the matrix `m v i / dR i` is invertible. -/
theorem isNondegenerate_iff_isUnit_det
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (X' : SimpleClass C → C) [∀ a : SimpleClass C, ExactPairing a.out (X' a)]
    [∀ a : SimpleClass C, ExactPairing (X' a) a.out] (m : SimpleClass C → SimpleClass C → k)
    (hm : ∀ v i : SimpleClass C, Pivotal.encircle i.out (X' i) v.out = m v i • 𝟙 v.out)
    (dR : SimpleClass C → k)
    (hdR : ∀ i : SimpleClass C, Pivotal.rightTrace i.out (X' i) (𝟙 i.out) = dR i • 𝟙 (𝟙_ C)) :
    IsNondegenerate k C ↔
      IsUnit (Matrix.of fun v i : SimpleClass C => m v i / dR i).det := by
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  have hB : (Matrix.of fun v i : SimpleClass C => m v i / dR i) = sTildeMatrix k C := by
    ext v i
    exact (sTildeMatrix_eq_div k v i (Iso.refl _) (hm v i) (hdR i)).symm
  rw [isNondegenerate_iff_nondegenerate_sTildeMatrix k, hB, isUnit_iff_ne_zero,
    ← Matrix.nondegenerate_iff_det_ne_zero]

/-- **Non-degeneracy of a product of two centralizing fusion subcategories.** Let `K` and `L` be
fusion subcategories of a braided fusion category `C` over an algebraically closed field. If `K` and
`L` centralize each other and `(y, w) ↦ y ⊗ w` induces a bijection `φ` from the pairs of a class of
simple objects in `K` and a class of simple objects in `L` onto the classes of simple objects of
`C`, then `C` is non-degenerate if and only if `K` and `L` are. -/
theorem isNondegenerate_iff_of_equiv_prod
    (K L : ObjectProperty C) [IsThickMonoidal K] [IsThickMonoidal L]
    (hKL : ∀ X Y : C, K X → L Y → Centralize X Y)
    (φ : {a : SimpleClass C // K a.out} × {a : SimpleClass C // L a.out} ≃ SimpleClass C)
    (hφ : ∀ y w, Nonempty ((φ (y, w)).out ≅ y.1.out ⊗ w.1.out)) :
    IsNondegenerate k C ↔
      IsNondegenerate k K.FullSubcategory ∧ IsNondegenerate k L.FullSubcategory := by
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  rw [isNondegenerate_iff_nondegenerate_sTildeMatrix k,
    isNondegenerate_fullSubcategory_iff k K, isNondegenerate_fullSubcategory_iff k L]
  exact sTildeMatrix_nondegenerate_iff_of_equiv_prod k K L hKL φ hφ

/-- **A product of a non-degenerate fusion subcategory and its centralizer.** Let `K` be a
non-degenerate fusion subcategory of a braided fusion category `C` over an algebraically
closed field. If `(y, w) ↦ y ⊗ w` induces a bijection `φ` from the pairs of a class of
simple objects in `K` and a class of simple objects in the centralizer of `K` onto the classes
of simple objects of `C`, then `C` is non-degenerate if and only if the centralizer of `K`
is. -/
theorem isNondegenerate_iff_isNondegenerate_centralizer
    (K : ObjectProperty C) [IsThickMonoidal K] (hK : IsNondegenerate k K.FullSubcategory)
    (φ : {a : SimpleClass C // K a.out} × {a : SimpleClass C // centralizer K a.out} ≃
      SimpleClass C)
    (hφ : ∀ y w, Nonempty ((φ (y, w)).out ≅ y.1.out ⊗ w.1.out)) :
    IsNondegenerate k C ↔ IsNondegenerate k (centralizer K).FullSubcategory := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [isNondegenerate_iff_of_equiv_prod k K (centralizer K)
    (fun X Y hX hY => (hY X hX).symm) φ hφ]
  exact and_iff_right hK

end Nondegenerate

end TensorCat
