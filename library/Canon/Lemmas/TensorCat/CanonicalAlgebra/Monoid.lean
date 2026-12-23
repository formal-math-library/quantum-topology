import Canon.Lemmas.TensorCat.CanonicalAlgebra.Mul

/-!
# The coend `⨁ᵢ E (X'ᵢ, Xᵢ)` is an algebra

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Mul`, the multiplication `mul` of
the coend `L = ⨁ᵢ E (X' i, X i)` is associative and the canonical morphism of the unit object
is a unit for it:

* `tensorHom₃_hom_ext`: morphisms out of `(L ⊗ L) ⊗ L` are determined on the summands;
* `mulIota_assoc`: associativity on three canonical morphisms, which is the Yang–Baxter
  equation of the braiding of `B` and the dinaturality of the canonical morphisms along an
  associator;
* `one`, `unit_whiskerRight_mulIota`, `whiskerLeft_unit_mulIota`: the unit and the unit laws
  on a canonical morphism;
* `monObj`: the algebra structure on `L`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]

section Ext

omit [Semiring k] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B] [Linear k P] [E.Monoidal]
  [∀ i, ExactPairing (X i) (X' i)] in
/-- Morphisms out of `L ⊗ L` are determined by their restrictions to the summands. -/
theorem tensorHom_hom_ext {T : P} {f g : coendObj E X X' ⊗ coendObj E X X' ⟶ T}
    (hfg : ∀ a b, (inj E X X' a ⊗ₘ inj E X X' b) ≫ f = (inj E X X' a ⊗ₘ inj E X X' b) ≫ g) :
    f = g := by
  refine map_coendObj_hom_ext X' (tensorLeft (coendObj E X X')) fun b => ?_
  refine map_coendObj_hom_ext X' (tensorRight (E.obj (X' b, X b))) fun a => ?_
  have := hfg a b
  simp only [tensorHom_def, Category.assoc] at this
  exact this

omit [Semiring k] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B] [Linear k P] [E.Monoidal]
  [∀ i, ExactPairing (X i) (X' i)] in
/-- Morphisms out of `(L ⊗ L) ⊗ L` are determined by their restrictions to the summands. -/
theorem tensorHom₃_hom_ext {T : P}
    {f g : (coendObj E X X' ⊗ coendObj E X X') ⊗ coendObj E X X' ⟶ T}
    (hfg : ∀ a b c, ((inj E X X' a ⊗ₘ inj E X X' b) ⊗ₘ inj E X X' c) ≫ f =
      ((inj E X X' a ⊗ₘ inj E X X' b) ⊗ₘ inj E X X' c) ≫ g) : f = g := by
  refine map_coendObj_hom_ext X' (tensorLeft (coendObj E X X' ⊗ coendObj E X X')) fun c => ?_
  refine map_coendObj_hom_ext X'
    (tensorLeft (coendObj E X X') ⋙ tensorRight (E.obj (X' c, X c))) fun b => ?_
  refine map_coendObj_hom_ext X'
    (tensorRight (E.obj (X' b, X b)) ⋙ tensorRight (E.obj (X' c, X c))) fun a => ?_
  have := hfg a b c
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc] at this
  exact this

end Ext

section Assoc

omit [Preadditive B] [MonoidalPreadditive B] in
/-- The Yang–Baxter equation, in the form in which the associativity of the coend uses it. -/
theorem associator_hom_comp_braiding (Z W U : B) :
    (α_ Z W U).hom ≫ Z ◁ (β_ W U).hom ≫ (β_ Z (U ⊗ W)).hom =
      (β_ Z W).hom ▷ U ≫ (β_ (W ⊗ Z) U).hom ≫ (α_ U W Z).inv := by
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  have yb := BraidedCategory.yang_baxter Z W U
  rw [← cancel_epi (α_ Z W U).inv, ← cancel_mono (α_ U W Z).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact yb.symm

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
include hE

/-- The product of a product of canonical morphisms with a canonical morphism. -/
theorem mulIota_tensorHom_iota_mul (Z Z' W W' U U' : B) [ExactPairing Z Z'] [ExactPairing W W']
    [ExactPairing U U'] :
    (mulIota E X' h Z Z' W W' ⊗ₘ iota E X' h U U') ≫ mul E X' h =
      μ E (Z', Z) (W', W) ▷ E.obj (U', U) ≫ μ E (Z' ⊗ W', Z ⊗ W) (U', U) ≫
        emap E (𝟙 ((Z' ⊗ W') ⊗ U')) ((β_ Z W).hom ▷ U ≫ (β_ (W ⊗ Z) U).hom) ≫
          iota E X' h (U ⊗ (W ⊗ Z)) ((Z' ⊗ W') ⊗ U') := by
  have h1 : emap E (𝟙 (Z' ⊗ W')) (β_ Z W).hom ▷ E.obj (U', U) ≫
      μ E (Z' ⊗ W', W ⊗ Z) (U', U) =
      μ E (Z' ⊗ W', Z ⊗ W) (U', U) ≫ emap E (𝟙 (Z' ⊗ W') ▷ U') ((β_ Z W).hom ▷ U) :=
    μ_natural_left E (Prod.mkHom (𝟙 (Z' ⊗ W')) (β_ Z W).hom) (U', U)
  rw [mulIota, ← Category.assoc, ← whiskerRight_comp_tensorHom, Category.assoc,
    iota_tensorHom_iota_mul X' hE h, mulIota, comp_whiskerRight, Category.assoc,
    reassoc_of% h1, emap_comp_assoc, id_whiskerRight, Category.id_comp]

/-- The product of a canonical morphism with a product of canonical morphisms. -/
theorem iota_tensorHom_mulIota_mul (Z Z' W W' U U' : B) [ExactPairing Z Z'] [ExactPairing W W']
    [ExactPairing U U'] :
    (iota E X' h Z Z' ⊗ₘ mulIota E X' h W W' U U') ≫ mul E X' h =
      E.obj (Z', Z) ◁ μ E (W', W) (U', U) ≫ μ E (Z', Z) (W' ⊗ U', W ⊗ U) ≫
        emap E (𝟙 (Z' ⊗ (W' ⊗ U'))) (Z ◁ (β_ W U).hom ≫ (β_ Z (U ⊗ W)).hom) ≫
          iota E X' h ((U ⊗ W) ⊗ Z) (Z' ⊗ (W' ⊗ U')) := by
  have h1 : E.obj (Z', Z) ◁ emap E (𝟙 (W' ⊗ U')) (β_ W U).hom ≫
      μ E (Z', Z) (W' ⊗ U', U ⊗ W) =
      μ E (Z', Z) (W' ⊗ U', W ⊗ U) ≫ emap E (Z' ◁ 𝟙 (W' ⊗ U')) (Z ◁ (β_ W U).hom) :=
    μ_natural_right E (Z', Z) (Prod.mkHom (𝟙 (W' ⊗ U')) (β_ W U).hom)
  rw [mulIota, ← Category.assoc, ← whiskerLeft_comp_tensorHom, Category.assoc,
    iota_tensorHom_iota_mul X' hE h, mulIota, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% h1, emap_comp_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Associativity** of the multiplication on three canonical morphisms. -/
theorem mulIota_assoc (Z Z' W W' U U' : B) [ExactPairing Z Z'] [ExactPairing W W']
    [ExactPairing U U'] :
    (mulIota E X' h Z Z' W W' ⊗ₘ iota E X' h U U') ≫ mul E X' h =
      (α_ _ _ _).hom ≫ (iota E X' h Z Z' ⊗ₘ mulIota E X' h W W' U U') ≫ mul E X' h := by
  have hd : emap E (𝟙 (Z' ⊗ (W' ⊗ U'))) (α_ U W Z).inv ≫
      iota E X' h ((U ⊗ W) ⊗ Z) (Z' ⊗ (W' ⊗ U')) =
      emap E (α_ Z' W' U').inv (𝟙 (U ⊗ (W ⊗ Z))) ≫
        iota E X' h (U ⊗ (W ⊗ Z)) ((Z' ⊗ W') ⊗ U') := by
    rw [← CenterInduction.rightMate_associator_inv U U' W W' Z Z']
    exact (iota_dinatural X' hE h (U ⊗ (W ⊗ Z)) ((Z' ⊗ W') ⊗ U') ((U ⊗ W) ⊗ Z)
      (Z' ⊗ (W' ⊗ U')) (α_ U W Z).inv).symm
  have hassoc : μ E (Z', Z) (W', W) ▷ E.obj (U', U) ≫ μ E (Z' ⊗ W', Z ⊗ W) (U', U) ≫
      emap E (α_ Z' W' U').hom (α_ Z W U).hom =
      (α_ (E.obj (Z', Z)) (E.obj (W', W)) (E.obj (U', U))).hom ≫
        E.obj (Z', Z) ◁ μ E (W', W) (U', U) ≫ μ E (Z', Z) (W' ⊗ U', W ⊗ U) :=
    associativity E (Z', Z) (W', W) (U', U)
  rw [mulIota_tensorHom_iota_mul X' hE h, iota_tensorHom_mulIota_mul X' hE h,
    ← reassoc_of% hassoc, emap_comp_assoc, Category.comp_id, associator_hom_comp_braiding]
  have h2 : emap E (α_ Z' W' U').hom ((β_ Z W).hom ▷ U ≫ (β_ (W ⊗ Z) U).hom ≫ (α_ U W Z).inv) =
      emap E (α_ Z' W' U').hom ((β_ Z W).hom ▷ U ≫ (β_ (W ⊗ Z) U).hom) ≫
        emap E (𝟙 (Z' ⊗ (W' ⊗ U'))) (α_ U W Z).inv := by
    rw [emap_comp, Category.comp_id, Category.assoc]
  rw [h2, Category.assoc, hd, emap_comp_assoc, Iso.hom_inv_id, Category.comp_id]

end Assoc

section Unit

variable (E) in
/-- The unit of the coend `⨁ᵢ E (X' i, X i)`: the canonical morphism of the unit object. -/
noncomputable def one (h : CenterInduction.IsSplitSemisimple k X) : 𝟙_ P ⟶ coendObj E X X' :=
  ε E ≫ iota E X' h (𝟙_ B) (𝟙_ B)

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
include hE

omit [MonoidalPreadditive P] [Fintype ι] in
/-- The product of the canonical morphism of the unit object with a canonical morphism. -/
theorem unit_whiskerRight_mulIota (W W' : B) [ExactPairing W W'] :
    ε E ▷ E.obj (W', W) ≫ mulIota E X' h (𝟙_ B) (𝟙_ B) W W' =
      (λ_ (E.obj (W', W))).hom ≫ iota E X' h W W' := by
  have h1 : ε E ▷ E.obj (W', W) ≫ μ E (𝟙_ B, 𝟙_ B) (W', W) =
      (λ_ (E.obj (W', W))).hom ≫ emap E (λ_ W').inv (λ_ W).inv := by
    have h0 : emap E (λ_ W').inv (λ_ W).inv = E.map (λ_ ((W', W) : B × B)).inv := rfl
    rw [left_unitality E (W', W), h0, Category.assoc, Category.assoc, ← E.map_comp,
      Iso.hom_inv_id, E.map_id, Category.comp_id]
    rfl
  have hd : emap E (𝟙 (𝟙_ B ⊗ W')) (ρ_ W).inv ≫ iota E X' h (W ⊗ 𝟙_ B) (𝟙_ B ⊗ W') =
      emap E (λ_ W').hom (𝟙 W) ≫ iota E X' h W W' := by
    rw [← CenterInduction.rightMate_rightUnitor_inv W W']
    exact (iota_dinatural X' hE h W W' (W ⊗ 𝟙_ B) (𝟙_ B ⊗ W') (ρ_ W).inv).symm
  have h2 : emap E (λ_ W').inv (λ_ W).inv ≫ emap E (𝟙 (𝟙_ B ⊗ W')) (β_ (𝟙_ B) W).hom =
      emap E (λ_ W').inv (𝟙 W) ≫ emap E (𝟙 (𝟙_ B ⊗ W')) (ρ_ W).inv := by
    rw [emap_comp, emap_comp, braiding_tensorUnit_left, Iso.inv_hom_id_assoc, Category.id_comp,
      Category.comp_id]
  rw [mulIota, reassoc_of% h1, reassoc_of% h2, hd, emap_comp_assoc, Iso.inv_hom_id,
    Category.comp_id, emap_id, Category.id_comp]

omit [MonoidalPreadditive P] [Fintype ι] in
/-- The product of a canonical morphism with the canonical morphism of the unit object. -/
theorem whiskerLeft_unit_mulIota (Z Z' : B) [ExactPairing Z Z'] :
    E.obj (Z', Z) ◁ ε E ≫ mulIota E X' h Z Z' (𝟙_ B) (𝟙_ B) =
      (ρ_ (E.obj (Z', Z))).hom ≫ iota E X' h Z Z' := by
  have h1 : E.obj (Z', Z) ◁ ε E ≫ μ E (Z', Z) (𝟙_ B, 𝟙_ B) =
      (ρ_ (E.obj (Z', Z))).hom ≫ emap E (ρ_ Z').inv (ρ_ Z).inv := by
    have h0 : emap E (ρ_ Z').inv (ρ_ Z).inv = E.map (ρ_ ((Z', Z) : B × B)).inv := rfl
    rw [right_unitality E (Z', Z), h0, Category.assoc, Category.assoc, ← E.map_comp,
      Iso.hom_inv_id, E.map_id, Category.comp_id]
    rfl
  have hd : emap E (𝟙 (Z' ⊗ 𝟙_ B)) (λ_ Z).inv ≫ iota E X' h (𝟙_ B ⊗ Z) (Z' ⊗ 𝟙_ B) =
      emap E (ρ_ Z').hom (𝟙 Z) ≫ iota E X' h Z Z' := by
    rw [← CenterInduction.rightMate_leftUnitor_inv Z Z']
    exact (iota_dinatural X' hE h Z Z' (𝟙_ B ⊗ Z) (Z' ⊗ 𝟙_ B) (λ_ Z).inv).symm
  have h2 : emap E (ρ_ Z').inv (ρ_ Z).inv ≫ emap E (𝟙 (Z' ⊗ 𝟙_ B)) (β_ Z (𝟙_ B)).hom =
      emap E (ρ_ Z').inv (𝟙 Z) ≫ emap E (𝟙 (Z' ⊗ 𝟙_ B)) (λ_ Z).inv := by
    rw [emap_comp, emap_comp, braiding_tensorUnit_right, Iso.inv_hom_id_assoc, Category.id_comp,
      Category.comp_id]
  rw [mulIota, reassoc_of% h1, reassoc_of% h2, hd, emap_comp_assoc, Iso.inv_hom_id,
    Category.comp_id, emap_id, Category.id_comp]

end Unit

section MonObj

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

variable (E) in
/-- **The algebra structure of the coend** `⨁ᵢ E (X' i, X i)`: the multiplication restricts to
`mulIota` on every pair of canonical morphisms, and the unit is the canonical morphism of the
unit object. -/
@[reducible]
noncomputable def monObj : MonObj (coendObj E X X') where
  one := one E X' h
  mul := mul E X' h
  one_mul := by
    refine map_coendObj_hom_ext X' (tensorLeft (𝟙_ P)) fun c => ?_
    change 𝟙_ P ◁ inj E X X' c ≫ one E X' h ▷ coendObj E X X' ≫ mul E X' h =
      𝟙_ P ◁ inj E X X' c ≫ (λ_ (coendObj E X X')).hom
    rw [whisker_exchange_assoc, one, comp_whiskerRight, Category.assoc,
      ← tensorHom_def_assoc, ← iota_family X' hE h c, iota_tensorHom_iota_mul X' hE h,
      unit_whiskerRight_mulIota X' hE h, leftUnitor_naturality]
  mul_one := by
    refine map_coendObj_hom_ext X' (tensorRight (𝟙_ P)) fun c => ?_
    change inj E X X' c ▷ 𝟙_ P ≫ coendObj E X X' ◁ one E X' h ≫ mul E X' h =
      inj E X X' c ▷ 𝟙_ P ≫ (ρ_ (coendObj E X X')).hom
    rw [← whisker_exchange_assoc, one, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← tensorHom_def'_assoc, ← iota_family X' hE h c, iota_tensorHom_iota_mul X' hE h,
      whiskerLeft_unit_mulIota X' hE h, rightUnitor_naturality]
  mul_assoc := by
    refine tensorHom₃_hom_ext X' fun a b c => ?_
    rw [← tensorHom_id (mul E X' h), ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
      associator_naturality_assoc, ← id_tensorHom, ← Category.assoc (_ ⊗ₘ _),
      tensorHom_comp_tensorHom, Category.comp_id, ← iota_family X' hE h a,
      ← iota_family X' hE h b, ← iota_family X' hE h c, iota_tensorHom_iota_mul X' hE h,
      iota_tensorHom_iota_mul X' hE h, mulIota_assoc X' hE h]

end MonObj

end CanonicalAlgebra

end TensorCat
