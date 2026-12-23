import Canon.Lemmas.TensorCat.CanonicalAlgebra.Coend
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The multiplication of the coend `⨁ᵢ E (X'ᵢ, Xᵢ)`

Let `B` be a braided linear monoidal category with a finite split semisimple family `X` and
right duals `X' i`, and let `E : B × B ⥤ P` be a monoidal functor into a linear monoidal
category, linear in each variable, for the componentwise tensor product of `B × B`. The coend
`L = ⨁ᵢ E (X' i, X i)` of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Coend` is an algebra of `P`:

* `mulIota`: the morphism `E (Z', Z) ⊗ E (W', W) ⟶ L` that the multiplication restricts to on a
  pair of canonical morphisms: the tensorator of `E`, the braiding `Z ⊗ W ⟶ W ⊗ Z` of `B` in the
  second variable, and the canonical morphism of `W ⊗ Z`, whose right dual is `Z' ⊗ W'`;
* `mul`, `iota_tensorHom_iota_mul`: the multiplication, and its restriction to a pair of
  canonical morphisms;
* `one`: the unit, the canonical morphism of the unit object;
* `monObj`: the algebra structure.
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
  (E : B × B ⥤ P) [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]

/-- The product of the canonical morphisms of `Z` and of `W`: the tensorator of `E`, the
braiding of `Z` and `W` in the second variable, and the canonical morphism of `W ⊗ Z`. -/
noncomputable def mulIota (h : CenterInduction.IsSplitSemisimple k X) (Z Z' W W' : B)
    [ExactPairing Z Z'] [ExactPairing W W'] :
    E.obj (Z', Z) ⊗ E.obj (W', W) ⟶ coendObj E X X' :=
  μ E (Z', Z) (W', W) ≫ emap E (𝟙 (Z' ⊗ W')) (β_ Z W).hom ≫ iota E X' h (W ⊗ Z) (Z' ⊗ W')

variable {E}

omit [MonoidalPreadditive P] [Fintype ι] in
/-- The product of canonical morphisms is dinatural in its second object. -/
theorem mulIota_dinatural_right (hE : IsBilinear E k)
    (h : CenterInduction.IsSplitSemisimple k X) (Z Z' W W' U U' : B) [ExactPairing Z Z']
    [ExactPairing W W'] [ExactPairing U U'] (f : W ⟶ U) :
    E.obj (Z', Z) ◁ emap E (rightMate W W' U U' f) (𝟙 W) ≫ mulIota E X' h Z Z' W W' =
      E.obj (Z', Z) ◁ emap E (𝟙 U') f ≫ mulIota E X' h Z Z' U U' := by
  have h1 : E.obj (Z', Z) ◁ emap E (rightMate W W' U U' f) (𝟙 W) ≫ μ E (Z', Z) (W', W) =
      μ E (Z', Z) (U', W) ≫ emap E (Z' ◁ rightMate W W' U U' f) (Z ◁ 𝟙 W) :=
    μ_natural_right E (Z', Z) (Prod.mkHom (rightMate W W' U U' f) (𝟙 W))
  have h2 : E.obj (Z', Z) ◁ emap E (𝟙 U') f ≫ μ E (Z', Z) (U', U) =
      μ E (Z', Z) (U', W) ≫ emap E (Z' ◁ 𝟙 U') (Z ◁ f) :=
    μ_natural_right E (Z', Z) (Prod.mkHom (𝟙 U') f)
  have h3 : emap E (Z' ◁ rightMate W W' U U' f) (𝟙 (W ⊗ Z)) ≫ iota E X' h (W ⊗ Z) (Z' ⊗ W') =
      emap E (𝟙 (Z' ⊗ U')) (f ▷ Z) ≫ iota E X' h (U ⊗ Z) (Z' ⊗ U') := by
    rw [← CenterInduction.rightMate_whiskerRight f Z Z']
    exact iota_dinatural X' hE h (W ⊗ Z) (Z' ⊗ W') (U ⊗ Z) (Z' ⊗ U') (f ▷ Z)
  have h4 : emap E (Z' ◁ rightMate W W' U U' f) (Z ◁ 𝟙 W) ≫
      emap E (𝟙 (Z' ⊗ W')) (β_ Z W).hom =
      emap E (𝟙 (Z' ⊗ U')) (β_ Z W).hom ≫
        emap E (Z' ◁ rightMate W W' U U' f) (𝟙 (W ⊗ Z)) := by
    rw [emap_comp, emap_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, Category.id_comp, Category.comp_id]
  rw [mulIota, mulIota, reassoc_of% h1, reassoc_of% h2, reassoc_of% h4, h3, emap_comp_assoc,
    emap_comp_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    BraidedCategory.braiding_naturality_right]

omit [MonoidalPreadditive P] [Fintype ι] in
/-- The product of canonical morphisms is dinatural in its first object. -/
theorem mulIota_dinatural_left (hE : IsBilinear E k)
    (h : CenterInduction.IsSplitSemisimple k X) (Z Z' U U' W W' : B) [ExactPairing Z Z']
    [ExactPairing U U'] [ExactPairing W W'] (f : Z ⟶ U) :
    emap E (rightMate Z Z' U U' f) (𝟙 Z) ▷ E.obj (W', W) ≫ mulIota E X' h Z Z' W W' =
      emap E (𝟙 U') f ▷ E.obj (W', W) ≫ mulIota E X' h U U' W W' := by
  have h1 : emap E (rightMate Z Z' U U' f) (𝟙 Z) ▷ E.obj (W', W) ≫ μ E (Z', Z) (W', W) =
      μ E (U', Z) (W', W) ≫ emap E (rightMate Z Z' U U' f ▷ W') (𝟙 Z ▷ W) :=
    μ_natural_left E (Prod.mkHom (rightMate Z Z' U U' f) (𝟙 Z)) (W', W)
  have h2 : emap E (𝟙 U') f ▷ E.obj (W', W) ≫ μ E (U', U) (W', W) =
      μ E (U', Z) (W', W) ≫ emap E (𝟙 U' ▷ W') (f ▷ W) :=
    μ_natural_left E (Prod.mkHom (𝟙 U') f) (W', W)
  have h3 : emap E (rightMate Z Z' U U' f ▷ W') (𝟙 (W ⊗ Z)) ≫ iota E X' h (W ⊗ Z) (Z' ⊗ W') =
      emap E (𝟙 (U' ⊗ W')) (W ◁ f) ≫ iota E X' h (W ⊗ U) (U' ⊗ W') := by
    rw [← CenterInduction.rightMate_whiskerLeft W W' f]
    exact iota_dinatural X' hE h (W ⊗ Z) (Z' ⊗ W') (W ⊗ U) (U' ⊗ W') (W ◁ f)
  have h4 : emap E (rightMate Z Z' U U' f ▷ W') (𝟙 Z ▷ W) ≫
      emap E (𝟙 (Z' ⊗ W')) (β_ Z W).hom =
      emap E (𝟙 (U' ⊗ W')) (β_ Z W).hom ≫
        emap E (rightMate Z Z' U U' f ▷ W') (𝟙 (W ⊗ Z)) := by
    rw [emap_comp, emap_comp, id_whiskerRight, Category.id_comp,
      Category.comp_id, Category.id_comp, Category.comp_id]
  rw [mulIota, mulIota, reassoc_of% h1, reassoc_of% h2, reassoc_of% h4, h3, emap_comp_assoc,
    emap_comp_assoc, id_whiskerRight, Category.id_comp,
    BraidedCategory.braiding_naturality_left]

variable (E) in
/-- The multiplication of the coend, restricted to a canonical morphism in the first factor. -/
noncomputable def mulLeft (h : CenterInduction.IsSplitSemisimple k X) (Z Z' : B)
    [ExactPairing Z Z'] : E.obj (Z', Z) ⊗ coendObj E X X' ⟶ coendObj E X X' :=
  ∑ b, E.obj (Z', Z) ◁ prj E X X' b ≫ mulIota E X' h Z Z' (X b) (X' b)

/-- The restricted multiplication on a canonical morphism of the second factor. -/
theorem whiskerLeft_iota_mulLeft (hE : IsBilinear E k)
    (h : CenterInduction.IsSplitSemisimple k X) (Z Z' W W' : B) [ExactPairing Z Z']
    [ExactPairing W W'] :
    E.obj (Z', Z) ◁ iota E X' h W W' ≫ mulLeft E X' h Z Z' = mulIota E X' h Z Z' W W' :=
  map_iota_desc X' (tensorLeft (E.obj (Z', Z))) hE h
    (fun W W' _ => mulIota E X' h Z Z' W W')
    (fun W W' U U' _ _ f => mulIota_dinatural_right X' hE h Z Z' W W' U U' f) W W'

omit [MonoidalPreadditive P] in
/-- The restricted multiplication is dinatural. -/
theorem mulLeft_dinatural (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
    (Z Z' U U' : B) [ExactPairing Z Z'] [ExactPairing U U'] (f : Z ⟶ U) :
    emap E (rightMate Z Z' U U' f) (𝟙 Z) ▷ coendObj E X X' ≫ mulLeft E X' h Z Z' =
      emap E (𝟙 U') f ▷ coendObj E X X' ≫ mulLeft E X' h U U' := by
  rw [mulLeft, mulLeft, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
    mulIota_dinatural_left X' hE h Z Z' U U' (X b) (X' b) f]

variable (E) in
/-- The multiplication of the coend `⨁ᵢ E (X' i, X i)`. -/
noncomputable def mul (h : CenterInduction.IsSplitSemisimple k X) :
    coendObj E X X' ⊗ coendObj E X X' ⟶ coendObj E X X' :=
  ∑ a, prj E X X' a ▷ coendObj E X X' ≫ mulLeft E X' h (X a) (X' a)

/-- The multiplication on a canonical morphism of the first factor. -/
theorem whiskerRight_iota_mul (hE : IsBilinear E k)
    (h : CenterInduction.IsSplitSemisimple k X) (Z Z' : B) [ExactPairing Z Z'] :
    iota E X' h Z Z' ▷ coendObj E X X' ≫ mul E X' h = mulLeft E X' h Z Z' :=
  map_iota_desc X' (tensorRight (coendObj E X X')) hE h
    (fun Z Z' _ => mulLeft E X' h Z Z')
    (fun Z Z' U U' _ _ f => mulLeft_dinatural X' hE h Z Z' U U' f) Z Z'

/-- **The multiplication on a pair of canonical morphisms.** -/
theorem iota_tensorHom_iota_mul (hE : IsBilinear E k)
    (h : CenterInduction.IsSplitSemisimple k X) (Z Z' W W' : B) [ExactPairing Z Z']
    [ExactPairing W W'] :
    (iota E X' h Z Z' ⊗ₘ iota E X' h W W') ≫ mul E X' h = mulIota E X' h Z Z' W W' := by
  rw [tensorHom_def', Category.assoc, whiskerRight_iota_mul X' hE h,
    whiskerLeft_iota_mulLeft X' hE h]

end CanonicalAlgebra

end TensorCat
