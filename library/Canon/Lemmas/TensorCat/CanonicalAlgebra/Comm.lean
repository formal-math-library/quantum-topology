import Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid

/-!
# The coend `⨁ᵢ E (X'ᵢ, Xᵢ)` is a commutative algebra

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid`, let the target `P` be
braided and let the monoidal functor `E : B × B ⥤ P` be braided for the reverse braiding of the
first factor and the braiding of the second one.  Then the algebra `L = ⨁ᵢ E (X' i, X i)` is
commutative.

* `rightMate_braiding_hom`: for the tensor pairings, the mate of a braiding is the braiding of
  the duals;
* `braiding_comp_mulIota`: the product of two canonical morphisms does not depend on their
  order;
* `isCommMonObj`: the algebra `L` is commutative.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

section Mate

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- For the tensor pairings, the mate of the braiding of `X` and `Y` is the braiding of their
duals. -/
theorem rightMate_braiding_hom (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    rightMate (X ⊗ Y) (Y' ⊗ X') (Y ⊗ X) (X' ⊗ Y') (β_ X Y).hom = (β_ X' Y').hom := by
  symm
  apply CenterInduction.eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  have hA : Y ◁ η_ X X' =
      𝟙 _ ⊗≫ η_ X X' ▷ Y ⊗≫ X ◁ (β_ X' Y).hom ⊗≫ (β_ X Y).hom ▷ X' ⊗≫ 𝟙 _ := by
    have n := BraidedCategory.braiding_naturality_left (η_ X X') Y
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
    have e : Y ◁ η_ X X' = (ρ_ Y).hom ≫ (λ_ Y).inv ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ Y ◁ η_ X X' := by
      simp
    rw [e, ← n]
    monoidal
  have hB : η_ Y Y' ▷ X' =
      𝟙 _ ⊗≫ X' ◁ η_ Y Y' ⊗≫ (β_ X' Y).hom ▷ Y' ⊗≫ Y ◁ (β_ X' Y').hom ⊗≫ 𝟙 _ := by
    have n := BraidedCategory.braiding_naturality_right X' (η_ Y Y')
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
    have e : η_ Y Y' ▷ X' = (λ_ X').hom ≫ (ρ_ X').inv ≫ ((ρ_ X').hom ≫ (λ_ X').inv) ≫
        η_ Y Y' ▷ X' := by
      simp
    rw [e, ← n]
    monoidal
  calc
    _ = η_ Y Y' ⊗≫ (Y ◁ η_ X X') ▷ Y' ⊗≫ (Y ⊗ X) ◁ (β_ X' Y').hom := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Y Y' ≫ η_ X X' ▷ (Y ⊗ Y')) ⊗≫ X ◁ (β_ X' Y).hom ▷ Y' ⊗≫
          ((β_ X Y).hom ▷ (X' ⊗ Y') ≫ (Y ⊗ X) ◁ (β_ X' Y').hom) := by
      rw [hA]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X' ▷ 𝟙_ C ≫ (X ⊗ X') ◁ η_ Y Y') ⊗≫ X ◁ (β_ X' Y).hom ▷ Y' ⊗≫
          ((X ⊗ Y) ◁ (β_ X' Y').hom ≫ (β_ X Y).hom ▷ (Y' ⊗ X')) := by
      rw [whisker_exchange (η_ X X') (η_ Y Y'), ← whisker_exchange (β_ X Y).hom (β_ X' Y').hom]
    _ = η_ X X' ⊗≫ X ◁ (𝟙 (𝟙_ C ⊗ X') ⊗≫ X' ◁ η_ Y Y' ⊗≫ (β_ X' Y).hom ▷ Y' ⊗≫
          Y ◁ (β_ X' Y').hom ⊗≫ 𝟙 ((Y ⊗ Y') ⊗ X')) ⊗≫ (β_ X Y).hom ▷ (Y' ⊗ X') := by
      monoidal
    _ = _ := by
      rw [← hB]
      monoidal

end Mate

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [BraidedCategory P] [Preadditive P]
  [MonoidalPreadditive P] [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]
  (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
  (hβ : ∀ a a' b b' : B, μ E (a, b) (a', b') ≫ emap E (β_ a' a).inv (β_ b b').hom =
    (β_ (E.obj (a, b)) (E.obj (a', b'))).hom ≫ μ E (a', b') (a, b))

omit [MonoidalPreadditive P] [Fintype ι] in
include hE hβ in
/-- The product of two canonical morphisms does not depend on their order: the braiding of `P`
followed by the product in the other order is the product.  Here the functor `E` is braided for
the reverse braiding of its first variable and the braiding of its second variable. -/
theorem braiding_comp_mulIota (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W'] :
    (β_ (E.obj (Z', Z)) (E.obj (W', W))).hom ≫ mulIota E X' h W W' Z Z' =
      mulIota E X' h Z Z' W W' := by
  have hd : emap E (𝟙 (W' ⊗ Z')) (β_ W Z).hom ≫ iota E X' h (Z ⊗ W) (W' ⊗ Z') =
      emap E (β_ W' Z').hom (𝟙 (W ⊗ Z)) ≫ iota E X' h (W ⊗ Z) (Z' ⊗ W') := by
    rw [← rightMate_braiding_hom W W' Z Z']
    exact (iota_dinatural X' hE h (W ⊗ Z) (Z' ⊗ W') (Z ⊗ W) (W' ⊗ Z') (β_ W Z).hom).symm
  rw [mulIota, mulIota, ← reassoc_of% (hβ Z' W' Z W), hd, emap_comp_assoc, Iso.inv_hom_id,
    Category.comp_id]

include hE hβ in
/-- **The coend `⨁ᵢ E (X' i, X i)` is a commutative algebra** when `E` is braided for the
reverse braiding of its first variable and the braiding of its second variable. -/
theorem isCommMonObj : @IsCommMonObj P _ _ _ (coendObj E X X') (monObj E X' hE h) := by
  let _ := monObj E X' hE h
  refine ⟨tensorHom_hom_ext X' fun a b => ?_⟩
  change (inj E X X' a ⊗ₘ inj E X X' b) ≫ (β_ (coendObj E X X') (coendObj E X X')).hom ≫
    mul E X' h = (inj E X X' a ⊗ₘ inj E X X' b) ≫ mul E X' h
  rw [← iota_family X' hE h a, ← iota_family X' hE h b, iota_tensorHom_iota_mul X' hE h,
    BraidedCategory.braiding_naturality_assoc, iota_tensorHom_iota_mul X' hE h,
    braiding_comp_mulIota X' hE h hβ]

end CanonicalAlgebra

end TensorCat
