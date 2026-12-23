/-
The tensor product of the morphisms `kl` into the free modules over the coend, and the
monoidality of `toFst`.
-/
import Canon.Lemmas.TensorCat.CanonicalAlgebra.KleisliWhisker
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Swap

/-!
# Tensor products of morphisms into the free modules over the coend `⨁ᵢ E (X'ᵢ, Xᵢ)`

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Comm`, let `L = ⨁ᵢ E (X' i, X i)`,
a commutative algebra of the braided category `P`.  The free `L`-modules form a monoidal
category (`TensorCat.FreeMod`): the tensor product of two morphisms `f : V ⟶ V' ⊗ L` and
`g : W ⟶ W' ⊗ L` is `f` whiskered by `W`, with its factor `L` moved to the right by the inverse
braiding, followed by `g` whiskered by `V'`, the two factors `L` being multiplied.

* `kl_tensor`: the tensor product of two morphisms `kl`, between the tensorators of `E`, is the
  morphism `kl` of the tensor products in `B`.
* `toFst_tensor`, `toFst_unit`: the isomorphisms `toFst b : E (𝟙, b) ⟶ E (b, 𝟙) ⊗ L` of free
  modules are monoidal in `b`, for the tensorators of the functors `b ↦ E (𝟙, b)` and
  `b ↦ E (b, 𝟙)`: the two braidings that the tensor product introduces in the second variable
  cancel, and those of the first variable are braidings with the unit object.

The statements are written in `P`, with the composites of `TensorCat.FreeMod` spelled out and
associated to the right, as in `kl_comp`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

section Braid

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

/-- The first component of the tensor product of two morphisms `toFst`: the coevaluation of
the tensor pairing. -/
theorem toFst_tensor_fst (b b' c c' : B) [ExactPairing b b'] [ExactPairing c c'] :
    (η_ b b' ▷ 𝟙_ B ≫ (α_ b b' (𝟙_ B)).hom ≫ b ◁ (β_ b' (𝟙_ B)).hom ≫ (α_ b (𝟙_ B) b').inv ≫
        (b ◁ η_ c c' ≫ (α_ b c c').inv) ▷ b' ≫ (α_ (b ⊗ c) c' b').hom) ≫
        𝟙 (b ⊗ c) ▷ (c' ⊗ b') =
      (λ_ (𝟙_ B)).hom ≫ η_ (b ⊗ c) (c' ⊗ b') := by
  rw [ExactPairing.tensor_coevaluation, braiding_tensorUnit_right]
  monoidal

/-- The second component of the tensor product of two morphisms `toFst`: the two braidings
cancel. -/
theorem toFst_tensor_snd (b c : B) :
    ((λ_ b).inv ▷ c ≫ (α_ (𝟙_ B) b c).hom ≫ 𝟙_ B ◁ (β_ c b).inv ≫ (α_ (𝟙_ B) c b).inv ≫
        (𝟙_ B ◁ (λ_ c).inv ≫ (α_ (𝟙_ B) (𝟙_ B) c).inv) ▷ b ≫ (α_ (𝟙_ B ⊗ 𝟙_ B) c b).hom ≫
        (𝟙_ B ⊗ 𝟙_ B) ◁ (β_ c b).hom) ≫ (λ_ (𝟙_ B)).hom ▷ (b ⊗ c) =
      𝟙 (b ⊗ c) ≫ (λ_ (b ⊗ c)).inv := by
  have key : ∀ (f : b ⊗ c ⟶ c ⊗ b) (f' : c ⊗ b ⟶ b ⊗ c),
      ((λ_ b).inv ▷ c ≫ (α_ (𝟙_ B) b c).hom ≫ 𝟙_ B ◁ f ≫ (α_ (𝟙_ B) c b).inv ≫
        (𝟙_ B ◁ (λ_ c).inv ≫ (α_ (𝟙_ B) (𝟙_ B) c).inv) ▷ b ≫ (α_ (𝟙_ B ⊗ 𝟙_ B) c b).hom ≫
        (𝟙_ B ⊗ 𝟙_ B) ◁ f') ≫ (λ_ (𝟙_ B)).hom ▷ (b ⊗ c) =
      (f ≫ f') ≫ (λ_ (b ⊗ c)).inv := by
    intro f f'
    monoidal
  rw [key, Iso.inv_hom_id]

end Braid

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [BraidedCategory P] [Preadditive P]
  [MonoidalPreadditive P] [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]
  (h : CenterInduction.IsSplitSemisimple k X)
  (hβ : ∀ a a' b b' : B, μ E (a, b) (a', b') ≫ emap E (β_ a' a).inv (β_ b b').hom =
    (β_ (E.obj (a, b)) (E.obj (a', b'))).hom ≫ μ E (a', b') (a, b))

include hβ in
/-- **The tensor product of two morphisms `kl`**, as morphisms of free modules over the coend
`L`: the first one whiskered on the right, the second one whiskered on the left, composed by
the multiplication of `L`.  Between the tensorators of `E` it is the morphism `kl` of the
tensor products in `B`, with the braidings of `B` that move the dual objects to the right. -/
theorem kl_tensor (hE : IsBilinear E k) {v₁ v₂ w₁ w₂ v₁' v₂' w₁' w₂' : B} (Z Z' W W' : B)
    [ExactPairing Z Z'] [ExactPairing W W'] (a : v₁ ⟶ w₁ ⊗ Z') (g : v₂ ⟶ w₂ ⊗ Z)
    (a' : v₁' ⟶ w₁' ⊗ W') (g' : v₂' ⟶ w₂' ⊗ W) :
    kl E X' h Z Z' a g ▷ E.obj (v₁', v₂') ≫
        FreeMod.slide (coendObj E X X') (E.obj (w₁, w₂)) (E.obj (v₁', v₂')) ≫
        (E.obj (w₁, w₂) ◁ kl E X' h W W' a' g' ≫
          (α_ (E.obj (w₁, w₂)) (E.obj (w₁', w₂')) (coendObj E X X')).inv) ▷ coendObj E X X' ≫
        (α_ (E.obj (w₁, w₂) ⊗ E.obj (w₁', w₂')) (coendObj E X X') (coendObj E X X')).hom ≫
        (E.obj (w₁, w₂) ⊗ E.obj (w₁', w₂')) ◁ mul E X' h ≫
        μ E (w₁, w₂) (w₁', w₂') ▷ coendObj E X X' =
      μ E (v₁, v₂) (v₁', v₂') ≫ kl E X' h (Z ⊗ W) (W' ⊗ Z')
        (a ▷ v₁' ≫ (α_ w₁ Z' v₁').hom ≫ w₁ ◁ (β_ Z' v₁').hom ≫ (α_ w₁ v₁' Z').inv ≫
          (w₁ ◁ a' ≫ (α_ w₁ w₁' W').inv) ▷ Z' ≫ (α_ (w₁ ⊗ w₁') W' Z').hom)
        (g ▷ v₂' ≫ (α_ w₂ Z v₂').hom ≫ w₂ ◁ (β_ v₂' Z).inv ≫ (α_ w₂ v₂' Z).inv ≫
          (w₂ ◁ g' ≫ (α_ w₂ w₂' W).inv) ▷ Z ≫ (α_ (w₂ ⊗ w₂') W Z).hom ≫
          (w₂ ⊗ w₂') ◁ (β_ W Z).hom) := by
  have hA : (α_ (E.obj (w₁, w₂) ⊗ E.obj (w₁', w₂')) (coendObj E X X') (coendObj E X X')).hom ≫
      (E.obj (w₁, w₂) ⊗ E.obj (w₁', w₂')) ◁ mul E X' h ≫
      μ E (w₁, w₂) (w₁', w₂') ▷ coendObj E X X' =
      (μ E (w₁, w₂) (w₁', w₂') ▷ coendObj E X X') ▷ coendObj E X X' ≫
        (α_ (E.obj (w₁ ⊗ w₁', w₂ ⊗ w₂')) (coendObj E X X') (coendObj E X X')).hom ≫
        E.obj (w₁ ⊗ w₁', w₂ ⊗ w₂') ◁ mul E X' h := by
    rw [whisker_exchange, ← associator_naturality_left_assoc]
    rfl
  have hB := whiskerLeft_kl (E := E) X' h w₁ w₂ W W' a' g'
  have hC := kl_whiskerRight (E := E) X' h hβ Z Z' a g v₁' v₂'
  have hD := kl_comp X' hE h Z Z' W W'
    (a ▷ v₁' ≫ (α_ w₁ Z' v₁').hom ≫ w₁ ◁ (β_ Z' v₁').hom ≫ (α_ w₁ v₁' Z').inv)
    (g ▷ v₂' ≫ (α_ w₂ Z v₂').hom ≫ w₂ ◁ (β_ v₂' Z).inv ≫ (α_ w₂ v₂' Z).inv)
    (w₁ ◁ a' ≫ (α_ w₁ w₁' W').inv) (w₂ ◁ g' ≫ (α_ w₂ w₂' W).inv)
  simp only [Category.assoc] at hD
  rw [← hD, hA, ← comp_whiskerRight_assoc, Category.assoc, hB, comp_whiskerRight_assoc,
    reassoc_of% hC]

include hβ in
/-- **`toFst` is monoidal.**  The tensor product of the morphisms `toFst` of `b` and of `c`, as
morphisms of free modules over the coend `L`, followed by the tensorator of the functor
`b ↦ E (b, 𝟙)`, is the tensorator of the functor `b ↦ E (𝟙, b)` followed by the morphism
`toFst` of `b ⊗ c`, for the tensor pairing of `b ⊗ c` with `c' ⊗ b'`. -/
theorem toFst_tensor (hE : IsBilinear E k) (b b' c c' : B) [ExactPairing b b']
    [ExactPairing c c'] :
    toFst E X' h b b' ▷ E.obj (𝟙_ B, c) ≫
        FreeMod.slide (coendObj E X X') (E.obj (b, 𝟙_ B)) (E.obj (𝟙_ B, c)) ≫
        (E.obj (b, 𝟙_ B) ◁ toFst E X' h c c' ≫
          (α_ (E.obj (b, 𝟙_ B)) (E.obj (c, 𝟙_ B)) (coendObj E X X')).inv) ▷ coendObj E X X' ≫
        (α_ (E.obj (b, 𝟙_ B) ⊗ E.obj (c, 𝟙_ B)) (coendObj E X X') (coendObj E X X')).hom ≫
        (E.obj (b, 𝟙_ B) ⊗ E.obj (c, 𝟙_ B)) ◁ mul E X' h ≫
        (μ E (b, 𝟙_ B) (c, 𝟙_ B) ≫ emap E (𝟙 (b ⊗ c)) (λ_ (𝟙_ B)).hom) ▷ coendObj E X X' =
      μ E (𝟙_ B, b) (𝟙_ B, c) ≫ emap E (λ_ (𝟙_ B)).hom (𝟙 (b ⊗ c)) ≫
        toFst E X' h (b ⊗ c) (c' ⊗ b') := by
  have hT := kl_tensor X' h hβ hE b b' c c' (η_ b b') (λ_ b).inv (η_ c c') (λ_ c).inv
  rw [toFst, toFst, toFst, comp_whiskerRight (μ E (b, 𝟙_ B) (c, 𝟙_ B)), reassoc_of% hT,
    kl_comp_whiskerRight_emap, emap_comp_kl, toFst_tensor_fst, toFst_tensor_snd]

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory P]
  [MonoidalPreadditive P] [Linear k P] [Fintype ι] in
/-- The morphism `toFst` of the unit object is the unit of the free module on `E (𝟙, 𝟙)`. -/
theorem toFst_unit :
    toFst E X' h (𝟙_ B) (𝟙_ B) =
      (ρ_ (E.obj (𝟙_ B, 𝟙_ B))).inv ≫ E.obj (𝟙_ B, 𝟙_ B) ◁ one E X' h := by
  have hη : η_ (𝟙_ B) (𝟙_ B) = (ρ_ (𝟙_ B)).inv := rfl
  rw [toFst, hη, unitors_inv_equal, kl_unit]

end CanonicalAlgebra

end TensorCat
