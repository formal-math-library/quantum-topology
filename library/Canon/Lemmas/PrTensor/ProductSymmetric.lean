/-
A Deligne–Kelly product of symmetric braided tensor categories is symmetric.
-/
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.PrTensor.Cells

/-!
# Products of symmetric braided tensor categories

A presentation of a braided tensor category `P` as a Deligne–Kelly product of braided tensor
categories `A` and `B` carries the double braidings of `A` and `B` to those of `P` on the pure
tensors, and natural transformations between cocontinuous bilinear functors out of `P` are
determined by the pure tensors. So the double braiding of `P` is the identity as soon as
those of `A` and `B` are.

* `PrTensorLemmas.map_braiding_comp_braiding_of_product`: the double braiding on pure tensors.
* `PrTensorLemmas.symmetric_of_product`: a product of two symmetric braided tensor categories
  is symmetric.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor Functor.LaxMonoidal

variable {k : Type u} [Field k] {A B P : BrTensCat k}

/-- A presentation of a product of braided tensor categories carries double braidings to
double braidings: through the tensorator, the double braiding of `a ⊠ b` and `a' ⊠ b'` is the
image of the pair of the double braidings of `a`, `a'` and of `b`, `b'`. -/
theorem map_braiding_comp_braiding_of_product (T : BrTensCat.Product A B P) (a a' : A.carrier)
    (b b' : B.carrier) :
    μ T.functor (a, b) (a', b') ≫ T.functor.map
        (Prod.mkHom ((β_ a a').hom ≫ (β_ a' a).hom) ((β_ b b').hom ≫ (β_ b' b).hom)) =
      ((β_ (T.functor.obj (a, b)) (T.functor.obj (a', b'))).hom ≫
        (β_ (T.functor.obj (a', b')) (T.functor.obj (a, b))).hom) ≫
          μ T.functor (a, b) (a', b') := by
  have h₁ := T.isProdBraided a a' b b'
  have h₂ := T.isProdBraided a' a b' b
  have e : (Prod.mkHom ((β_ a a').hom ≫ (β_ a' a).hom) ((β_ b b').hom ≫ (β_ b' b).hom) :
      ((a ⊗ a', b ⊗ b') : A.carrier × B.carrier) ⟶ (a ⊗ a', b ⊗ b')) =
      Prod.mkHom (β_ a a').hom (β_ b b').hom ≫ Prod.mkHom (β_ a' a).hom (β_ b' b).hom := rfl
  rw [e, Functor.map_comp, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- A product of two symmetric braided tensor categories is symmetric: the double braiding is
the identity on all objects, since it is on the pure tensors. -/
theorem symmetric_of_product (T : BrTensCat.Product A B P)
    (hA : ∀ a a' : A.carrier, (β_ a a').hom ≫ (β_ a' a).hom = 𝟙 (a ⊗ a'))
    (hB : ∀ b b' : B.carrier, (β_ b b').hom ≫ (β_ b' b).hom = 𝟙 (b ⊗ b'))
    (x y : P.carrier) : (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) := by
  have := P.isPrTensor.locallyPresentable
  let l : curriedTensor P.carrier ⟶ curriedTensor P.carrier :=
    { app := fun x =>
        { app := fun y => (β_ x y).hom ≫ (β_ y x).hom
          naturality := fun y y' g => by
            change x ◁ g ≫ (β_ x y').hom ≫ (β_ y' x).hom = ((β_ x y).hom ≫ (β_ y x).hom) ≫ x ◁ g
            rw [BraidedCategory.braiding_naturality_right_assoc,
              BraidedCategory.braiding_naturality_left, Category.assoc] }
      naturality := fun x x' f => by
        ext y
        change f ▷ y ≫ (β_ x' y).hom ≫ (β_ y x').hom = ((β_ x y).hom ≫ (β_ y x).hom) ≫ f ▷ y
        rw [BraidedCategory.braiding_naturality_left_assoc,
          BraidedCategory.braiding_naturality_right, Category.assoc] }
  have h : l = 𝟙 _ := natTrans_ext_of_isDeligneKellyProduct₂ k
    T.isDeligneKellyProduct T.isDeligneKellyProduct
    P.isPrTensor.isCocontinuousBilinear_curriedTensor
    P.isPrTensor.isCocontinuousBilinear_curriedTensor fun p q => by
      have h₁ := map_braiding_comp_braiding_of_product T p.1 q.1 p.2 q.2
      rw [hA, hB] at h₁
      have h₂ : T.functor.map (Prod.mkHom (𝟙 (p.1 ⊗ q.1)) (𝟙 (p.2 ⊗ q.2))) = 𝟙 _ :=
        T.functor.map_id _
      rw [h₂] at h₁
      exact ((cancel_mono (μ T.functor p q)).1
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans h₁))).symm
  exact congrArg (fun σ => NatTrans.app (NatTrans.app σ x) y) h

end PrTensorLemmas

