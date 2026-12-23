/-
The regular central functor of a braided category and the reversed tensor product.
-/
import Canon.Lemmas.Links5.ReverseCenter
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.Ribbon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The regular central functor and the reversed tensor product

A braided category `C` is monoidally equivalent to itself with the reversed tensor product, by
the identity functor with the braiding `y ⊗ x ⟶ x ⊗ y` or with the inverse braiding as tensor
comparison. This file has the braid identities by which this equivalence carries the regular
central functor `(b, a) ↦ (b, β_{b,-}) ⊗ (a, β_{-,a}⁻¹)` of `C` to the functor `(b, a) ↦ a ⊗ b`
with the inverse half-braidings. With a twist `θ` of `C` the isomorphisms `b ⊗ a ≅ a ⊗ b` can be
changed by `θ_b`.

* `Published5Lemmas.reverseIdMonoidal C`: the identity functor is monoidal.
* `braiding_comp_tensorμ_comp_braiding_inv`, `braiding_inv_comp_tensorμ_comp_braiding`,
  `comp_tensorμ_comp_whiskerLeft`: the tensor comparisons correspond.
* `halfBraiding_regularFunctor_reverse`, `halfBraiding_regularFunctor_reverse'`,
  `halfBraiding_regularFunctor_comp_whiskerLeft`: the half-braidings correspond.
* `tensorHom_eq_of_regularFunctor_μ_comp_eq`: the tensor comparison of the regular central functor
  can be cancelled.
-/

namespace Published5Lemmas

open CategoryTheory MonoidalCategory PrTensorLemmas BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable (C) in
/-- The identity functor of a braided category, to the same category with the reversed tensor
product, is monoidal: its tensor comparison at `x` and `y` is the braiding `y ⊗ x ⟶ x ⊗ y`. -/
@[instance_reducible]
def reverseIdMonoidal : @Functor.Monoidal C _ _ C _ (reverseMonoidal C) (𝟭 C) :=
  @Functor.CoreMonoidal.toMonoidal C _ _ C _ (reverseMonoidal C) (𝟭 C)
    (@Functor.CoreMonoidal.mk C _ _ C _ (reverseMonoidal C) (𝟭 C) (Iso.refl _)
      (fun x y => β_ y x)
      (fun f z => braiding_naturality_right z f)
      (fun z f => braiding_naturality_left f z)
      (fun x y z => by
        change z ◁ (β_ y x).hom ≫ (β_ z (x ⊗ y)).hom ≫ (α_ x y z).hom =
          (α_ z y x).inv ≫ (β_ z y).hom ▷ x ≫ (β_ (y ⊗ z) x).hom
        simp [BraidedCategory.yang_baxter])
      (fun x => by
        change (ρ_ x).hom = x ◁ 𝟙 (𝟙_ C) ≫ (β_ x (𝟙_ C)).hom ≫ (λ_ x).hom
        simp)
      (fun x => by
        change (λ_ x).hom = 𝟙 (𝟙_ C) ▷ x ≫ (β_ (𝟙_ C) x).hom ≫ (ρ_ x).hom
        simp))

/-- The middle-four exchange for the inverse braiding between the braiding of the two pairs and
the inverse braiding of the exchanged pairs. -/
theorem braiding_comp_tensorμ_comp_braiding_inv (b a b' a' : C) :
    (β_ (b' ⊗ a') (b ⊗ a)).hom ≫ @tensorμ C _ _ (reverseBraiding C) b a b' a' ≫
        (β_ (a ⊗ a') (b ⊗ b')).inv =
      ((β_ a' b').inv ⊗ₘ (β_ a b).inv) ≫ @tensorμ C _ _ (reverseBraiding C) a' b' a b ≫
        ((β_ a' a).hom ⊗ₘ (β_ b' b).hom) := by
  have key : ∀ [BraidedCategory C], tensorμ b a b' a' ≫ (β_ (b ⊗ b') (a ⊗ a')).hom ≫
        ((β_ a a').hom ⊗ₘ (β_ b b').hom) =
      (β_ (b ⊗ a) (b' ⊗ a')).hom ≫ ((β_ b' a').hom ⊗ₘ (β_ b a).hom) ≫ tensorμ a' b' a b := by
    intro _
    rw [← braiding_naturality]
    simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom, tensorHom_def]
    monoidal
  have h : @tensorμ C _ _ (reverseBraiding C) b a b' a' ≫ (β_ (a ⊗ a') (b ⊗ b')).inv ≫
        ((β_ a' a).inv ⊗ₘ (β_ b' b).inv) =
      (β_ (b' ⊗ a') (b ⊗ a)).inv ≫ ((β_ a' b').inv ⊗ₘ (β_ a b).inv) ≫
        @tensorμ C _ _ (reverseBraiding C) a' b' a b := @key (reverseBraiding C)
  have h' := congrArg (fun f => (β_ (b' ⊗ a') (b ⊗ a)).hom ≫ f ≫
    ((β_ a' a).hom ⊗ₘ (β_ b' b).hom)) h
  simpa using h'

/-- The middle-four exchange for the inverse braiding between the inverse braiding of the two
pairs and the braiding of the exchanged pairs. -/
theorem braiding_inv_comp_tensorμ_comp_braiding (b a b' a' : C) :
    (β_ (b ⊗ a) (b' ⊗ a')).inv ≫ @tensorμ C _ _ (reverseBraiding C) b a b' a' ≫
        (β_ (b ⊗ b') (a ⊗ a')).hom =
      ((β_ b' a').hom ⊗ₘ (β_ b a).hom) ≫ @tensorμ C _ _ (reverseBraiding C) a' b' a b ≫
        ((β_ a a').inv ⊗ₘ (β_ b b').inv) := by
  have key : ∀ [BraidedCategory C], (β_ (b' ⊗ a') (b ⊗ a)).hom ≫ tensorμ b a b' a' ≫
        (β_ (a ⊗ a') (b ⊗ b')).inv =
      ((β_ a' b').inv ⊗ₘ (β_ a b).inv) ≫ tensorμ a' b' a b ≫
        ((β_ a' a).hom ⊗ₘ (β_ b' b).hom) := by
    intro _
    have h : ((β_ a' b').hom ⊗ₘ (β_ a b).hom) ≫ (β_ (b' ⊗ a') (b ⊗ a)).hom ≫ tensorμ b a b' a' =
        tensorμ a' b' a b ≫ ((β_ a' a).hom ⊗ₘ (β_ b' b).hom) ≫ (β_ (a ⊗ a') (b ⊗ b')).hom := by
      rw [braiding_naturality_assoc]
      simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom, tensorHom_def]
      monoidal
    have h' := congrArg (fun f => ((β_ a' b').inv ⊗ₘ (β_ a b).inv) ≫ f ≫
      (β_ (a ⊗ a') (b ⊗ b')).inv) h
    simpa using h'
  exact @key (reverseBraiding C)

/-- A twist at a tensor product, after the inverse of the braiding. -/
theorem braiding_inv_comp_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (x y : C) :
    (β_ x y).inv ≫ θ.hom.app (x ⊗ y) = (θ.hom.app y ⊗ₘ θ.hom.app x) ≫ (β_ y x).hom := by
  rw [hθ x y, Iso.inv_hom_id_assoc]
  exact (braiding_naturality (θ.hom.app y) (θ.hom.app x)).symm

/-- The inverse of a twist at a tensor product, after the braiding. -/
theorem braiding_comp_twist_inv {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (x y : C) :
    (β_ y x).hom ≫ θ.inv.app (x ⊗ y) = (θ.inv.app y ⊗ₘ θ.inv.app x) ≫ (β_ x y).inv := by
  have h : (θ.inv.app y ⊗ₘ θ.inv.app x) ≫ (θ.hom.app y ⊗ₘ θ.hom.app x) = 𝟙 (y ⊗ x) := by simp
  have h : ((θ.inv.app y ⊗ₘ θ.inv.app x) ≫ (β_ x y).inv) ≫ θ.hom.app (x ⊗ y) = (β_ y x).hom := by
    rw [Category.assoc, braiding_inv_comp_twist hθ, reassoc_of% h]
  rw [← h, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

omit [BraidedCategory C] in
/-- A natural isomorphism `b ⊗ a ⟶ a ⊗ b` followed by a natural endomorphism of `b` is natural. -/
theorem tensorHom_comp_comp_whiskerLeft {b a b' a' : C} {f : b ⟶ b'} {g : a ⟶ a'}
    {u : b ⊗ a ⟶ a ⊗ b} {u' : b' ⊗ a' ⟶ a' ⊗ b'} (h : (f ⊗ₘ g) ≫ u' = u ≫ (g ⊗ₘ f))
    {t : b ⟶ b} {t' : b' ⟶ b'} (ht : f ≫ t' = t ≫ f) :
    (f ⊗ₘ g) ≫ u' ≫ a' ◁ t' = (u ≫ a ◁ t) ≫ (g ⊗ₘ f) := by
  rw [reassoc_of% h, tensorHom_comp_whiskerLeft, ht, ← whiskerLeft_comp_tensorHom, Category.assoc]

/-- A correspondence between two middle-four exchanges can be followed by endomorphisms `t` of `b`
and `b'`, if it is known how `t` behaves on `b ⊗ b'`. -/
theorem comp_tensorμ_comp_whiskerLeft {t : ∀ x : C, x ⟶ x} {b a b' a' : C}
    {l : (b' ⊗ a') ⊗ (b ⊗ a) ⟶ (b ⊗ a) ⊗ (b' ⊗ a')} {m : (b ⊗ b') ⊗ (a ⊗ a') ⟶ (a ⊗ a') ⊗ (b ⊗ b')}
    {u' : b' ⊗ a' ⟶ a' ⊗ b'} {u : b ⊗ a ⟶ a ⊗ b} {v : a' ⊗ a ⟶ a ⊗ a'}
    {w w' : b' ⊗ b ⟶ b ⊗ b'}
    (h : l ≫ tensorμ b a b' a' ≫ m = (u' ⊗ₘ u) ≫ tensorμ a' b' a b ≫ (v ⊗ₘ w))
    (ht : w ≫ t (b ⊗ b') = (t b' ⊗ₘ t b) ≫ w') :
    l ≫ tensorμ b a b' a' ≫ m ≫ (a ⊗ a') ◁ t (b ⊗ b') =
      ((u' ≫ a' ◁ t b') ⊗ₘ (u ≫ a ◁ t b)) ≫ tensorμ a' b' a b ≫ (v ⊗ₘ w') := by
  have h := congrArg (· ≫ (a ⊗ a') ◁ t (b ⊗ b')) h
  have n := tensorμ_natural (𝟙 a') (t b') (𝟙 a) (t b)
  simp only [Category.assoc] at h
  rw [id_tensorHom, id_tensorHom, id_tensorHom_id] at n
  rw [h, tensorHom_comp_whiskerLeft, ht, ← tensorHom_comp_tensorHom, Category.assoc,
    reassoc_of% n, id_tensorHom, ← whiskerLeft_comp_tensorHom]

/-- The inverse half-braiding of `a ⊗ b` in the regular central functor corresponds to the
half-braiding of `b ⊗ a`, through the braidings with `x` and the inverse braiding of `a` and
`b`. -/
theorem halfBraiding_regularFunctor_reverse (b a x : C) :
    x ◁ (β_ a b).inv ≫ (((regularFunctor C).obj (a, b)).2.β x).inv =
      (β_ x (b ⊗ a)).hom ≫ (((regularFunctor C).obj (b, a)).2.β x).hom ≫
        (β_ (b ⊗ a) x).inv ≫ (β_ a b).inv ▷ x := by
  have key : x ◁ (β_ a b).inv = ((β_ x (b ⊗ a)).hom ≫ ((α_ b a x).hom ≫ (b ◁ (β_ x a).inv) ≫
      (α_ b x a).inv ≫ ((β_ b x).hom ▷ a) ≫ (α_ x b a).hom) ≫ (β_ (b ⊗ a) x).inv ≫
        (β_ a b).inv ▷ x) ≫ ((α_ a b x).hom ≫ (a ◁ (β_ x b).inv) ≫
      (α_ a x b).inv ≫ ((β_ a x).hom ▷ b) ≫ (α_ x a b).hom) := by
    have h := braiding_inv_naturality_left (β_ x b).hom a
    simp at h
    simp [reassoc_of% h]
  exact (Iso.comp_inv_eq (((regularFunctor C).obj (a, b)).2.β x)).2 key

/-- The inverse half-braiding of `a ⊗ b` in the regular central functor corresponds to the
half-braiding of `b ⊗ a`, through the inverse braidings with `x` and the braiding of `b` and
`a`. -/
theorem halfBraiding_regularFunctor_reverse' (b a x : C) :
    x ◁ (β_ b a).hom ≫ (((regularFunctor C).obj (a, b)).2.β x).inv =
      (β_ (b ⊗ a) x).inv ≫ (((regularFunctor C).obj (b, a)).2.β x).hom ≫
        (β_ x (b ⊗ a)).hom ≫ (β_ b a).hom ▷ x := by
  have key : x ◁ (β_ b a).hom = ((β_ (b ⊗ a) x).inv ≫ ((α_ b a x).hom ≫ (b ◁ (β_ x a).inv) ≫
      (α_ b x a).inv ≫ ((β_ b x).hom ▷ a) ≫ (α_ x b a).hom) ≫ (β_ x (b ⊗ a)).hom ≫
        (β_ b a).hom ▷ x) ≫ ((α_ a b x).hom ≫ (a ◁ (β_ x b).inv) ≫
      (α_ a x b).inv ≫ ((β_ a x).hom ▷ b) ≫ (α_ x a b).hom) := by
    have h : b ◁ (β_ x a).hom ≫ b ◁ (β_ a x).hom ≫ (α_ b x a).inv ≫ (β_ b x).hom ▷ a ≫
        (α_ x b a).hom ≫ x ◁ (β_ b a).hom ≫ (α_ x a b).inv =
      (α_ b x a).inv ≫ (β_ b x).hom ▷ a ≫ (α_ x b a).hom ≫ x ◁ (β_ b a).hom ≫ (α_ x a b).inv ≫
        (β_ x a).hom ▷ b ≫ (β_ a x).hom ▷ b := by
      simpa using braiding_naturality_right b ((β_ x a).hom ≫ (β_ a x).hom)
    simp only [Category.assoc]
    rw [← reassoc_of% (braiding_naturality_right x (β_ b a).hom)]
    simp
    rw [← cancel_mono (α_ x a b).inv]
    simp [← h]
  exact (Iso.comp_inv_eq (((regularFunctor C).obj (a, b)).2.β x)).2 key

/-- A correspondence between the half-braiding of `b ⊗ a` and the inverse half-braiding of `a ⊗ b`
can be followed by an endomorphism of `b`. -/
theorem halfBraiding_regularFunctor_comp_whiskerLeft {b a x y z : C} {u : b ⊗ a ⟶ a ⊗ b}
    {l : x ⊗ (b ⊗ a) ⟶ y} {m : y ⟶ z} {n : z ⟶ (b ⊗ a) ⊗ x}
    (h : x ◁ u ≫ (((regularFunctor C).obj (a, b)).2.β x).inv = l ≫ m ≫ n ≫ u ▷ x) (t : b ⟶ b) :
    x ◁ (u ≫ a ◁ t) ≫ (((regularFunctor C).obj (a, b)).2.β x).inv =
      l ≫ m ≫ n ≫ (u ≫ a ◁ t) ▷ x := by
  have h' : x ◁ a ◁ t ≫ (((regularFunctor C).obj (a, b)).2.β x).inv =
      (((regularFunctor C).obj (a, b)).2.β x).inv ≫ (a ◁ t) ▷ x := by
    rw [← id_tensorHom a t]
    exact center_comm_inv ((regularFunctor C).map (Prod.mkHom (𝟙 a) t)) x
  have h'' : (l ≫ m ≫ n ≫ u ▷ x) ≫ (a ◁ t) ▷ x = l ≫ m ≫ n ≫ (u ≫ a ◁ t) ▷ x := by simp
  refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans h'')

/-- Two pairs of morphisms that agree under the regular central functor after its tensor comparison
have the same tensor product. -/
theorem tensorHom_eq_of_regularFunctor_μ_comp_eq (p q : C × C) {r : C × C} (f g : p ⊗ q ⟶ r)
    (h : (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (regularFunctor C)
          (regularFunctorMonoidal C).toLaxMonoidal p q).f ≫ ((regularFunctor C).map f).f =
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (regularFunctor C)
          (regularFunctorMonoidal C).toLaxMonoidal p q).f ≫ ((regularFunctor C).map g).f) :
    f.1 ⊗ₘ f.2 = g.1 ⊗ₘ g.2 := by
  have e := regularFunctor_μ_f C p q
  have h' : @tensorμ C _ _ (reverseBraiding C) p.1 p.2 q.1 q.2 ≫ (f.1 ⊗ₘ f.2) =
      @tensorμ C _ _ (reverseBraiding C) p.1 p.2 q.1 q.2 ≫ (g.1 ⊗ₘ g.2) :=
    (congrArg (· ≫ _) e.symm).trans (h.trans (congrArg (· ≫ _) e))
  have := @TensorCat.isIso_tensorμ C _ _ (reverseBraiding C) p.1 p.2 q.1 q.2
  exact (cancel_epi _).1 h'

omit [BraidedCategory C] in
/-- Morphisms that agree after tensoring on the right with the square of the unit object agree. -/
theorem eq_of_tensorHom_id_tensorUnit {x y : C} {f g : x ⟶ y}
    (h : f ⊗ₘ 𝟙 (𝟙_ C ⊗ 𝟙_ C) = g ⊗ₘ 𝟙 (𝟙_ C ⊗ 𝟙_ C)) : f = g := by
  rwa [tensorHom_id, tensorHom_id, whiskerRight_tensor, whiskerRight_tensor, cancel_epi,
    cancel_mono, whiskerRight_iff, whiskerRight_iff] at h

omit [BraidedCategory C] in
/-- Morphisms that agree after tensoring on the left with the square of the unit object agree. -/
theorem eq_of_id_tensorUnit_tensorHom {x y : C} {f g : x ⟶ y}
    (h : 𝟙 (𝟙_ C ⊗ 𝟙_ C) ⊗ₘ f = 𝟙 (𝟙_ C ⊗ 𝟙_ C) ⊗ₘ g) : f = g := by
  rwa [id_tensorHom, id_tensorHom, tensor_whiskerLeft, tensor_whiskerLeft, cancel_epi,
    cancel_mono, whiskerLeft_iff, whiskerLeft_iff] at h

end Published5Lemmas
