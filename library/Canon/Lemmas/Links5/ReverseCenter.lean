/-
The centre of a monoidal category and the centre of the same category with the tensor product
taken in the other order.
-/
import Canon.Lemmas.PrTensor.ReverseMonoidal
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The centre for the reversed tensor product

The inverse of a half-braiding `z ⊗ x ≅ x ⊗ z` is a half-braiding of `z` for the reversed
tensor product. So an object of the centre of `C` gives one of the centre of `C` with the
reversed tensor product.

* `Published5Lemmas.reverseCenter C`: the functor `(z, β) ↦ (z, β⁻¹)`.
* `Published5Lemmas.reverseCenterMonoidal C`: a braiding of the centre of `C` makes it monoidal.
* `Published5Lemmas.isProdBraided_swap_comp`: composing a braided functor of two variables with a
  functor that is braided for the inverse braiding, and exchanging the variables.
-/

namespace Published5Lemmas

open CategoryTheory MonoidalCategory PrTensorLemmas

open Functor.LaxMonoidal

universe v u

section HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverse of a half-braiding at a tensor product. -/
theorem halfBraiding_tensor_inv {z : C} (h : HalfBraiding z) (x y : C) :
    (h.β (x ⊗ y)).inv = (α_ x y z).hom ≫ (x ◁ (h.β y).inv) ≫ (α_ x z y).inv ≫
      ((h.β x).inv ▷ y) ≫ (α_ z x y).hom := by
  have e : h.β (x ⊗ y) = (α_ z x y).symm ≪≫ whiskerRightIso (h.β x) y ≪≫ α_ x z y ≪≫
      whiskerLeftIso x (h.β y) ≪≫ (α_ x y z).symm := Iso.ext (by simp)
  rw [e]
  simp

/-- The inverse of a half-braiding is natural. -/
theorem halfBraiding_naturality_inv {z : C} (h : HalfBraiding z) {x y : C} (f : x ⟶ y) :
    (f ▷ z) ≫ (h.β y).inv = (h.β x).inv ≫ (z ◁ f) := by
  rw [Iso.comp_inv_eq, Category.assoc, h.naturality, Iso.inv_hom_id_assoc]

/-- A morphism of the centre commutes with the inverses of the half-braidings. -/
theorem center_comm_inv {z w : Center C} (f : z ⟶ w) (x : C) :
    (x ◁ f.f) ≫ (w.2.β x).inv = (z.2.β x).inv ≫ (f.f ▷ x) := by
  rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc]

/-- The inverse of the half-braiding of a tensor product in the centre. -/
theorem center_tensor_β_inv (w z : Center C) (x : C) :
    ((w ⊗ z).2.β x).inv = (α_ x w.1 z.1).inv ≫ ((w.2.β x).inv ▷ z.1) ≫ (α_ w.1 x z.1).hom ≫
      (w.1 ◁ (z.2.β x).inv) ≫ (α_ w.1 z.1 x).inv := by
  simp [Center.tensor_β]

/-- The inverse of a half-braiding of `z`, as a half-braiding of `z` for the reversed tensor
product. -/
def reverseHalfBraiding {z : C} (h : HalfBraiding z) : @HalfBraiding C _ (reverseMonoidal C) z :=
  @HalfBraiding.mk C _ (reverseMonoidal C) z (fun x => (h.β x).symm)
    (fun x y => halfBraiding_tensor_inv h y x) (fun f => halfBraiding_naturality_inv h f)

variable (C) in
/-- The functor `(z, β) ↦ (z, β⁻¹)` from the centre of `C` to the centre of `C` with the
reversed tensor product. -/
def reverseCenter : Center C ⥤ @Center C _ (reverseMonoidal C) where
  obj z := ⟨z.1, reverseHalfBraiding z.2⟩
  map f := @Center.Hom.mk C _ (reverseMonoidal C) _ _ f.f (center_comm_inv f)

/-- An isomorphism from `w ⊗ z` in the centre, as an isomorphism from the tensor product of `z`
and `w` in the centre for the reversed tensor product. -/
def reverseCenterTensorIso {z w v : Center C} (e : w ⊗ z ≅ v) :
    (reverseCenter C).obj z ⊗ (reverseCenter C).obj w ≅ (reverseCenter C).obj v where
  hom := @Center.Hom.mk C _ (reverseMonoidal C) _ _ e.hom.f (fun x =>
    (center_comm_inv e.hom x).trans (congrArg (· ≫ (e.hom.f ▷ x)) (center_tensor_β_inv w z x)))
  inv := @Center.Hom.mk C _ (reverseMonoidal C) _ _ e.inv.f (fun x =>
    (congrArg ((x ◁ e.inv.f) ≫ ·) (center_tensor_β_inv w z x)).symm.trans
      (center_comm_inv e.inv x))
  hom_inv_id := @Center.ext C _ (reverseMonoidal C) _ _ _ _
    (congrArg (fun g => g.f) e.hom_inv_id)
  inv_hom_id := @Center.ext C _ (reverseMonoidal C) _ _ _ _
    (congrArg (fun g => g.f) e.inv_hom_id)

variable (C) in
/-- The unit object of the centre for the reversed tensor product. -/
def reverseCenterUnitIso :
    𝟙_ (@Center C _ (reverseMonoidal C)) ≅ (reverseCenter C).obj (𝟙_ (Center C)) where
  hom := @Center.Hom.mk C _ (reverseMonoidal C) _ _ (𝟙 (𝟙_ C))
    (center_comm_inv (𝟙 (𝟙_ (Center C))))
  inv := @Center.Hom.mk C _ (reverseMonoidal C) _ _ (𝟙 (𝟙_ C))
    (center_comm_inv (𝟙 (𝟙_ (Center C))))
  hom_inv_id := @Center.ext C _ (reverseMonoidal C) _ _ _ _ (Category.comp_id _)
  inv_hom_id := @Center.ext C _ (reverseMonoidal C) _ _ _ _ (Category.comp_id _)

variable (C) in
/-- A braiding of the centre makes the functor `(z, β) ↦ (z, β⁻¹)` monoidal: its tensor comparison
at `z` and `w` is the braiding `w ⊗ z ⟶ z ⊗ w`. -/
@[instance_reducible]
noncomputable def reverseCenterMonoidal (c : BraidedCategory (Center C)) :
    (reverseCenter C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := reverseCenterUnitIso C
      μIso := fun z w => reverseCenterTensorIso (c.braiding w z)
      μIso_hom_natural_left := fun f z => by
        have h := congrArg (fun g => g.f) (c.braiding_naturality_right z f)
        exact @Center.ext C _ (reverseMonoidal C) _ _ _ _ h
      μIso_hom_natural_right := fun z f => by
        have h := congrArg (fun g => g.f) (c.braiding_naturality_left f z)
        exact @Center.ext C _ (reverseMonoidal C) _ _ _ _ h
      associativity := fun x y z => by
        have h : z ◁ (β_ y x).hom ≫ (β_ z (x ⊗ y)).hom ≫ (α_ x y z).hom =
            (α_ z y x).inv ≫ (β_ z y).hom ▷ x ≫ (β_ (y ⊗ z) x).hom := by
          simp [BraidedCategory.yang_baxter]
        have h := congrArg (fun g => g.f) h
        exact @Center.ext C _ (reverseMonoidal C) _ _ _ _
          (h.trans (congrArg (· ≫ _) (Center.associator_inv_f z y x)))
      left_unitality := fun x => by
        have h : (ρ_ x).hom = x ◁ 𝟙 (𝟙_ (Center C)) ≫ (β_ x (𝟙_ (Center C))).hom ≫ (λ_ x).hom := by
          simp
        have h := congrArg (fun g => g.f) h
        exact @Center.ext C _ (reverseMonoidal C) _ _ _ _ h
      right_unitality := fun x => by
        have h : (λ_ x).hom = 𝟙 (𝟙_ (Center C)) ▷ x ≫ (β_ (𝟙_ (Center C)) x).hom ≫ (ρ_ x).hom := by
          simp
        have h := congrArg (fun g => g.f) h
        exact @Center.ext C _ (reverseMonoidal C) _ _ _ _ h }

end HalfBraiding

section Swap

/-- The exchange of the two factors of a product of monoidal categories is a monoidal functor, with
identities as structure morphisms. -/
@[instance_reducible]
def swapMonoidal (C : Type*) [Category C] [MonoidalCategory C] (D : Type*) [Category D]
    [MonoidalCategory D] : (CategoryTheory.Prod.swap C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

variable {A : Type*} [Category A] [MonoidalCategory A] {B : Type*} [Category B]
  [MonoidalCategory B] {D : Type*} [Category D] [MonoidalCategory D] {E : Type*} [Category E]
  [MonoidalCategory E]

attribute [local instance] swapMonoidal

/-- The tensor comparison of a composite of two functors with the two variables of the first one
exchanged. -/
theorem μ_swap_comp (F : A × B ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal] (p q : B × A) :
    μ (CategoryTheory.Prod.swap B A ⋙ F ⋙ G) p q =
      μ G (F.obj p.swap) (F.obj q.swap) ≫ G.map (μ F p.swap q.swap) :=
  (congrArg (μ (F ⋙ G) p.swap q.swap ≫ ·) ((F ⋙ G).map_id _)).trans (Category.comp_id _)

/-- The unit comparison of a composite of two functors with the two variables of the first one
exchanged. -/
theorem ε_swap_comp (F : A × B ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal] :
    ε (CategoryTheory.Prod.swap B A ⋙ F ⋙ G) = ε G ≫ G.map (ε F) :=
  (congrArg (ε (F ⋙ G) ≫ ·) ((F ⋙ G).map_id _)).trans (Category.comp_id _)

variable [BraidedCategory A] [BraidedCategory B] [BraidedCategory D] [BraidedCategory E]

/-- If `F` is braided for the braiding of `A` and the inverse braiding of `B`, and `G` is braided
for the inverse braiding of its source, then the functor `(b, a) ↦ G (F (a, b))` is braided for the
braiding of `B` and the inverse braiding of `A`. -/
theorem isProdBraided_swap_comp (F : A × B ⥤ D) [F.Monoidal]
    (hF : @TensorCat.IsProdBraided A _ _ _ B _ _ (reverseBraiding B) D _ _ _ F _) (G : D ⥤ E)
    [hG : @Functor.Braided D _ _ (reverseBraiding D) E _ _ _ G] :
    @TensorCat.IsProdBraided B _ _ _ A _ _ (reverseBraiding A) E _ _ _
      (CategoryTheory.Prod.swap B A ⋙ F ⋙ G) _ := by
  intro Y Y' X X'
  let e : (X', Y') ⊗ (X, Y) ≅ (X, Y) ⊗ (X', Y') := (β_ X' X).prod (β_ Y Y').symm
  have hF : μ F (X', Y') (X, Y) ≫ F.map e.hom =
      (β_ (F.obj (X', Y')) (F.obj (X, Y))).hom ≫ μ F (X, Y) (X', Y') := hF X' X Y' Y
  have hF : μ F (X, Y) (X', Y') ≫ F.map e.inv =
      (β_ (F.obj (X', Y')) (F.obj (X, Y))).inv ≫ μ F (X', Y') (X, Y) := by
    rw [Iso.eq_inv_comp, ← Category.assoc]
    exact (Iso.comp_inv_eq (F.mapIso e)).2 hF.symm
  have hG : μ G (F.obj (X, Y)) (F.obj (X', Y')) ≫
      G.map (β_ (F.obj (X', Y')) (F.obj (X, Y))).inv =
        (β_ (G.obj (F.obj (X, Y))) (G.obj (F.obj (X', Y')))).hom ≫
          μ G (F.obj (X', Y')) (F.obj (X, Y)) := hG.braided (F.obj (X, Y)) (F.obj (X', Y'))
  have h : (μ G (F.obj (X, Y)) (F.obj (X', Y')) ≫ G.map (μ F (X, Y) (X', Y'))) ≫
      G.map (F.map e.inv) = (β_ (G.obj (F.obj (X, Y))) (G.obj (F.obj (X', Y')))).hom ≫
        μ G (F.obj (X', Y')) (F.obj (X, Y)) ≫ G.map (μ F (X', Y') (X, Y)) := by
    rw [Category.assoc, ← G.map_comp, hF, G.map_comp, ← Category.assoc, hG, Category.assoc]
  rw [μ_swap_comp, μ_swap_comp]
  exact h

end Swap

end Published5Lemmas
