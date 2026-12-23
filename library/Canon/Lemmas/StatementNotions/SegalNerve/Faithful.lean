/-
Images of composites with an identity in a tricategory.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Push
import Canon.Lemmas.StatementNotions.SegalNerve.UnitFaithful

/-!
# Images of composites with an identity in a tricategory

Composition with an identity is faithful on 3-morphisms. So the image of the composite of a triangle
with an identity is the composite of its image.

* `StatementNotions.SegalTricategory.map₂_idHom_cancel`: composition with an identity is faithful.
* `StatementNotions.SegalTricategory.isPush_of_tensorTri`: the image of a triangle, from that of its
  composite with an identity.
-/

universe w v u u₀ w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

/-- If a pseudofunctor on a product identifies two 2-cells at an equivalence, then it does so at all
1-cells. -/
theorem map₂_prod_cancel {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂}
    [Bicategory.{w₂, v₂} B] {C : Type u₃} [Bicategory.{w₃, v₃} C] (T : A × B ⥤ᵖ C) {X X' : A}
    {Y Y' : B} {f g : X ⟶ X'} {s t : f ⟶ g} {k : Y ⟶ Y'} (hk : Bicategory.IsEquivalence k)
    (h : T.map₂ (f := f ×ₘ k) (g := g ×ₘ k) (s ×ₘ 𝟙 k) = T.map₂ (t ×ₘ 𝟙 k)) (l : Y ⟶ Y) :
    T.map₂ (f := f ×ₘ l) (g := g ×ₘ l) (s ×ₘ 𝟙 l) = T.map₂ (t ×ₘ 𝟙 l) := by
  obtain ⟨k', ⟨η⟩, -⟩ := hk
  let e : l ≅ k ≫ k' ≫ l := (λ_ l).symm ≪≫ whiskerRightIso η l ≪≫ α_ k k' l
  let i : (f ×ₘ l : (X, Y) ⟶ (X', Y)) ≅ (f ×ₘ k) ≫ (𝟙 X' ×ₘ (k' ≫ l)) := Iso.prod (ρ_ f).symm e
  let j : (g ×ₘ l : (X, Y) ⟶ (X', Y)) ≅ (g ×ₘ k) ≫ (𝟙 X' ×ₘ (k' ≫ l)) := Iso.prod (ρ_ g).symm e
  have h' (r : f ⟶ g) : (r ×ₘ 𝟙 l : (f ×ₘ l : (X, Y) ⟶ (X', Y)) ⟶ (g ×ₘ l)) =
      i.hom ≫ (r ×ₘ 𝟙 k : (f ×ₘ k : (X, Y) ⟶ (X', Y')) ⟶ (g ×ₘ k)) ▷ (𝟙 X' ×ₘ (k' ≫ l)) ≫
        j.inv := by
    refine Prod.ext ?_ ?_
    · change r = (ρ_ f).inv ≫ r ▷ 𝟙 X' ≫ (ρ_ g).hom
      simp
    · change 𝟙 l = e.hom ≫ 𝟙 k ▷ (k' ≫ l) ≫ e.inv
      simp
  rw [h' s, h' t, T.map₂_comp, T.map₂_comp, T.map₂_comp, T.map₂_comp, T.map₂_whisker_right,
    T.map₂_whisker_right, h]

/-- The images of 2-cells with the same triangle over an equivalence are equal. -/
theorem map₂_eq_of_mapTri {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] {T : A ⥤ᵖ C} {a b o : A} {x : a ⟶ o} {y : b ⟶ o} {u : a ⟶ b} {z : C}
    {p : T.obj o ⟶ z} (hp : Bicategory.IsEquivalence p) {n n' : u ≫ y ≅ x}
    (h : (T.mapTri n p).hom = (T.mapTri n' p).hom) : T.map₂ n.hom = T.map₂ n'.hom :=
  (cancel_epi (T.mapComp u y).inv).1 (hp.whiskerRight_cancel ((cancel_epi (α_ _ _ _).inv).1 h))

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  (rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b)))
  {a b : Obj}

include rightUnitor in
/-- Composition with an identity is faithful. -/
theorem map₂_idHom_cancel {A A' : Hom a b} {f g : A ⟶ A'} {s t : f ⟶ g}
    (h : (comp a b b).map₂ (f := f ×ₘ idHom id b) (g := g ×ₘ idHom id b) (s ×ₘ 𝟙 (idHom id b)) =
      (comp a b b).map₂ (t ×ₘ 𝟙 (idHom id b))) : s = t :=
  have := isEquivalence_unit_right (rightUnitor a b) (Iso.refl (idHom id b)) A A'
  (CategoryTheory.Prod.sectL (A ⟶ A') (idHom id b) ⋙
    (comp a b b).mapFunctor (A, idObj id b) (A', idObj id b)).map_injective h

include rightUnitor in
/-- The image of a triangle, from that of its composite with an identity. -/
theorem isPush_of_tensorTri {f f' : Hom a b} {g g' : Hom b b} {h h' : Hom a b}
    {χ : compObj comp f g ⟶ h} {χ' : compObj comp f' g' ⟶ h'} (hχ' : Bicategory.IsEquivalence χ')
    {p : f ⟶ f'} {q : g ⟶ g'} {r : h ⟶ h'} (X : compHom comp p q ≫ χ' ≅ χ ≫ r) {A A' : Hom a b}
    {x : A ⟶ f} {x' : A ⟶ f'} {x₁ : A' ⟶ f} {x₁' : A' ⟶ f'} {i : x ≫ p ≅ x'} {i₁ : x₁ ≫ p ≅ x₁'}
    {y : idObj id b ⟶ g} {y' : idObj id b ⟶ g'} (hy' : Bicategory.IsEquivalence y')
    (j : y ≫ q ≅ y') {u : A ⟶ A'} {n : u ≫ x₁ ≅ x} {n' : u ≫ x₁' ≅ x'}
    (hn : IsPush r (tensorTri χ n (λ_ y)) (tensorTri χ' n' (λ_ y')) (foldIso X i j)
      (foldIso X i₁ j)) : IsPush p n n' i i₁ := by
  let n₂ : u ≫ x₁' ≅ x' :=
    whiskerLeftIso u i₁.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso n p ≪≫ i
  have h₁ : IsPush p n n₂ i i₁ := by simp [IsPush, n₂]
  have h₂ : (tensorTri χ' n' (λ_ y')).hom = (tensorTri χ' n₂ (λ_ y')).hom :=
    (cancel_epi (_ ◁ (foldIso X i₁ j).hom)).1
      (hn.trans (tensorTri_isPush X h₁ (IsPush.refl j)).symm)
  have h₃ := map₂_eq_of_mapTri hχ' h₂
  have h₄ (m : u ≫ x₁' ≅ x') : (comp a b b).map₂ (f := (u ≫ x₁') ×ₘ y') (g := x' ×ₘ y')
      (m.hom ×ₘ 𝟙 y') = (comp a b b).map₂ (f := (u ≫ x₁') ×ₘ y')
        (g := (u ≫ x₁') ×ₘ (𝟙 (idObj id b) ≫ y')) (𝟙 _ ×ₘ (λ_ y').inv) ≫
        (comp a b b).map₂ (f := (u ≫ x₁') ×ₘ (𝟙 (idObj id b) ≫ y')) (g := x' ×ₘ y')
          (m.hom ×ₘ (λ_ y').hom) := by
    rw [← PrelaxFunctor.map₂_comp]
    refine congrArg _ (Prod.ext ?_ ?_)
    · exact (Category.id_comp _).symm
    · exact (Iso.inv_hom_id _).symm
  have h₅ : n' = n₂ := Iso.ext (map₂_idHom_cancel rightUnitor (map₂_prod_cancel _ hy'
    ((h₄ n').trans ((congrArg _ h₃).trans (h₄ n₂).symm)) _))
  exact h₅ ▸ h₁

end StatementNotions.SegalTricategory
