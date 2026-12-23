/-
Putting in the plug of one coupon after the plugs of the others.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Plug
import Canon.Lemmas.Autonomous.ListCross

/-!
# Putting in the plug of one coupon after the others

Let `D` be a ribbon diagram coloured by a ribbon category, and let morphisms from the unit object
to the products of the words of the feet of its coupons be given. Putting them in at the feet of
a list of coupons can be done in two steps: first those of all the coupons of the list but one,
then that of the remaining coupon, between the feet of the coupons before it and the feet of the
coupons after it.

* `RibbonGraphB.Diagram.plugs_cons_eq`: the product of the morphisms of a list with a first
  coupon.
* `RibbonGraphB.Diagram.plugs_append_cons`: the product of the morphisms of a list with one more
  coupon.
* `RibbonGraphB.Diagram.plugInsert_append_cons`: the morphism that puts in the morphisms of a
  list with one more coupon.
* `RibbonGraphB.Diagram.whiskerLeft_plugs_append_cons`: the product of the morphisms of a list
  with one more coupon, put in on the right of the product of a word.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} (D : Diagram A B)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a list of coupons with one more coupon in it: the word of the feet
of the coupons before it, the word of its feet, and the word of the feet of the coupons after
it. -/
theorem footWords_append_cons (σ₁ : List (Fin D.graph.coupons)) (c : Fin D.graph.coupons)
    (σ₂ : List (Fin D.graph.coupons)) :
    D.footWords (σ₁ ++ c :: σ₂) = D.footWords σ₁ ++ (D.footWord c ++ D.footWords σ₂) := by
  rw [footWords_append]
  rfl

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The product of the morphisms of a list with a first coupon**: the product of the morphisms
of the rest of the list, followed by the morphism of the first coupon put in before the feet of
the rest. -/
theorem plugs_cons_eq (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (c : Fin D.graph.coupons) (σ : List (Fin D.graph.coupons)) :
    D.plugs p (c :: σ) = D.plugs p σ ≫ insertMap signedObj (p c) (D.footWords σ) := by
  change (λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ D.plugs p σ) ≫
      (appIso signedObj (D.footWord c) (D.footWords σ)).inv =
    D.plugs p σ ≫ (λ_ _).inv ≫ p c ▷ listObj signedObj (D.footWords σ) ≫
      (appIso signedObj (D.footWord c) (D.footWords σ)).inv
  rw [leftUnitor_inv_naturality_assoc, tensorHom_def'_assoc]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The product of the morphisms of a list with one more coupon**: the product of the
morphisms of the other coupons, followed by the morphism of the new coupon put in between the
feet of the coupons before it and the feet of the coupons after it. -/
theorem plugs_append_cons (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ₁ : List (Fin D.graph.coupons)) (c : Fin D.graph.coupons)
    (σ₂ : List (Fin D.graph.coupons))
    (e₀ : D.footWords (σ₁ ++ σ₂) = D.footWords σ₁ ++ D.footWords σ₂)
    (e₁ : D.footWords σ₁ ++ (D.footWord c ++ D.footWords σ₂) = D.footWords (σ₁ ++ c :: σ₂)) :
    D.plugs p (σ₁ ++ c :: σ₂) =
      D.plugs p (σ₁ ++ σ₂) ≫ (castIso signedObj e₀).hom ≫
        listWhiskerLeft signedObj (D.footWords σ₁)
          (insertMap signedObj (p c) (D.footWords σ₂)) ≫ (castIso signedObj e₁).hom := by
  induction σ₁ with
  | nil =>
    change D.plugs p (c :: σ₂) =
      D.plugs p σ₂ ≫ 𝟙 _ ≫ insertMap signedObj (p c) (D.footWords σ₂) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, plugs_cons_eq]
  | cons c' σ₁ ih =>
    have e₃ : D.footWord c' ++ D.footWords (σ₁ ++ σ₂) =
        (D.footWord c' ++ D.footWords σ₁) ++ D.footWords σ₂ := e₀
    have e₄ : (D.footWord c' ++ D.footWords σ₁) ++ (D.footWord c ++ D.footWords σ₂) =
        D.footWord c' ++ D.footWords (σ₁ ++ c :: σ₂) := e₁
    change (λ_ (𝟙_ V)).inv ≫ (p c' ⊗ₘ D.plugs p (σ₁ ++ c :: σ₂)) ≫
        (appIso signedObj (D.footWord c') (D.footWords (σ₁ ++ c :: σ₂))).inv =
      ((λ_ (𝟙_ V)).inv ≫ (p c' ⊗ₘ D.plugs p (σ₁ ++ σ₂)) ≫
        (appIso signedObj (D.footWord c') (D.footWords (σ₁ ++ σ₂))).inv) ≫
        (castIso signedObj e₃).hom ≫
          listWhiskerLeft signedObj (D.footWord c' ++ D.footWords σ₁)
            (insertMap signedObj (p c) (D.footWords σ₂)) ≫ (castIso signedObj e₄).hom
    have key : ∀ {a b : List (V × Bool)} (g : 𝟙_ V ⟶ listObj signedObj a)
        (M : listObj signedObj a ⟶ listObj signedObj b),
        (p c' ⊗ₘ (g ≫ M)) ≫ (appIso signedObj (D.footWord c') b).inv =
          (p c' ⊗ₘ g) ≫ (appIso signedObj (D.footWord c') a).inv ≫
            listWhiskerLeft signedObj (D.footWord c') M := by
      intro a b g M
      rw [listWhiskerLeft_eq, Iso.inv_hom_id_assoc, ← Category.assoc]
      congr 1
      simp [MonoidalCategory.tensorHom_def]
    rw [ih (D.footWords_append σ₁ σ₂) (D.footWords_append_cons σ₁ c σ₂).symm,
      listWhiskerLeft_append, key]
    simp only [listWhiskerLeft_comp, listWhiskerLeft_castIso, Category.assoc,
      castIso_hom_trans, castIso_hom_trans_assoc]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **Putting in the morphisms of a list with one more coupon**: the morphisms of the other
coupons are put in first, then the morphism of the new coupon, to the right of the bottom of
the diagram and of the feet of the coupons before it, and to the left of the feet of the coupons
after it. -/
theorem plugInsert_append_cons (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ₁ : List (Fin D.graph.coupons)) (c : Fin D.graph.coupons)
    (σ₂ : List (Fin D.graph.coupons)) {A₀ A' : Boundary V}
    (hw₀ : A₀.colWord = A.colWord ++ D.footWords (σ₁ ++ σ₂))
    (hw : A'.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂))
    (e₀ : A₀.colWord = (A.colWord ++ D.footWords σ₁) ++ D.footWords σ₂)
    (e₁ : (A.colWord ++ D.footWords σ₁) ++ (D.footWord c ++ D.footWords σ₂) = A'.colWord) :
    D.plugInsert p (σ₁ ++ c :: σ₂) hw =
      D.plugInsert p (σ₁ ++ σ₂) hw₀ ≫ A₀.evalObjIso.hom ≫ (castIso signedObj e₀).hom ≫
        listWhiskerLeft signedObj (A.colWord ++ D.footWords σ₁)
          (insertMap signedObj (p c) (D.footWords σ₂)) ≫
            (castIso signedObj e₁).hom ≫ A'.evalObjIso.inv := by
  have key : ∀ {a b : List (V × Bool)} (g : 𝟙_ V ⟶ listObj signedObj a)
      (M : listObj signedObj a ⟶ listObj signedObj b) {Z : V}
      (k : listObj signedObj (A.colWord ++ b) ⟶ Z),
      listObj signedObj A.colWord ◁ (g ≫ M) ≫ (appIso signedObj A.colWord b).inv ≫ k =
        listObj signedObj A.colWord ◁ g ≫ (appIso signedObj A.colWord a).inv ≫
          listWhiskerLeft signedObj A.colWord M ≫ k := by
    intro a b g M Z k
    rw [listWhiskerLeft_eq]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [plugInsert, plugInsert,
    D.plugs_append_cons p σ₁ c σ₂ (D.footWords_append σ₁ σ₂)
      (D.footWords_append_cons σ₁ c σ₂).symm, key, listWhiskerLeft_append]
  simp only [listWhiskerLeft_comp, listWhiskerLeft_castIso, Category.assoc,
    castIso_hom_trans_assoc, Iso.inv_hom_id_assoc]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The morphisms of a list with one more coupon, to the right of a word.** The product of
the morphisms of the list `σ₁ ++ c :: σ₂`, put in on the right of the product of a word `W`, is
the same for the list `σ₁ ++ σ₂`, followed by the morphism of `c` put in between the feet of
`σ₁` and the feet of `σ₂`. -/
theorem whiskerLeft_plugs_append_cons (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (W : List (V × Bool)) (σ₁ : List (Fin D.graph.coupons)) (c : Fin D.graph.coupons)
    (σ₂ : List (Fin D.graph.coupons))
    (e₀ : W ++ D.footWords (σ₁ ++ σ₂) = (W ++ D.footWords σ₁) ++ D.footWords σ₂)
    (e₁ : W ++ D.footWords (σ₁ ++ c :: σ₂) =
      (W ++ D.footWords σ₁) ++ (D.footWord c ++ D.footWords σ₂)) :
    (ρ_ _).inv ≫ listObj signedObj W ◁ D.plugs p (σ₁ ++ c :: σ₂) ≫
        (appIso signedObj W (D.footWords (σ₁ ++ c :: σ₂))).inv ≫ (castIso signedObj e₁).hom =
      ((ρ_ _).inv ≫ listObj signedObj W ◁ D.plugs p (σ₁ ++ σ₂) ≫
        (appIso signedObj W (D.footWords (σ₁ ++ σ₂))).inv ≫ (castIso signedObj e₀).hom) ≫
        listWhiskerLeft signedObj (W ++ D.footWords σ₁)
          (insertMap signedObj (p c) (D.footWords σ₂)) := by
  have hR : ∀ {a : List (V × Bool)} (q : 𝟙_ V ⟶ listObj signedObj a),
      (ρ_ _).inv ≫ listObj signedObj W ◁ q ≫ (appIso signedObj W a).inv =
        (castIso signedObj (List.append_nil W).symm).hom ≫
          listWhiskerLeft signedObj W (a := []) (b := a) q := by
    intro a q
    rw [listWhiskerLeft_unit, castIso_hom_trans_assoc]
    exact (Category.id_comp _).symm
  have h := listWhiskerLeft_append signedObj W (D.footWords σ₁)
    (insertMap signedObj (p c) (D.footWords σ₂))
  rw [reassoc_of% hR, reassoc_of% hR,
    D.plugs_append_cons p σ₁ c σ₂ (D.footWords_append σ₁ σ₂)
      (D.footWords_append_cons σ₁ c σ₂).symm, h]
  simp only [listWhiskerLeft_comp, listWhiskerLeft_castIso, Category.assoc,
    castIso_hom_trans, castIso_hom_trans_assoc]

end Diagram

end RibbonGraphB

end
