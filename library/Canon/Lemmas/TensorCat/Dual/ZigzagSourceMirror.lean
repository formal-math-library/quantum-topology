/-
The generators of `coev ⊠ id` are linear over the generators of the triple product
`Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)`.
-/
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.Lemmas.TensorCat.Dual.ZigzagGeneratorsMirror

/-!
# The first factor of the second zigzag on generators

Let `C` be a finite tensor category, `E'` a product `Cᵐᵒᵖ ⊠ C`, `W` a triple product
presented both as `Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)` and as `E' ⊠ Cᵐᵒᵖ`, and `I` a product `coev ⊠ id` of
the coevaluation and the identity bimodule category of the monoidal opposite of `C`, a
bimodule category from `Cᵐᵒᵖ`, presented as `Vect ⊠ Cᵐᵒᵖ`, to `W`. The generators `y ⊠ z` of
`I` form a functor `C × Cᵐᵒᵖ ⥤ I` (`TensorCat.FinTensorCat.zigzagMirrorSource`).

* `TensorCat.FinTensorCat.exists_linearOver_zigzagMirrorSource`: this functor commutes with
  the left action `d ⊙ₗ (y, z) = (y, d ⊗ z)` of `Cᵐᵒᵖ`, and with the right action
  `(y, z) ⊙ᵣ (d₁, c, d₂) = ((d₁ ⊗ y) ⊗ c, z ⊗ d₂)` of the second zigzag through the
  generators `d₁ ⊠ (c ⊠ d₂)` of `W`, by compatible isomorphisms.

The right structure is the composite of three comparisons: of the two-sided action on `C`
with the action of `E'` on the coevaluation
(`TensorCat.FinTensorCat.Product.mirrorCoevaluationRightLinearOver`), of the external
product with the componentwise actions, and of the two presentations of `W`. The left
structure is the composite of the unit isomorphism of the action of vector spaces on the
coevaluation (`TensorCat.FinTensorCat.Product.mirrorCoevaluationLeftLinearOver`), of the
external product, and of the unit constraint `k ⊠ d ≅ d`.

The statement for the first zigzag is in `Canon.Lemmas.TensorCat.Dual.ZigzagSource`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

private theorem comp_inv_eq_inv_comp {D : Type*} [Category D] {X Y X' Y' : D} (e : X ≅ Y)
    (e' : X' ≅ Y') {f : X ⟶ X'} {g : Y ⟶ Y'} (h : f ≫ e'.hom = e.hom ≫ g) :
    g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

section

variable {A M : Type*} [Category A] [MonoidalCategory A] [Category M]

private theorem rightComparison_inv_associativity [MonoidalRightAction A M] {m : M} {a b c : A}
    (f : a ⊗ b ⟶ c) (g : c ⟶ a ⊗ b) (hg : g ≫ f = 𝟙 c) {x y z : M}
    (e₁ : m ⊙ᵣ c ≅ x) (e₂ : m ⊙ᵣ a ≅ y) (e₃ : y ⊙ᵣ b ≅ z) (s : x ≅ z)
    (h : m ⊴ᵣ f ≫ e₁.hom ≫ s.hom =
      (MonoidalRightActionStruct.actionAssocIso m a b).hom ≫ e₂.hom ⊵ᵣ b ≫ e₃.hom) :
    e₁.inv ≫ m ⊴ᵣ g ≫ (MonoidalRightActionStruct.actionAssocIso m a b).hom =
      s.hom ≫ e₃.inv ≫ e₂.inv ⊵ᵣ b := by
  have hm : m ⊴ᵣ g ≫ m ⊴ᵣ f = 𝟙 _ := by
    simpa using congrArg (fun t => m ⊴ᵣ t) hg
  have hw : e₂.hom ⊵ᵣ b ≫ e₂.inv ⊵ᵣ b = 𝟙 _ := by simp
  calc
    _ = e₁.inv ≫ m ⊴ᵣ g ≫ ((MonoidalRightActionStruct.actionAssocIso m a b).hom ≫
          e₂.hom ⊵ᵣ b ≫ e₃.hom) ≫ e₃.inv ≫ e₂.inv ⊵ᵣ b := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, hw, Category.comp_id]
    _ = e₁.inv ≫ (m ⊴ᵣ g ≫ m ⊴ᵣ f) ≫ e₁.hom ≫ s.hom ≫ e₃.inv ≫ e₂.inv ⊵ᵣ b := by
      rw [← h]
      simp only [Category.assoc]
    _ = _ := by rw [hm, Category.id_comp, Iso.inv_hom_id_assoc]

private theorem rightComparison_inv_unitality [MonoidalRightAction A M] {m : M} {c : A}
    (f : 𝟙_ A ⟶ c) (g : c ⟶ 𝟙_ A) (hg : g ≫ f = 𝟙 c) {x : M}
    (e : m ⊙ᵣ c ≅ x) (s : x ≅ m)
    (h : m ⊴ᵣ f ≫ e.hom ≫ s.hom =
      (MonoidalRightActionStruct.actionUnitIso (C := A) m).hom) :
    e.inv ≫ m ⊴ᵣ g ≫ (MonoidalRightActionStruct.actionUnitIso (C := A) m).hom = s.hom := by
  have hm : m ⊴ᵣ g ≫ m ⊴ᵣ f = 𝟙 _ := by
    simpa using congrArg (fun t => m ⊴ᵣ t) hg
  rw [← h, ← Category.assoc (m ⊴ᵣ g), hm, Category.id_comp, Iso.inv_hom_id_assoc]

private theorem leftUnitIso_inv_associativity [MonoidalLeftAction A M] (m : M) :
    (λₗ[A] m).inv ≫ (λ_ (𝟙_ A)).inv ⊵ₗ m ≫
        (MonoidalLeftActionStruct.actionAssocIso (𝟙_ A) (𝟙_ A) m).hom =
      𝟙 m ≫ (λₗ[A] m).inv ≫ 𝟙_ A ⊴ₗ (λₗ[A] m).inv := by
  have h := MonoidalLeftAction.rightUnitor_actionHom (𝟙_ A) m
  rw [← unitors_equal] at h
  have h₁ : (λ_ (𝟙_ A)).inv ⊵ₗ m ≫ (λ_ (𝟙_ A)).hom ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalLeftAction.id_actionHomLeft]
  have h₂ : 𝟙_ A ⊴ₗ (λₗ[A] m).hom ≫ 𝟙_ A ⊴ₗ (λₗ[A] m).inv = 𝟙 _ := by simp
  rw [Category.id_comp]
  congr 1
  calc
    _ = (λ_ (𝟙_ A)).inv ⊵ₗ m ≫
          ((MonoidalLeftActionStruct.actionAssocIso (𝟙_ A) (𝟙_ A) m).hom ≫
            𝟙_ A ⊴ₗ (λₗ[A] m).hom) ≫ 𝟙_ A ⊴ₗ (λₗ[A] m).inv := by
      simp only [Category.assoc, h₂, Category.comp_id]
    _ = _ := by rw [← h, ← Category.assoc, h₁, Category.id_comp]

end

namespace FinTensorCat

variable {k : Type w} [Field k] {C E E' W : FinTensorCat.{w, w, w + 1} k}
  {P : Product C C.mop E} {P' : Product C.mop C E'} {T : Product C.mop E W}
  {T' : Product E' C.mop W} {U' : Product (vect k) C.mop C.mop} {I : FinBimodCat k C.mop W}

attribute [local instance] zigzagMirrorRightAction zigzagMirrorOuterLeftAction
  zigzagMirrorRightBimodule

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory sectRUnitMonoidal

namespace Product

/-- The functor `(d₁, c, d₂) ↦ (d₁ ⊠ c, d₂)` from `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` to `E' × Cᵐᵒᵖ`, for a
presentation of `E'` as the product `Cᵐᵒᵖ ⊠ C`. -/
def zigzagMirrorBracketing (P' : Product C.mop C E') :
    C.mop.carrier × (C.carrier × C.mop.carrier) ⥤ E'.carrier × C.mop.carrier :=
  prod.inverseAssociator C.mop.carrier C.carrier C.mop.carrier ⋙
    P'.functor.prod (𝟭 C.mop.carrier)

/-- The functor `(d₁, c, d₂) ↦ (d₁ ⊠ c, d₂)` is monoidal: its tensorator is that of the
presentation of `E'` in the first component and the identity in the second. -/
instance (P' : Product C.mop C E') : P'.zigzagMirrorBracketing.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso P'.functor).prod (Iso.refl (𝟙_ C.mop.carrier))
      μIso := fun ξ ξ' => (Functor.Monoidal.μIso P'.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)).prod
        (Iso.refl (ξ.2.2 ⊗ ξ'.2.2))
      μIso_hom_natural_left := fun f ξ' => Prod.ext
        (μ_natural_left (F := P'.functor) (Prod.mkHom f.1 f.2.1) (ξ'.1, ξ'.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun ξ' f => Prod.ext
        (μ_natural_right (F := P'.functor) (ξ'.1, ξ'.2.1) (Prod.mkHom f.1 f.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun ξ ξ' ξ'' => Prod.ext
        (associativity (F := P'.functor) (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1) (ξ''.1, ξ''.2.1))
        (by
          change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom =
            (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
          simp)
      left_unitality := fun ξ => Prod.ext
        (left_unitality (F := P'.functor) (ξ.1, ξ.2.1))
        (by
          change (λ_ ξ.2.2).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ ξ.2.2).hom
          simp)
      right_unitality := fun ξ => Prod.ext
        (right_unitality (F := P'.functor) (ξ.1, ξ.2.1))
        (by
          change (ρ_ ξ.2.2).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ ξ.2.2).hom
          simp) }

/-- The identity functor of `C × Cᵐᵒᵖ`, with values in the product of the underlying
categories of the coevaluation and of the identity bimodule category of `Cᵐᵒᵖ`. -/
def toMirrorCoevaluationProd (P' : Product C.mop C E') :
    C.carrier × C.mop.carrier ⥤
      P'.coevaluation.carrier × (FinBimodCat.regular C.mop).carrier :=
  𝟭 (C.carrier × C.mop.carrier)

/-- The right action of the second zigzag of `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` on `C × Cᵐᵒᵖ` is the
componentwise action of `E' × Cᵐᵒᵖ` on the coevaluation and on `Cᵐᵒᵖ`, through the functor
`(d₁, c, d₂) ↦ (d₁ ⊠ c, d₂)`. -/
noncomputable def mirrorCoevaluationRightLinearOver (P' : Product C.mop C E') :
    RightLinearOver P'.zigzagMirrorBracketing P'.toMirrorCoevaluationProd where
  iso i ξ := (P'.coevaluationIso i.1 (ξ.1, ξ.2.1)).symm.prod (Iso.refl (i.2 ⊗ ξ.2.2))
  naturality_left {i i'} g ξ :=
    Prod.ext
      (comp_inv_eq_inv_comp (P'.coevaluationIso i.1 (ξ.1, ξ.2.1))
        (P'.coevaluationIso i'.1 (ξ.1, ξ.2.1))
        (P'.coevaluationIso_naturality_left g.1 (ξ.1, ξ.2.1)))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right i {ξ ξ'} f :=
    Prod.ext
      (comp_inv_eq_inv_comp (P'.coevaluationIso i.1 (ξ.1, ξ.2.1))
        (P'.coevaluationIso i.1 (ξ'.1, ξ'.2.1))
        (P'.coevaluationIso_naturality_right i.1 (Prod.mkHom f.1 f.2.1)))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity i ξ ξ' := by
    refine Prod.ext ?_ ?_
    · exact rightComparison_inv_associativity (μ P'.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1))
        (δ P'.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)) (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (P'.coevaluationIso_associativity i.1 (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)).symm
    · change 𝟙 _ ≫ i.2 ◁ 𝟙 _ ≫ (α_ i.2 ξ.2.2 ξ'.2.2).inv =
        (α_ i.2 ξ.2.2 ξ'.2.2).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ ξ'.2.2
      simp
  unitality i := by
    refine Prod.ext ?_ ?_
    · exact rightComparison_inv_unitality (ε P'.functor) (η P'.functor)
        (Functor.Monoidal.η_ε _) _ _ (P'.coevaluationIso_unitality i.1).symm
    · change 𝟙 _ ≫ i.2 ◁ 𝟙 _ ≫ (ρ_ i.2).hom = (ρ_ i.2).hom
      simp

/-- The outer left action of `Cᵐᵒᵖ` on `C × Cᵐᵒᵖ` is the componentwise action of
`Vect × Cᵐᵒᵖ` on the coevaluation and on `Cᵐᵒᵖ`, through the functor `d ↦ (k, d)`. -/
noncomputable def mirrorCoevaluationLeftLinearOver (P' : Product C.mop C E') :
    LeftLinearOver (Prod.sectR (𝟙_ (vect k).carrier) C.mop.carrier)
      P'.toMirrorCoevaluationProd where
  iso d i := (λₗ[(vect k).carrier] (P'.toMirrorCoevaluationProd.obj i).1).symm.prod
    (Iso.refl (d ⊗ i.2))
  naturality_left {d d'} f i := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λₗ[(vect k).carrier] (P'.toMirrorCoevaluationProd.obj i).1).inv =
      (λₗ[(vect k).carrier] (P'.toMirrorCoevaluationProd.obj i).1).inv ≫
        𝟙 (𝟙_ (vect k).carrier) ⊵ₗ (P'.toMirrorCoevaluationProd.obj i).1
    simp
  naturality_right d {i i'} g :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_inv_naturality (C := (vect k).carrier)
        (D := P'.coevaluation.carrier) g.1).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity d d' i := by
    refine Prod.ext ?_ ?_
    · exact leftUnitIso_inv_associativity (A := (vect k).carrier)
        (P'.toMirrorCoevaluationProd.obj i).1
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.2 ≫ (α_ d d' i.2).hom = (α_ d d' i.2).hom ≫ 𝟙 _ ≫ d ◁ 𝟙 _
      simp
  unitality i := by
    refine Prod.ext ?_ ?_
    · change (λₗ[(vect k).carrier] (P'.toMirrorCoevaluationProd.obj i).1).inv ≫
        𝟙 (𝟙_ (vect k).carrier) ⊵ₗ (P'.toMirrorCoevaluationProd.obj i).1 ≫
          (λₗ[(vect k).carrier] (P'.toMirrorCoevaluationProd.obj i).1).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.2 ≫ (λ_ i.2).hom = (λ_ i.2).hom
      simp

private theorem unitIso_inv_middleAssocIso {A B M : Type u} [Category.{v} A]
    [MonoidalCategory A] [Category.{v} B] [MonoidalCategory B] [Category.{v} M]
    [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [BimoduleCategory A B M] (m : M) (x : B) :
    (λₗ[A] m).inv ⊵ᵣ x ≫ (BimoduleCategory.middleAssocIso (𝟙_ A) m x).hom =
      (λₗ[A] (m ⊙ᵣ x)).inv := by
  have t : (BimoduleCategory.middleAssocIso (𝟙_ A) m x).hom ≫ (λₗ[A] (m ⊙ᵣ x)).hom =
      (λₗ[A] m).hom ⊵ᵣ x :=
    BimoduleCategory.triangle_left m x
  rw [← cancel_mono (λₗ[A] (m ⊙ᵣ x)).hom, Category.assoc, t, Iso.inv_hom_id]
  simp

/-- The two linear structures of the identity functor of `C × Cᵐᵒᵖ` are compatible. -/
theorem isBilinearOver_mirrorCoevaluation (P' : Product C.mop C E') :
    IsBilinearOver P'.mirrorCoevaluationLeftLinearOver
      P'.mirrorCoevaluationRightLinearOver := by
  have key : ∀ (m y : P'.coevaluation.carrier) (x : E'.carrier) (f : y ⟶ m ⊙ᵣ x),
      𝟙 y ≫ (λₗ[(vect k).carrier] y).inv ≫ 𝟙_ (vect k).carrier ⊴ₗ f =
        f ≫ (λₗ[(vect k).carrier] m).inv ⊵ᵣ x ≫
          (BimoduleCategory.middleAssocIso (𝟙_ (vect k).carrier) m x).hom := by
    intro m y x f
    have h : (λₗ[(vect k).carrier] m).inv ⊵ᵣ x ≫
        (BimoduleCategory.middleAssocIso (𝟙_ (vect k).carrier) m x).hom =
          (λₗ[(vect k).carrier] (m ⊙ᵣ x)).inv :=
      unitIso_inv_middleAssocIso m x
    rw [h, Category.id_comp, MonoidalLeftAction.actionUnitIso_inv_naturality]
  intro d i ξ
  refine Prod.ext ?_ ?_
  · exact key (P'.toMirrorCoevaluationProd.obj i).1 _ (P'.functor.obj (ξ.1, ξ.2.1))
      (P'.coevaluationIso i.1 (ξ.1, ξ.2.1)).inv
  · change (α_ d i.2 ξ.2.2).hom ≫ 𝟙 _ ≫ d ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ ξ.2.2 ≫ (α_ d i.2 ξ.2.2).hom
    simp

end Product

section

variable {M N : Type*} [Category M] [Category N]

private theorem map_associativity (G : M ⥤ N) {x₁ x₂ x₃ x₄ x₅ x₆ : M}
    {y₁ y₂ y₃ y₄ y₅ : N}
    {p : x₁ ⟶ x₂} {q : x₂ ⟶ x₃} {r : x₃ ⟶ x₄} {s : x₁ ⟶ x₅} {t : x₅ ⟶ x₆} {u : x₆ ⟶ x₄}
    {e₁ : G.obj x₂ ⟶ y₁} {e₂ : G.obj x₃ ⟶ y₂} {q' : y₁ ⟶ y₂} {v : y₂ ⟶ y₃} {z : y₃ ⟶ y₄}
    {e₃ : G.obj x₄ ⟶ y₅} {x : y₅ ⟶ y₄} {y₆ : N} {e₄ : G.obj x₆ ⟶ y₆} {u' : y₆ ⟶ y₅}
    {qv : y₁ ⟶ y₃} {ux : y₆ ⟶ y₄}
    (h₁ : p ≫ q ≫ r = s ≫ t ≫ u) (n₁ : G.map q ≫ e₂ = e₁ ≫ q')
    (h₂ : e₂ ≫ v ≫ z = G.map r ≫ e₃ ≫ x) (n₂ : G.map u ≫ e₃ = e₄ ≫ u')
    (hq : qv = q' ≫ v) (hx : ux = u' ≫ x) :
    (G.map p ≫ e₁) ≫ qv ≫ z = G.map s ≫ (G.map t ≫ e₄) ≫ ux := by
  subst hq hx
  calc
    _ = G.map p ≫ (e₁ ≫ q') ≫ v ≫ z := by simp only [Category.assoc]
    _ = G.map p ≫ G.map q ≫ e₂ ≫ v ≫ z := by rw [← n₁, Category.assoc]
    _ = G.map (p ≫ q ≫ r) ≫ e₃ ≫ x := by
      rw [h₂]
      simp only [Functor.map_comp, Category.assoc]
    _ = G.map s ≫ G.map t ≫ (G.map u ≫ e₃) ≫ x := by
      rw [h₁]
      simp only [Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [n₂]
      simp only [Category.assoc]

end

section

variable {A M : Type*} [Category A] [MonoidalCategory A] [Category M]

private theorem actLeft_comp [MonoidalLeftAction A M] (a : A) {m n p : M} (f : m ⟶ n)
    (g : n ⟶ p) : a ⊴ₗ (f ≫ g) = a ⊴ₗ f ≫ a ⊴ₗ g := by
  simp

private theorem comp_actRight [MonoidalRightAction A M] {m n p : M} (f : m ⟶ n) (g : n ⟶ p)
    (a : A) : (f ≫ g) ⊵ᵣ a = f ⊵ᵣ a ≫ g ⊵ᵣ a := by
  simp

end

/-- The generators `y ⊠ z` of `coev ⊠ id` commute with the left action of `Cᵐᵒᵖ`, and with
the right action of the second zigzag of `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` through the generators
`d₁ ⊠ (c ⊠ d₂)` of the triple product; the two structures are compatible. -/
theorem exists_linearOver_zigzagMirrorSource (hT : Product.IsAssociative P' P T T')
    (hU' : U'.IsLeftUnit)
    (eI : FinBimodCat.ExternalProduct P'.coevaluation (FinBimodCat.regular C.mop) U' T' I) :
    ∃ (lo : LeftLinearOver (𝟭 C.mop.carrier) (zigzagMirrorSource eI))
      (r : RightLinearOver (P.zigzagMirrorGenerators T) (zigzagMirrorSource eI)),
      IsBilinearOver lo r := by
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := hT
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU'
  let eφ : P.zigzagMirrorGenerators T ≅ P'.zigzagMirrorBracketing ⋙ T'.functor :=
    NatIso.ofComponents (fun ξ => φ ξ.1 ξ.2.1 ξ.2.2) (fun f => hφ₁ f.1 f.2.1 f.2.2)
  have : NatTrans.IsMonoidal eφ.hom :=
    { unit := (Category.assoc _ _ _).trans hφ₃
      tensor := fun ξ ξ' =>
        (Category.assoc _ _ _).trans (hφ₂ ξ.1 ξ'.1 ξ.2.1 ξ'.2.1 ξ.2.2 ξ'.2.2) }
  have : NatTrans.IsMonoidal eφ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal eφ.inv)
  let eψ : Prod.sectR (𝟙_ (vect k).carrier) C.mop.carrier ⋙ U'.functor ≅ 𝟭 C.mop.carrier :=
    NatIso.ofComponents ψ (fun f => hψ₁ f)
  have : NatTrans.IsMonoidal eψ.hom :=
    { unit := by
        have h : ε (Prod.sectR (𝟙_ (vect k).carrier) C.mop.carrier ⋙ U'.functor) =
            ε U'.functor :=
          (congrArg (ε U'.functor ≫ ·) (U'.functor.map_id _)).trans (Category.comp_id _)
        exact (congrArg (· ≫ (ψ (𝟙_ C.mop.carrier)).hom) h).trans hψ₃
      tensor := fun c c' =>
        ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm }
  let lo := P'.mirrorCoevaluationLeftLinearOver.comp eI.leftLinearOver
  let r := P'.mirrorCoevaluationRightLinearOver.comp eI.rightLinearOver
  have hb : IsBilinearOver lo r := by
    intro d i ξ
    have h := map_associativity _ (P'.isBilinearOver_mirrorCoevaluation d i ξ).symm
      (eI.rightLinearOver.naturality_left (P'.mirrorCoevaluationLeftLinearOver.iso d i).hom
        (P'.zigzagMirrorBracketing.obj ξ))
      (eI.isBilinearOver ((Prod.sectR (𝟙_ (vect k).carrier) C.mop.carrier).obj d)
        (P'.toMirrorCoevaluationProd.obj i) (P'.zigzagMirrorBracketing.obj ξ)).symm
      (eI.leftLinearOver.naturality_right
        ((Prod.sectR (𝟙_ (vect k).carrier) C.mop.carrier).obj d)
        (P'.mirrorCoevaluationRightLinearOver.iso i ξ).hom)
      (comp_actRight _ _ _) (actLeft_comp _ _ _)
    exact h.symm
  exact ⟨lo.ofIso eψ, r.ofIso eφ.symm, hb.ofIso eψ eφ.symm⟩

end FinTensorCat

end TensorCat
