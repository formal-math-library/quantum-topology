/-
The generators of `ev ⊠ id_C` are linear over the generators of the triple product
`C ⊠ (Cᵐᵒᵖ ⊠ C)`.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.ZigzagGenerators

/-!
# The second factor of the zigzag on generators

Let `C` be a finite tensor category, `E` a product `C ⊠ Cᵐᵒᵖ`, `W` a triple product
presented both as `C ⊠ (Cᵐᵒᵖ ⊠ C)` and as `E ⊠ C`, and `J` a product `ev ⊠ id_C` of the
evaluation and the identity bimodule category of `C`, a bimodule category from `W` to `C`.
The generators `u ⊠ v` of `J` form a functor `C × C ⥤ J`
(`TensorCat.FinTensorCat.zigzagTarget`).

* `TensorCat.FinTensorCat.exists_linearOver_zigzagTarget`: this functor commutes with the
  zigzag left action `(c₁, d, c₂) ⊙ₗ (u, v) = ((c₁ ⊗ u) ⊗ d, c₂ ⊗ v)` through the generators
  `c₁ ⊠ (d ⊠ c₂)` of `W`, and with the right action `(u, v) ⊙ᵣ c = (u, v ⊗ c)` of `C`, by
  compatible isomorphisms.

The left structure is the composite of three comparisons: of the two-sided action on `C`
with the action of `E` on the evaluation
(`TensorCat.FinTensorCat.Product.evaluationLeftLinearOver`), of the external product with
the componentwise actions, and of the two presentations of `W`. The right structure is the
composite of the unit isomorphism of the action of vector spaces on the evaluation
(`TensorCat.FinTensorCat.Product.evaluationRightLinearOver`), of the external product, and
of the unit constraint `k ⊠ c ≅ c`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

/-- The functor `b ↦ (𝟙, b)` is monoidal. -/
@[reducible]
private def unitSectionMonoidal {A B : Type*} [Category* A] [MonoidalCategory A]
    [Category* B] [MonoidalCategory B] : (Prod.sectR (𝟙_ A) B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Iso.refl (𝟙_ A)).prod (Iso.refl (𝟙_ B))
      μIso := fun b b' => (λ_ (𝟙_ A)).prod (Iso.refl (b ⊗ b'))
      μIso_hom_natural_left := fun f b' => Prod.ext
        (by
          change 𝟙 (𝟙_ A) ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom ≫ 𝟙 (𝟙_ A)
          simp)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun b' f => Prod.ext
        (by
          change 𝟙_ A ◁ 𝟙 (𝟙_ A) ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom ≫ 𝟙 (𝟙_ A)
          simp)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun b b' b'' => Prod.ext
        (by
          change (λ_ (𝟙_ A)).hom ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom ≫ 𝟙 (𝟙_ A) =
            (α_ (𝟙_ A) (𝟙_ A) (𝟙_ A)).hom ≫ 𝟙_ A ◁ (λ_ (𝟙_ A)).hom ≫ (λ_ (𝟙_ A)).hom
          rw [Category.comp_id, MonoidalCategory.triangle_assoc, ← unitors_equal])
        (by
          change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ b b' b'').hom = (α_ b b' b'').hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
          simp)
      left_unitality := fun b => Prod.ext
        (by
          change (λ_ (𝟙_ A)).hom = 𝟙 (𝟙_ A) ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom ≫ 𝟙 (𝟙_ A)
          simp)
        (by
          change (λ_ b).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ b).hom
          simp)
      right_unitality := fun b => Prod.ext
        (by
          change (ρ_ (𝟙_ A)).hom = 𝟙_ A ◁ 𝟙 (𝟙_ A) ≫ (λ_ (𝟙_ A)).hom ≫ 𝟙 (𝟙_ A)
          rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, unitors_equal])
        (by
          change (ρ_ b).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ b).hom
          simp) }

/-- A commutative square with two parallel isomorphisms commutes with their inverses. -/
private theorem comp_inv_eq_inv_comp {D : Type*} [Category* D] {x y x' y' : D} {f : x ⟶ x'}
    {g : y ⟶ y'} (e : x ≅ y) (e' : x' ≅ y') (h : f ≫ e'.hom = e.hom ≫ g) :
    g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The inverse of a comparison of left actions is compatible with the associators. -/
private theorem leftComparison_inv_associativity {B D : Type*} [Category* B]
    [MonoidalCategory B] [Category* D] [MonoidalLeftAction B D] {b b' b'' : B} {m n p q : D}
    (f : b ⊗ b' ⟶ b'') (g : b'' ⟶ b ⊗ b') (h : g ≫ f = 𝟙 b'') (e : b'' ⊙ₗ m ≅ q)
    (e' : b' ⊙ₗ m ≅ n) (e'' : b ⊙ₗ n ≅ p) (a : q ⟶ p)
    (w : f ⊵ₗ m ≫ e.hom ≫ a = (αₗ b b' m).hom ≫ b ⊴ₗ e'.hom ≫ e''.hom) :
    e.inv ≫ g ⊵ₗ m ≫ (αₗ b b' m).hom = a ≫ e''.inv ≫ b ⊴ₗ e'.inv := by
  have h₁ : g ⊵ₗ m ≫ f ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, h, MonoidalLeftAction.id_actionHomLeft]
  have h₂ : e.hom ≫ a = g ⊵ₗ m ≫ (αₗ b b' m).hom ≫ b ⊴ₗ e'.hom ≫ e''.hom := by
    rw [← w, reassoc_of% h₁]
  have h₃ : b ⊴ₗ e'.hom ≫ b ⊴ₗ e'.inv = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id]
  rw [Iso.inv_comp_eq, reassoc_of% h₂, Iso.hom_inv_id_assoc, h₃, Category.comp_id]

/-- The inverse of a comparison of left actions is compatible with the unitors. -/
private theorem leftComparison_inv_unitality {B D : Type*} [Category* B]
    [MonoidalCategory B] [Category* D] [MonoidalLeftAction B D] {b : B} {m q : D}
    (f : 𝟙_ B ⟶ b) (g : b ⟶ 𝟙_ B) (h : g ≫ f = 𝟙 b) (e : b ⊙ₗ m ≅ q) (a : q ⟶ m)
    (w : f ⊵ₗ m ≫ e.hom ≫ a = (λₗ[B] m).hom) :
    e.inv ≫ g ⊵ₗ m ≫ (λₗ[B] m).hom = a := by
  have h₁ : g ⊵ₗ m ≫ f ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, h, MonoidalLeftAction.id_actionHomLeft]
  rw [Iso.inv_comp_eq, ← w, reassoc_of% h₁]

/-- The inverse of the unit isomorphism of a right action is compatible with the
associators. -/
private theorem rightUnitIso_inv_associativity {A D : Type*} [Category* A]
    [MonoidalCategory A] [Category* D] [MonoidalRightAction A D] (m : D) :
    (ρᵣ[A] m).inv ≫ m ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ (αᵣ m (𝟙_ A) (𝟙_ A)).hom =
      𝟙 m ≫ (ρᵣ[A] m).inv ≫ (ρᵣ[A] m).inv ⊵ᵣ 𝟙_ A := by
  have h₁ : m ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ m ⊴ᵣ (λ_ (𝟙_ A)).hom = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id]
  have h₂ : (ρᵣ[A] m).hom ⊵ᵣ 𝟙_ A ≫ (ρᵣ[A] m).inv ⊵ᵣ 𝟙_ A = 𝟙 _ := by
    rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft]
  have h₃ : m ⊴ᵣ (λ_ (𝟙_ A)).hom =
      (αᵣ m (𝟙_ A) (𝟙_ A)).hom ≫ (ρᵣ[A] m).hom ⊵ᵣ 𝟙_ A :=
    MonoidalRightAction.actionHom_leftUnitor _ _
  have h₄ : m ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ (αᵣ m (𝟙_ A) (𝟙_ A)).hom = (ρᵣ[A] m).inv ⊵ᵣ 𝟙_ A := by
    have h₅ := (reassoc_of% h₁) ((ρᵣ[A] m).inv ⊵ᵣ 𝟙_ A)
    rw [h₃, Category.assoc, h₂, Category.comp_id] at h₅
    exact h₅
  rw [Category.id_comp, h₄]

/-- The inverse of the unit isomorphism of a right action is natural, up to a further
morphism. -/
private theorem rightUnitIso_inv_comp {A D : Type*} [Category* A]
    [MonoidalCategory A] [Category* D] [MonoidalRightAction A D] {m n p : D} (f : m ⟶ n)
    {g : n ⊙ᵣ 𝟙_ A ⟶ p} {g' : n ⟶ p} (h : g' = (ρᵣ[A] n).inv ≫ g) :
    𝟙 m ≫ f ≫ g' = (ρᵣ[A] m).inv ≫ f ⊵ᵣ 𝟙_ A ≫ g := by
  have h₁ := MonoidalRightAction.actionUnitIso_inv_naturality (C := A) f
  rw [h, Category.id_comp, reassoc_of% h₁]

namespace FinTensorCat

section LinearOver

variable {A B B' K L L' M N N' : Type*} [Category* A] [MonoidalCategory A]
  [Category* B] [MonoidalCategory B] [Category* B'] [MonoidalCategory B']
  [Category* K] [MonoidalCategory K] [Category* L] [MonoidalCategory L]
  [Category* L'] [MonoidalCategory L'] [Category* M] [Category* N] [Category* N']

/-- A monoidal transformation is compatible with the inverse tensorators. -/
private theorem app_comp_δ {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] (e : F ≅ F')
    [NatTrans.IsMonoidal e.hom] (a a' : A) :
    e.hom.app (a ⊗ a') ≫ δ F' a a' = δ F a a' ≫ (e.hom.app a ⊗ₘ e.hom.app a') := by
  have t : μ F a a' ≫ e.hom.app (a ⊗ a') = (e.hom.app a ⊗ₘ e.hom.app a') ≫ μ F' a a' :=
    NatTrans.IsMonoidal.tensor a a'
  have h := congrArg (fun x => δ F a a' ≫ x ≫ δ F' a a') t
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.μ_δ,
    Category.comp_id] at h
  exact h

/-- A monoidal transformation is compatible with the inverse unit constraints. -/
private theorem app_comp_η {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] (e : F ≅ F')
    [NatTrans.IsMonoidal e.hom] : e.hom.app (𝟙_ A) ≫ η F' = η F := by
  have t : ε F ≫ e.hom.app (𝟙_ A) = ε F' := NatTrans.IsMonoidal.unit
  have h := congrArg (fun x => η F ≫ x ≫ η F') t
  simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.ε_η,
    Category.comp_id] at h
  exact h

/-- The composite of two left linear structures. -/
private noncomputable def leftComp [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    [MonoidalLeftAction B' N'] {F : A ⥤ B} {F' : B ⥤ B'} [F.Monoidal] [F'.Monoidal]
    {H : M ⥤ N} {H' : N ⥤ N'} (l : LeftLinearOver F H) (l' : LeftLinearOver F' H') :
    LeftLinearOver (F ⋙ F') (H ⋙ H') where
  iso a m := H'.mapIso (l.iso a m) ≪≫ l'.iso (F.obj a) (H.obj m)
  naturality_left {a a'} f m := by
    have h₁ : H.map (f ⊵ₗ m) ≫ (l.iso a' m).hom = (l.iso a m).hom ≫ F.map f ⊵ₗ H.obj m :=
      l.naturality_left f m
    have h₂ : H'.map (F.map f ⊵ₗ H.obj m) ≫ (l'.iso (F.obj a') (H.obj m)).hom =
        (l'.iso (F.obj a) (H.obj m)).hom ≫ F'.map (F.map f) ⊵ₗ H'.obj (H.obj m) :=
      l'.naturality_left (F.map f) (H.obj m)
    change H'.map (H.map (f ⊵ₗ m)) ≫ H'.map (l.iso a' m).hom ≫
        (l'.iso (F.obj a') (H.obj m)).hom =
      (H'.map (l.iso a m).hom ≫ (l'.iso (F.obj a) (H.obj m)).hom) ≫
        F'.map (F.map f) ⊵ₗ H'.obj (H.obj m)
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
  naturality_right a {m m'} g := by
    have h₁ : H.map (a ⊴ₗ g) ≫ (l.iso a m').hom = (l.iso a m).hom ≫ F.obj a ⊴ₗ H.map g :=
      l.naturality_right a g
    have h₂ : H'.map (F.obj a ⊴ₗ H.map g) ≫ (l'.iso (F.obj a) (H.obj m')).hom =
        (l'.iso (F.obj a) (H.obj m)).hom ≫ F'.obj (F.obj a) ⊴ₗ H'.map (H.map g) :=
      l'.naturality_right (F.obj a) (H.map g)
    change H'.map (H.map (a ⊴ₗ g)) ≫ H'.map (l.iso a m').hom ≫
        (l'.iso (F.obj a) (H.obj m')).hom =
      (H'.map (l.iso a m).hom ≫ (l'.iso (F.obj a) (H.obj m)).hom) ≫
        F'.obj (F.obj a) ⊴ₗ H'.map (H.map g)
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
  associativity a a' m := by
    have h₁ : (l.iso (a ⊗ a') m).hom ≫ δ F a a' ⊵ₗ H.obj m ≫
        (αₗ (F.obj a) (F.obj a') (H.obj m)).hom =
        H.map (αₗ a a' m).hom ≫ (l.iso a (a' ⊙ₗ m)).hom ≫ F.obj a ⊴ₗ (l.iso a' m).hom :=
      l.associativity a a' m
    have h₂ := congrArg (fun x => H'.map x) h₁
    simp only [Functor.map_comp] at h₂
    have h₃ : (l'.iso (F.obj a ⊗ F.obj a') (H.obj m)).hom ≫
        δ F' (F.obj a) (F.obj a') ⊵ₗ H'.obj (H.obj m) ≫
          (αₗ (F'.obj (F.obj a)) (F'.obj (F.obj a')) (H'.obj (H.obj m))).hom =
        H'.map (αₗ (F.obj a) (F.obj a') (H.obj m)).hom ≫
          (l'.iso (F.obj a) (F.obj a' ⊙ₗ H.obj m)).hom ≫
            F'.obj (F.obj a) ⊴ₗ (l'.iso (F.obj a') (H.obj m)).hom :=
      l'.associativity (F.obj a) (F.obj a') (H.obj m)
    have n₁ : H'.map (δ F a a' ⊵ₗ H.obj m) ≫ (l'.iso (F.obj a ⊗ F.obj a') (H.obj m)).hom =
        (l'.iso (F.obj (a ⊗ a')) (H.obj m)).hom ≫ F'.map (δ F a a') ⊵ₗ H'.obj (H.obj m) :=
      l'.naturality_left (δ F a a') (H.obj m)
    have n₂ : H'.map (F.obj a ⊴ₗ (l.iso a' m).hom) ≫
        (l'.iso (F.obj a) (F.obj a' ⊙ₗ H.obj m)).hom =
        (l'.iso (F.obj a) (H.obj (a' ⊙ₗ m))).hom ≫
          F'.obj (F.obj a) ⊴ₗ H'.map (l.iso a' m).hom :=
      l'.naturality_right (F.obj a) (l.iso a' m).hom
    change (H'.map (l.iso (a ⊗ a') m).hom ≫ (l'.iso (F.obj (a ⊗ a')) (H.obj m)).hom) ≫
        (F'.map (δ F a a') ≫ δ F' (F.obj a) (F.obj a')) ⊵ₗ H'.obj (H.obj m) ≫
          (αₗ (F'.obj (F.obj a)) (F'.obj (F.obj a')) (H'.obj (H.obj m))).hom =
      H'.map (H.map (αₗ a a' m).hom) ≫
        (H'.map (l.iso a (a' ⊙ₗ m)).hom ≫ (l'.iso (F.obj a) (H.obj (a' ⊙ₗ m))).hom) ≫
          F'.obj (F.obj a) ⊴ₗ
            (H'.map (l.iso a' m).hom ≫ (l'.iso (F.obj a') (H.obj m)).hom)
    simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [← reassoc_of% n₁, h₃, reassoc_of% h₂, reassoc_of% n₂]
  unitality m := by
    have h₁ : (l.iso (𝟙_ A) m).hom ≫ η F ⊵ₗ H.obj m ≫ (λₗ[B] (H.obj m)).hom =
        H.map (λₗ[A] m).hom := l.unitality m
    have h₂ := congrArg (fun x => H'.map x) h₁
    simp only [Functor.map_comp] at h₂
    have h₃ : (l'.iso (𝟙_ B) (H.obj m)).hom ≫ η F' ⊵ₗ H'.obj (H.obj m) ≫
        (λₗ[B'] (H'.obj (H.obj m))).hom = H'.map (λₗ[B] (H.obj m)).hom :=
      l'.unitality (H.obj m)
    have n₁ : H'.map (η F ⊵ₗ H.obj m) ≫ (l'.iso (𝟙_ B) (H.obj m)).hom =
        (l'.iso (F.obj (𝟙_ A)) (H.obj m)).hom ≫ F'.map (η F) ⊵ₗ H'.obj (H.obj m) :=
      l'.naturality_left (η F) (H.obj m)
    change (H'.map (l.iso (𝟙_ A) m).hom ≫ (l'.iso (F.obj (𝟙_ A)) (H.obj m)).hom) ≫
        (F'.map (η F) ≫ η F') ⊵ₗ H'.obj (H.obj m) ≫ (λₗ[B'] (H'.obj (H.obj m))).hom =
      H'.map (H.map (λₗ[A] m).hom)
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    rw [← reassoc_of% n₁, h₃, h₂]

/-- The composite of two right linear structures. -/
private noncomputable def rightComp [MonoidalRightAction K M] [MonoidalRightAction L N]
    [MonoidalRightAction L' N'] {G : K ⥤ L} {G' : L ⥤ L'} [G.Monoidal] [G'.Monoidal]
    {H : M ⥤ N} {H' : N ⥤ N'} (r : RightLinearOver G H) (r' : RightLinearOver G' H') :
    RightLinearOver (G ⋙ G') (H ⋙ H') where
  iso m c := H'.mapIso (r.iso m c) ≪≫ r'.iso (H.obj m) (G.obj c)
  naturality_left {m m'} g c := by
    have h₁ : H.map (g ⊵ᵣ c) ≫ (r.iso m' c).hom = (r.iso m c).hom ≫ H.map g ⊵ᵣ G.obj c :=
      r.naturality_left g c
    have h₂ : H'.map (H.map g ⊵ᵣ G.obj c) ≫ (r'.iso (H.obj m') (G.obj c)).hom =
        (r'.iso (H.obj m) (G.obj c)).hom ≫ H'.map (H.map g) ⊵ᵣ G'.obj (G.obj c) :=
      r'.naturality_left (H.map g) (G.obj c)
    change H'.map (H.map (g ⊵ᵣ c)) ≫ H'.map (r.iso m' c).hom ≫
        (r'.iso (H.obj m') (G.obj c)).hom =
      (H'.map (r.iso m c).hom ≫ (r'.iso (H.obj m) (G.obj c)).hom) ≫
        H'.map (H.map g) ⊵ᵣ G'.obj (G.obj c)
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
  naturality_right m {c c'} f := by
    have h₁ : H.map (m ⊴ᵣ f) ≫ (r.iso m c').hom = (r.iso m c).hom ≫ H.obj m ⊴ᵣ G.map f :=
      r.naturality_right m f
    have h₂ : H'.map (H.obj m ⊴ᵣ G.map f) ≫ (r'.iso (H.obj m) (G.obj c')).hom =
        (r'.iso (H.obj m) (G.obj c)).hom ≫ H'.obj (H.obj m) ⊴ᵣ G'.map (G.map f) :=
      r'.naturality_right (H.obj m) (G.map f)
    change H'.map (H.map (m ⊴ᵣ f)) ≫ H'.map (r.iso m c').hom ≫
        (r'.iso (H.obj m) (G.obj c')).hom =
      (H'.map (r.iso m c).hom ≫ (r'.iso (H.obj m) (G.obj c)).hom) ≫
        H'.obj (H.obj m) ⊴ᵣ G'.map (G.map f)
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
  associativity m c c' := by
    have h₁ : (r.iso m (c ⊗ c')).hom ≫ H.obj m ⊴ᵣ δ G c c' ≫
        (αᵣ (H.obj m) (G.obj c) (G.obj c')).hom =
        H.map (αᵣ m c c').hom ≫ (r.iso (m ⊙ᵣ c) c').hom ≫ (r.iso m c).hom ⊵ᵣ G.obj c' :=
      r.associativity m c c'
    have h₂ := congrArg (fun x => H'.map x) h₁
    simp only [Functor.map_comp] at h₂
    have h₃ : (r'.iso (H.obj m) (G.obj c ⊗ G.obj c')).hom ≫
        H'.obj (H.obj m) ⊴ᵣ δ G' (G.obj c) (G.obj c') ≫
          (αᵣ (H'.obj (H.obj m)) (G'.obj (G.obj c)) (G'.obj (G.obj c'))).hom =
        H'.map (αᵣ (H.obj m) (G.obj c) (G.obj c')).hom ≫
          (r'.iso (H.obj m ⊙ᵣ G.obj c) (G.obj c')).hom ≫
            (r'.iso (H.obj m) (G.obj c)).hom ⊵ᵣ G'.obj (G.obj c') :=
      r'.associativity (H.obj m) (G.obj c) (G.obj c')
    have n₁ : H'.map (H.obj m ⊴ᵣ δ G c c') ≫ (r'.iso (H.obj m) (G.obj c ⊗ G.obj c')).hom =
        (r'.iso (H.obj m) (G.obj (c ⊗ c'))).hom ≫ H'.obj (H.obj m) ⊴ᵣ G'.map (δ G c c') :=
      r'.naturality_right (H.obj m) (δ G c c')
    have n₂ : H'.map ((r.iso m c).hom ⊵ᵣ G.obj c') ≫
        (r'.iso (H.obj m ⊙ᵣ G.obj c) (G.obj c')).hom =
        (r'.iso (H.obj (m ⊙ᵣ c)) (G.obj c')).hom ≫
          H'.map (r.iso m c).hom ⊵ᵣ G'.obj (G.obj c') :=
      r'.naturality_left (r.iso m c).hom (G.obj c')
    change (H'.map (r.iso m (c ⊗ c')).hom ≫ (r'.iso (H.obj m) (G.obj (c ⊗ c'))).hom) ≫
        H'.obj (H.obj m) ⊴ᵣ (G'.map (δ G c c') ≫ δ G' (G.obj c) (G.obj c')) ≫
          (αᵣ (H'.obj (H.obj m)) (G'.obj (G.obj c)) (G'.obj (G.obj c'))).hom =
      H'.map (H.map (αᵣ m c c').hom) ≫
        (H'.map (r.iso (m ⊙ᵣ c) c').hom ≫ (r'.iso (H.obj (m ⊙ᵣ c)) (G.obj c')).hom) ≫
          (H'.map (r.iso m c).hom ≫ (r'.iso (H.obj m) (G.obj c)).hom) ⊵ᵣ
            G'.obj (G.obj c')
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
      Category.assoc]
    rw [← reassoc_of% n₁, h₃, reassoc_of% h₂, reassoc_of% n₂]
  unitality m := by
    have h₁ : (r.iso m (𝟙_ K)).hom ≫ H.obj m ⊴ᵣ η G ≫ (ρᵣ[L] (H.obj m)).hom =
        H.map (ρᵣ[K] m).hom := r.unitality m
    have h₂ := congrArg (fun x => H'.map x) h₁
    simp only [Functor.map_comp] at h₂
    have h₃ : (r'.iso (H.obj m) (𝟙_ L)).hom ≫ H'.obj (H.obj m) ⊴ᵣ η G' ≫
        (ρᵣ[L'] (H'.obj (H.obj m))).hom = H'.map (ρᵣ[L] (H.obj m)).hom :=
      r'.unitality (H.obj m)
    have n₁ : H'.map (H.obj m ⊴ᵣ η G) ≫ (r'.iso (H.obj m) (𝟙_ L)).hom =
        (r'.iso (H.obj m) (G.obj (𝟙_ K))).hom ≫ H'.obj (H.obj m) ⊴ᵣ G'.map (η G) :=
      r'.naturality_right (H.obj m) (η G)
    change (H'.map (r.iso m (𝟙_ K)).hom ≫ (r'.iso (H.obj m) (G.obj (𝟙_ K))).hom) ≫
        H'.obj (H.obj m) ⊴ᵣ (G'.map (η G) ≫ η G') ≫ (ρᵣ[L'] (H'.obj (H.obj m))).hom =
      H'.map (H.map (ρᵣ[K] m).hom)
    simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
    rw [← reassoc_of% n₁, h₃, h₂]

/-- Transport of a left linear structure along a monoidal isomorphism. -/
private noncomputable def leftOfIso [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] {H : M ⥤ N} (l : LeftLinearOver F H)
    (e : F ≅ F') [NatTrans.IsMonoidal e.hom] : LeftLinearOver F' H where
  iso a m := l.iso a m ≪≫
    { hom := e.hom.app a ⊵ₗ H.obj m
      inv := e.inv.app a ⊵ₗ H.obj m
      hom_inv_id := by
        rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.hom_inv_id_app,
          MonoidalLeftAction.id_actionHomLeft]
      inv_hom_id := by
        rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id_app,
          MonoidalLeftAction.id_actionHomLeft] }
  naturality_left {a a'} f m := by
    have h : H.map (f ⊵ₗ m) ≫ (l.iso a' m).hom = (l.iso a m).hom ≫ F.map f ⊵ₗ H.obj m :=
      l.naturality_left f m
    have n : F.map f ⊵ₗ H.obj m ≫ e.hom.app a' ⊵ₗ H.obj m =
        e.hom.app a ⊵ₗ H.obj m ≫ F'.map f ⊵ₗ H.obj m := by
      rw [← MonoidalLeftAction.comp_actionHomLeft, e.hom.naturality,
        MonoidalLeftAction.comp_actionHomLeft]
    change H.map (f ⊵ₗ m) ≫ (l.iso a' m).hom ≫ e.hom.app a' ⊵ₗ H.obj m =
      ((l.iso a m).hom ≫ e.hom.app a ⊵ₗ H.obj m) ≫ F'.map f ⊵ₗ H.obj m
    rw [reassoc_of% h, n, Category.assoc]
  naturality_right a {m m'} g := by
    have h : H.map (a ⊴ₗ g) ≫ (l.iso a m').hom = (l.iso a m).hom ≫ F.obj a ⊴ₗ H.map g :=
      l.naturality_right a g
    have n : F.obj a ⊴ₗ H.map g ≫ e.hom.app a ⊵ₗ H.obj m' =
        e.hom.app a ⊵ₗ H.obj m ≫ F'.obj a ⊴ₗ H.map g :=
      MonoidalLeftAction.action_exchange _ _
    change H.map (a ⊴ₗ g) ≫ (l.iso a m').hom ≫ e.hom.app a ⊵ₗ H.obj m' =
      ((l.iso a m).hom ≫ e.hom.app a ⊵ₗ H.obj m) ≫ F'.obj a ⊴ₗ H.map g
    rw [reassoc_of% h, n, Category.assoc]
  associativity a a' m := by
    have h : (l.iso (a ⊗ a') m).hom ≫ δ F a a' ⊵ₗ H.obj m ≫
        (αₗ (F.obj a) (F.obj a') (H.obj m)).hom =
        H.map (αₗ a a' m).hom ≫ (l.iso a (a' ⊙ₗ m)).hom ≫ F.obj a ⊴ₗ (l.iso a' m).hom :=
      l.associativity a a' m
    have d : e.hom.app (a ⊗ a') ⊵ₗ H.obj m ≫ δ F' a a' ⊵ₗ H.obj m =
        δ F a a' ⊵ₗ H.obj m ≫ (e.hom.app a ⊗ₘ e.hom.app a') ⊵ₗ H.obj m := by
      rw [← MonoidalLeftAction.comp_actionHomLeft, app_comp_δ,
        MonoidalLeftAction.comp_actionHomLeft]
    have t : (e.hom.app a ⊗ₘ e.hom.app a') ⊵ₗ H.obj m ≫
        (αₗ (F'.obj a) (F'.obj a') (H.obj m)).hom =
        (αₗ (F.obj a) (F.obj a') (H.obj m)).hom ≫
          e.hom.app a ⊵ₗ (F.obj a' ⊙ₗ H.obj m) ≫
            F'.obj a ⊴ₗ (e.hom.app a' ⊵ₗ H.obj m) := by
      simp [MonoidalCategory.tensorHom_def, MonoidalLeftAction.comp_actionHomLeft]
    have x : F.obj a ⊴ₗ (l.iso a' m).hom ≫ e.hom.app a ⊵ₗ (F.obj a' ⊙ₗ H.obj m) =
        e.hom.app a ⊵ₗ H.obj (a' ⊙ₗ m) ≫ F'.obj a ⊴ₗ (l.iso a' m).hom :=
      MonoidalLeftAction.action_exchange _ _
    change ((l.iso (a ⊗ a') m).hom ≫ e.hom.app (a ⊗ a') ⊵ₗ H.obj m) ≫
        δ F' a a' ⊵ₗ H.obj m ≫ (αₗ (F'.obj a) (F'.obj a') (H.obj m)).hom =
      H.map (αₗ a a' m).hom ≫
        ((l.iso a (a' ⊙ₗ m)).hom ≫ e.hom.app a ⊵ₗ H.obj (a' ⊙ₗ m)) ≫
          F'.obj a ⊴ₗ ((l.iso a' m).hom ≫ e.hom.app a' ⊵ₗ H.obj m)
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% d, t, reassoc_of% h, reassoc_of% x]
  unitality m := by
    have h : (l.iso (𝟙_ A) m).hom ≫ η F ⊵ₗ H.obj m ≫ (λₗ[B] (H.obj m)).hom =
        H.map (λₗ[A] m).hom := l.unitality m
    have d : e.hom.app (𝟙_ A) ⊵ₗ H.obj m ≫ η F' ⊵ₗ H.obj m = η F ⊵ₗ H.obj m := by
      rw [← MonoidalLeftAction.comp_actionHomLeft, app_comp_η]
    change ((l.iso (𝟙_ A) m).hom ≫ e.hom.app (𝟙_ A) ⊵ₗ H.obj m) ≫
      η F' ⊵ₗ H.obj m ≫ (λₗ[B] (H.obj m)).hom = H.map (λₗ[A] m).hom
    rw [Category.assoc, reassoc_of% d, h]

/-- Transport of a right linear structure along a monoidal isomorphism. -/
private noncomputable def rightOfIso [MonoidalRightAction K M] [MonoidalRightAction L N]
    {G G' : K ⥤ L} [G.Monoidal] [G'.Monoidal] {H : M ⥤ N} (r : RightLinearOver G H)
    (e : G ≅ G') [NatTrans.IsMonoidal e.hom] : RightLinearOver G' H where
  iso m c := r.iso m c ≪≫
    { hom := H.obj m ⊴ᵣ e.hom.app c
      inv := H.obj m ⊴ᵣ e.inv.app c
      hom_inv_id := by
        rw [← MonoidalRightAction.actionHomRight_comp, Iso.hom_inv_id_app,
          MonoidalRightAction.actionHomRight_id]
      inv_hom_id := by
        rw [← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id_app,
          MonoidalRightAction.actionHomRight_id] }
  naturality_left {m m'} g c := by
    have h : H.map (g ⊵ᵣ c) ≫ (r.iso m' c).hom = (r.iso m c).hom ≫ H.map g ⊵ᵣ G.obj c :=
      r.naturality_left g c
    have n : H.obj m ⊴ᵣ e.hom.app c ≫ H.map g ⊵ᵣ G'.obj c =
        H.map g ⊵ᵣ G.obj c ≫ H.obj m' ⊴ᵣ e.hom.app c :=
      MonoidalRightAction.action_exchange _ _
    change H.map (g ⊵ᵣ c) ≫ (r.iso m' c).hom ≫ H.obj m' ⊴ᵣ e.hom.app c =
      ((r.iso m c).hom ≫ H.obj m ⊴ᵣ e.hom.app c) ≫ H.map g ⊵ᵣ G'.obj c
    rw [reassoc_of% h, Category.assoc, n]
  naturality_right m {c c'} f := by
    have h : H.map (m ⊴ᵣ f) ≫ (r.iso m c').hom = (r.iso m c).hom ≫ H.obj m ⊴ᵣ G.map f :=
      r.naturality_right m f
    have n : H.obj m ⊴ᵣ G.map f ≫ H.obj m ⊴ᵣ e.hom.app c' =
        H.obj m ⊴ᵣ e.hom.app c ≫ H.obj m ⊴ᵣ G'.map f := by
      rw [← MonoidalRightAction.actionHomRight_comp, e.hom.naturality,
        MonoidalRightAction.actionHomRight_comp]
    change H.map (m ⊴ᵣ f) ≫ (r.iso m c').hom ≫ H.obj m ⊴ᵣ e.hom.app c' =
      ((r.iso m c).hom ≫ H.obj m ⊴ᵣ e.hom.app c) ≫ H.obj m ⊴ᵣ G'.map f
    rw [reassoc_of% h, n, Category.assoc]
  associativity m c c' := by
    have h : (r.iso m (c ⊗ c')).hom ≫ H.obj m ⊴ᵣ δ G c c' ≫
        (αᵣ (H.obj m) (G.obj c) (G.obj c')).hom =
        H.map (αᵣ m c c').hom ≫ (r.iso (m ⊙ᵣ c) c').hom ≫ (r.iso m c).hom ⊵ᵣ G.obj c' :=
      r.associativity m c c'
    have d : H.obj m ⊴ᵣ e.hom.app (c ⊗ c') ≫ H.obj m ⊴ᵣ δ G' c c' =
        H.obj m ⊴ᵣ δ G c c' ≫ H.obj m ⊴ᵣ (e.hom.app c ⊗ₘ e.hom.app c') := by
      rw [← MonoidalRightAction.actionHomRight_comp, app_comp_δ,
        MonoidalRightAction.actionHomRight_comp]
    have t : H.obj m ⊴ᵣ (e.hom.app c ⊗ₘ e.hom.app c') ≫
        (αᵣ (H.obj m) (G'.obj c) (G'.obj c')).hom =
        (αᵣ (H.obj m) (G.obj c) (G.obj c')).hom ≫
          (H.obj m ⊙ᵣ G.obj c) ⊴ᵣ e.hom.app c' ≫
            (H.obj m ⊴ᵣ e.hom.app c) ⊵ᵣ G'.obj c' := by
      simp [MonoidalCategory.tensorHom_def', MonoidalRightAction.actionHomRight_comp]
    have x : H.obj (m ⊙ᵣ c) ⊴ᵣ e.hom.app c' ≫ (r.iso m c).hom ⊵ᵣ G'.obj c' =
        (r.iso m c).hom ⊵ᵣ G.obj c' ≫ (H.obj m ⊙ᵣ G.obj c) ⊴ᵣ e.hom.app c' :=
      MonoidalRightAction.action_exchange _ _
    change ((r.iso m (c ⊗ c')).hom ≫ H.obj m ⊴ᵣ e.hom.app (c ⊗ c')) ≫
        H.obj m ⊴ᵣ δ G' c c' ≫ (αᵣ (H.obj m) (G'.obj c) (G'.obj c')).hom =
      H.map (αᵣ m c c').hom ≫
        ((r.iso (m ⊙ᵣ c) c').hom ≫ H.obj (m ⊙ᵣ c) ⊴ᵣ e.hom.app c') ≫
          ((r.iso m c).hom ≫ H.obj m ⊴ᵣ e.hom.app c) ⊵ᵣ G'.obj c'
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% d, t, reassoc_of% h, reassoc_of% x]
  unitality m := by
    have h : (r.iso m (𝟙_ K)).hom ≫ H.obj m ⊴ᵣ η G ≫ (ρᵣ[L] (H.obj m)).hom =
        H.map (ρᵣ[K] m).hom := r.unitality m
    have d : H.obj m ⊴ᵣ e.hom.app (𝟙_ K) ≫ H.obj m ⊴ᵣ η G' = H.obj m ⊴ᵣ η G := by
      rw [← MonoidalRightAction.actionHomRight_comp, app_comp_η]
    change ((r.iso m (𝟙_ K)).hom ≫ H.obj m ⊴ᵣ e.hom.app (𝟙_ K)) ≫
      H.obj m ⊴ᵣ η G' ≫ (ρᵣ[L] (H.obj m)).hom = H.map (ρᵣ[K] m).hom
    rw [Category.assoc, reassoc_of% d, h]

/-- Compatibility of left and right linear structures passes to composites. -/
private theorem bilinear_comp [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    [MonoidalLeftAction B' N'] [MonoidalRightAction K M] [MonoidalRightAction L N]
    [MonoidalRightAction L' N'] {F : A ⥤ B} {F' : B ⥤ B'} [F.Monoidal] [F'.Monoidal]
    {G : K ⥤ L} {G' : L ⥤ L'} [G.Monoidal] [G'.Monoidal] {H : M ⥤ N} {H' : N ⥤ N'}
    (l : LeftLinearOver F H) (l' : LeftLinearOver F' H')
    (r : RightLinearOver G H) (r' : RightLinearOver G' H') (a : A) (m : M) (c : K)
    {α₀ : (a ⊙ₗ m) ⊙ᵣ c ⟶ a ⊙ₗ (m ⊙ᵣ c)}
    {α₁ : (F.obj a ⊙ₗ H.obj m) ⊙ᵣ G.obj c ⟶ F.obj a ⊙ₗ (H.obj m ⊙ᵣ G.obj c)}
    {α₂ : (F'.obj (F.obj a) ⊙ₗ H'.obj (H.obj m)) ⊙ᵣ G'.obj (G.obj c) ⟶
      F'.obj (F.obj a) ⊙ₗ (H'.obj (H.obj m) ⊙ᵣ G'.obj (G.obj c))}
    (h₁ : H.map α₀ ≫ (l.iso a (m ⊙ᵣ c)).hom ≫ F.obj a ⊴ₗ (r.iso m c).hom =
      (r.iso (a ⊙ₗ m) c).hom ≫ (l.iso a m).hom ⊵ᵣ G.obj c ≫ α₁)
    (h₂ : H'.map α₁ ≫ (l'.iso (F.obj a) (H.obj m ⊙ᵣ G.obj c)).hom ≫
        F'.obj (F.obj a) ⊴ₗ (r'.iso (H.obj m) (G.obj c)).hom =
      (r'.iso (F.obj a ⊙ₗ H.obj m) (G.obj c)).hom ≫
        (l'.iso (F.obj a) (H.obj m)).hom ⊵ᵣ G'.obj (G.obj c) ≫ α₂) :
    H'.map (H.map α₀) ≫
        (H'.map (l.iso a (m ⊙ᵣ c)).hom ≫ (l'.iso (F.obj a) (H.obj (m ⊙ᵣ c))).hom) ≫
          F'.obj (F.obj a) ⊴ₗ
            (H'.map (r.iso m c).hom ≫ (r'.iso (H.obj m) (G.obj c)).hom) =
      (H'.map (r.iso (a ⊙ₗ m) c).hom ≫ (r'.iso (H.obj (a ⊙ₗ m)) (G.obj c)).hom) ≫
        (H'.map (l.iso a m).hom ≫ (l'.iso (F.obj a) (H.obj m)).hom) ⊵ᵣ
          G'.obj (G.obj c) ≫ α₂ := by
  have h₃ := congrArg (fun x => H'.map x) h₁
  simp only [Functor.map_comp] at h₃
  have x₁ : H'.map (F.obj a ⊴ₗ (r.iso m c).hom) ≫
      (l'.iso (F.obj a) (H.obj m ⊙ᵣ G.obj c)).hom =
      (l'.iso (F.obj a) (H.obj (m ⊙ᵣ c))).hom ≫
        F'.obj (F.obj a) ⊴ₗ H'.map (r.iso m c).hom :=
    l'.naturality_right (F.obj a) (r.iso m c).hom
  have x₂ : H'.map ((l.iso a m).hom ⊵ᵣ G.obj c) ≫
      (r'.iso (F.obj a ⊙ₗ H.obj m) (G.obj c)).hom =
      (r'.iso (H.obj (a ⊙ₗ m)) (G.obj c)).hom ≫
        H'.map (l.iso a m).hom ⊵ᵣ G'.obj (G.obj c) :=
    r'.naturality_left (l.iso a m).hom (G.obj c)
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc]
  rw [← reassoc_of% x₁, reassoc_of% h₃, h₂, reassoc_of% x₂]

/-- Compatibility of left and right linear structures passes along isomorphisms. -/
private theorem bilinear_ofIso [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    [MonoidalRightAction K M] [MonoidalRightAction L N] {F F' : A ⥤ B} [F.Monoidal]
    {G G' : K ⥤ L} [G.Monoidal] {H : M ⥤ N}
    (l : LeftLinearOver F H) (r : RightLinearOver G H) (e : F ≅ F') (e' : G ≅ G')
    (a : A) (m : M) (c : K)
    {α₀ : (a ⊙ₗ m) ⊙ᵣ c ⟶ a ⊙ₗ (m ⊙ᵣ c)}
    {α₁ : (F.obj a ⊙ₗ H.obj m) ⊙ᵣ G.obj c ⟶ F.obj a ⊙ₗ (H.obj m ⊙ᵣ G.obj c)}
    {α₂ : (F'.obj a ⊙ₗ H.obj m) ⊙ᵣ G'.obj c ⟶ F'.obj a ⊙ₗ (H.obj m ⊙ᵣ G'.obj c)}
    (h : H.map α₀ ≫ (l.iso a (m ⊙ᵣ c)).hom ≫ F.obj a ⊴ₗ (r.iso m c).hom =
      (r.iso (a ⊙ₗ m) c).hom ≫ (l.iso a m).hom ⊵ᵣ G.obj c ≫ α₁)
    (n : α₁ ≫ e.hom.app a ⊵ₗ (H.obj m ⊙ᵣ G.obj c) ≫
        F'.obj a ⊴ₗ (H.obj m ⊴ᵣ e'.hom.app c) =
      (e.hom.app a ⊵ₗ H.obj m) ⊵ᵣ G.obj c ≫
        (F'.obj a ⊙ₗ H.obj m) ⊴ᵣ e'.hom.app c ≫ α₂) :
    H.map α₀ ≫ ((l.iso a (m ⊙ᵣ c)).hom ≫ e.hom.app a ⊵ₗ H.obj (m ⊙ᵣ c)) ≫
        F'.obj a ⊴ₗ ((r.iso m c).hom ≫ H.obj m ⊴ᵣ e'.hom.app c) =
      ((r.iso (a ⊙ₗ m) c).hom ≫ H.obj (a ⊙ₗ m) ⊴ᵣ e'.hom.app c) ≫
        ((l.iso a m).hom ≫ e.hom.app a ⊵ₗ H.obj m) ⊵ᵣ G'.obj c ≫ α₂ := by
  have x : F.obj a ⊴ₗ (r.iso m c).hom ≫ e.hom.app a ⊵ₗ (H.obj m ⊙ᵣ G.obj c) =
      e.hom.app a ⊵ₗ H.obj (m ⊙ᵣ c) ≫ F'.obj a ⊴ₗ (r.iso m c).hom :=
    MonoidalLeftAction.action_exchange _ _
  have y₁ : H.obj (a ⊙ₗ m) ⊴ᵣ e'.hom.app c ≫ (l.iso a m).hom ⊵ᵣ G'.obj c =
      (l.iso a m).hom ⊵ᵣ G.obj c ≫ (F.obj a ⊙ₗ H.obj m) ⊴ᵣ e'.hom.app c :=
    MonoidalRightAction.action_exchange _ _
  have y₂ : (F.obj a ⊙ₗ H.obj m) ⊴ᵣ e'.hom.app c ≫
      (e.hom.app a ⊵ₗ H.obj m) ⊵ᵣ G'.obj c =
      (e.hom.app a ⊵ₗ H.obj m) ⊵ᵣ G.obj c ≫ (F'.obj a ⊙ₗ H.obj m) ⊴ᵣ e'.hom.app c :=
    MonoidalRightAction.action_exchange _ _
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc]
  rw [← reassoc_of% x, reassoc_of% h, n, reassoc_of% y₁, reassoc_of% y₂]

end LinearOver

section MiddleAssoc

universe v u

variable {A K M : Type u} [Category.{v} A] [MonoidalCategory A]
  [Category.{v} K] [MonoidalCategory K] [Category.{v} M]

/-- The middle associator is compatible with the unit isomorphisms of the right action. -/
private theorem middleAssocIso_unit [MonoidalLeftAction A M] [MonoidalRightAction K M]
    [h : BimoduleCategory A K M] (a : A) (m : M) :
    a ⊴ₗ (ρᵣ[K] m).inv =
      (ρᵣ[K] (a ⊙ₗ m)).inv ≫ (BimoduleCategory.middleAssocIso a m (𝟙_ K)).hom := by
  have h₁ : (BimoduleCategory.middleAssocIso a m (𝟙_ K)).hom ≫ a ⊴ₗ (ρᵣ[K] m).hom =
      (ρᵣ[K] (a ⊙ₗ m)).hom := by
    cases h
    simp [*]
  rw [Iso.eq_inv_comp, ← h₁, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
    Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The middle associator is natural in the two acting objects. -/
private theorem middleAssocIso_natural [MonoidalLeftAction A M] [MonoidalRightAction K M]
    [BimoduleCategory A K M] {a a' : A} (f : a ⟶ a') (m : M) {c c' : K} (g : c ⟶ c') :
    (BimoduleCategory.middleAssocIso a m c).hom ≫ f ⊵ₗ (m ⊙ᵣ c) ≫ a' ⊴ₗ (m ⊴ᵣ g) =
      (f ⊵ₗ m) ⊵ᵣ c ≫ (a' ⊙ₗ m) ⊴ᵣ g ≫ (BimoduleCategory.middleAssocIso a' m c').hom := by
  have h₁ : (f ⊵ₗ m) ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso a' m c).hom =
      (BimoduleCategory.middleAssocIso a m c).hom ≫ f ⊵ₗ (m ⊙ᵣ c) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 c)
  have h₂ : (a' ⊙ₗ m) ⊴ᵣ g ≫ (BimoduleCategory.middleAssocIso a' m c').hom =
      (BimoduleCategory.middleAssocIso a' m c).hom ≫ a' ⊴ₗ (m ⊴ᵣ g) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a') (𝟙 m) g
  rw [h₂, reassoc_of% h₁]

end MiddleAssoc

variable {k : Type w} [Field k] {C E E' W : FinTensorCat.{w, w, w + 1} k}
  {P : Product C C.mop E} {P' : Product C.mop C E'} {T : Product C E' W} {T' : Product E C W}
  {U' : Product (vect k) C C} {J : FinBimodCat k W C}

attribute [local instance] zigzagRightAction zigzagLeftAction zigzagOuterLeftAction
  zigzagOuterRightAction zigzagRightBimodule zigzagLeftBimodule

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory unitSectionMonoidal

namespace Product

/-- The functor `(c₁, d, c₂) ↦ (c₁ ⊠ d, c₂)` from `C × (Cᵐᵒᵖ × C)` to `E × C`, for a
presentation of `E` as the product `C ⊠ Cᵐᵒᵖ`. -/
def zigzagBracketing (P : Product C C.mop E) :
    C.carrier × (C.mop.carrier × C.carrier) ⥤ E.carrier × C.carrier :=
  prod.inverseAssociator C.carrier C.mop.carrier C.carrier ⋙ P.functor.prod (𝟭 C.carrier)

/-- The functor `(c₁, d, c₂) ↦ (c₁ ⊠ d, c₂)` is monoidal: its tensorator is that of the
presentation of `E` in the first component and the identity in the second. -/
instance (P : Product C C.mop E) : P.zigzagBracketing.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso P.functor).prod (Iso.refl (𝟙_ C.carrier))
      μIso := fun ξ ξ' => (Functor.Monoidal.μIso P.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)).prod
        (Iso.refl (ξ.2.2 ⊗ ξ'.2.2))
      μIso_hom_natural_left := fun f ξ' => Prod.ext
        (μ_natural_left (F := P.functor) (Prod.mkHom f.1 f.2.1) (ξ'.1, ξ'.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun ξ' f => Prod.ext
        (μ_natural_right (F := P.functor) (ξ'.1, ξ'.2.1) (Prod.mkHom f.1 f.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun ξ ξ' ξ'' => Prod.ext
        (associativity (F := P.functor) (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1) (ξ''.1, ξ''.2.1))
        (by
          change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom =
            (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
          simp)
      left_unitality := fun ξ => Prod.ext
        (left_unitality (F := P.functor) (ξ.1, ξ.2.1))
        (by
          change (λ_ ξ.2.2).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ ξ.2.2).hom
          simp)
      right_unitality := fun ξ => Prod.ext
        (right_unitality (F := P.functor) (ξ.1, ξ.2.1))
        (by
          change (ρ_ ξ.2.2).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ ξ.2.2).hom
          simp) }

/-- The identity functor of `C × C`, with values in the product of the underlying
categories of the evaluation and of the identity bimodule category of `C`. -/
def toEvaluationProd (P : Product C C.mop E) :
    C.carrier × C.carrier ⥤ P.evaluation.carrier × (FinBimodCat.regular C).carrier :=
  𝟭 (C.carrier × C.carrier)

/-- The zigzag left action of `C × (Cᵐᵒᵖ × C)` on `C × C` is the componentwise action of
`E × C` on the evaluation and on `C`, through the functor `(c₁, d, c₂) ↦ (c₁ ⊠ d, c₂)`. -/
noncomputable def evaluationLeftLinearOver (P : Product C C.mop E) :
    LeftLinearOver P.zigzagBracketing P.toEvaluationProd where
  iso ξ j := (P.evaluationIso (ξ.1, ξ.2.1) j.1).symm.prod (Iso.refl (ξ.2.2 ⊗ j.2))
  naturality_left {ξ ξ'} f j :=
    Prod.ext
      (comp_inv_eq_inv_comp (P.evaluationIso (ξ.1, ξ.2.1) j.1) (P.evaluationIso (ξ'.1, ξ'.2.1) j.1)
        (P.evaluationIso_naturality_left (Prod.mkHom f.1 f.2.1) j.1))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right ξ {j j'} g :=
    Prod.ext
      (comp_inv_eq_inv_comp (P.evaluationIso (ξ.1, ξ.2.1) j.1) (P.evaluationIso (ξ.1, ξ.2.1) j'.1)
        (P.evaluationIso_naturality_right (ξ.1, ξ.2.1) g.1))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity ξ ξ' j := by
    refine Prod.ext ?_ ?_
    · exact leftComparison_inv_associativity (μ P.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1))
        (δ P.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)) (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (P.evaluationIso_associativity (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1) j.1).symm
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.2 ≫ (α_ ξ.2.2 ξ'.2.2 j.2).hom =
        (α_ ξ.2.2 ξ'.2.2 j.2).hom ≫ 𝟙 _ ≫ ξ.2.2 ◁ 𝟙 _
      simp
  unitality j := by
    refine Prod.ext ?_ ?_
    · exact leftComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _
        (P.evaluationIso_unitality j.1).symm
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.2 ≫ (λ_ j.2).hom = (λ_ j.2).hom
      simp

/-- The outer right action of `C` on `C × C` is the componentwise action of `Vect × C` on
the evaluation and on `C`, through the functor `c ↦ (k, c)`. -/
noncomputable def evaluationRightLinearOver (P : Product C C.mop E) :
    RightLinearOver (Prod.sectR (𝟙_ (vect k).carrier) C.carrier) P.toEvaluationProd where
  iso j c := (ρᵣ[(vect k).carrier] (P.toEvaluationProd.obj j).1).symm.prod (Iso.refl (j.2 ⊗ c))
  naturality_left {j j'} g c :=
    Prod.ext (MonoidalRightAction.actionUnitIso_inv_naturality (C := (vect k).carrier)
        (D := P.evaluation.carrier) g.1).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right j {c c'} f := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (ρᵣ[(vect k).carrier] (P.toEvaluationProd.obj j).1).inv =
      (ρᵣ[(vect k).carrier] (P.toEvaluationProd.obj j).1).inv ≫
        (P.toEvaluationProd.obj j).1 ⊴ᵣ 𝟙 (𝟙_ (vect k).carrier)
    simp
  associativity j c c' := by
    refine Prod.ext ?_ ?_
    · exact rightUnitIso_inv_associativity (A := (vect k).carrier) (P.toEvaluationProd.obj j).1
    · change 𝟙 _ ≫ j.2 ◁ 𝟙 _ ≫ (α_ j.2 c c').inv = (α_ j.2 c c').inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ c'
      simp
  unitality j := by
    refine Prod.ext ?_ ?_
    · change (ρᵣ[(vect k).carrier] (P.toEvaluationProd.obj j).1).inv ≫
        (P.toEvaluationProd.obj j).1 ⊴ᵣ 𝟙 (𝟙_ (vect k).carrier) ≫
          (ρᵣ[(vect k).carrier] (P.toEvaluationProd.obj j).1).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ j.2 ◁ 𝟙 _ ≫ (ρ_ j.2).hom = (ρ_ j.2).hom
      simp

/-- The two linear structures of the identity functor of `C × C` are compatible. -/
theorem isBilinearOver_evaluation (P : Product C C.mop E) :
    IsBilinearOver P.evaluationLeftLinearOver P.evaluationRightLinearOver := by
  intro ξ j c
  refine Prod.ext ?_ ?_
  · have u (a : E.carrier) (m : P.evaluation.carrier) :
        a ⊴ₗ (ρᵣ[(vect k).carrier] m).inv = (ρᵣ[(vect k).carrier] (a ⊙ₗ m)).inv ≫
          (BimoduleCategory.middleAssocIso a m (𝟙_ (vect k).carrier)).hom :=
      middleAssocIso_unit a m
    have h := rightUnitIso_inv_comp (A := (vect k).carrier) (D := P.evaluation.carrier)
      (P.evaluationIso (ξ.1, ξ.2.1) j.1).inv
      (u (P.functor.obj (ξ.1, ξ.2.1)) (P.toEvaluationProd.obj j).1)
    exact h
  · change (α_ ξ.2.2 j.2 c).hom ≫ 𝟙 _ ≫ ξ.2.2 ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ c ≫ (α_ ξ.2.2 j.2 c).hom
    simp

end Product

/-- The generators `u ⊠ v` of `ev ⊠ id_C` commute with the zigzag left action of
`C × (Cᵐᵒᵖ × C)` through the generators `c₁ ⊠ (d ⊠ c₂)` of the triple product, and with the
right action of `C`; the two structures are compatible. -/
theorem exists_linearOver_zigzagTarget (hT : Product.IsAssociative P P' T T')
    (hU' : U'.IsLeftUnit)
    (eJ : FinBimodCat.ExternalProduct P.evaluation (FinBimodCat.regular C) T' U' J) :
    ∃ (l : LeftLinearOver (P'.zigzagGenerators T) (zigzagTarget eJ))
      (ro : RightLinearOver (𝟭 C.carrier) (zigzagTarget eJ)), IsBilinearOver l ro := by
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := hT
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU'
  let eφ : P'.zigzagGenerators T ≅ P.zigzagBracketing ⋙ T'.functor :=
    NatIso.ofComponents (fun ξ => φ ξ.1 ξ.2.1 ξ.2.2) (fun f => hφ₁ f.1 f.2.1 f.2.2)
  have : NatTrans.IsMonoidal eφ.hom :=
    { unit := (Category.assoc _ _ _).trans hφ₃
      tensor := fun ξ ξ' =>
        (Category.assoc _ _ _).trans (hφ₂ ξ.1 ξ'.1 ξ.2.1 ξ'.2.1 ξ.2.2 ξ'.2.2) }
  have : NatTrans.IsMonoidal eφ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal eφ.inv)
  let eψ : Prod.sectR (𝟙_ (vect k).carrier) C.carrier ⋙ U'.functor ≅ 𝟭 C.carrier :=
    NatIso.ofComponents ψ (fun f => hψ₁ f)
  have : NatTrans.IsMonoidal eψ.hom :=
    { unit := by
        have h : ε (Prod.sectR (𝟙_ (vect k).carrier) C.carrier ⋙ U'.functor) = ε U'.functor :=
          (congrArg (ε U'.functor ≫ ·) (U'.functor.map_id _)).trans (Category.comp_id _)
        exact (congrArg (· ≫ (ψ (𝟙_ C.carrier)).hom) h).trans hψ₃
      tensor := fun c c' =>
        ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm }
  have hc : IsBilinearOver (leftComp P.evaluationLeftLinearOver eJ.leftLinearOver)
      (rightComp P.evaluationRightLinearOver eJ.rightLinearOver) := by
    intro ξ j c
    have h := bilinear_comp P.evaluationLeftLinearOver eJ.leftLinearOver
      P.evaluationRightLinearOver eJ.rightLinearOver ξ j c
      (P.isBilinearOver_evaluation ξ j c)
      (eJ.isBilinearOver (P.zigzagBracketing.obj ξ) (P.toEvaluationProd.obj j)
        ((Prod.sectR (𝟙_ (vect k).carrier) C.carrier).obj c))
    exact h
  refine ⟨leftOfIso (leftComp P.evaluationLeftLinearOver eJ.leftLinearOver) eφ.symm,
    rightOfIso (rightComp P.evaluationRightLinearOver eJ.rightLinearOver) eψ, ?_⟩
  intro ξ j c
  refine bilinear_ofIso (leftComp P.evaluationLeftLinearOver eJ.leftLinearOver)
    (rightComp P.evaluationRightLinearOver eJ.rightLinearOver) eφ.symm eψ ξ j c (hc ξ j c) ?_
  generalize eφ.symm.hom.app ξ = f
  generalize eψ.hom.app c = g
  exact middleAssocIso_natural f _ g

end FinTensorCat

end TensorCat
