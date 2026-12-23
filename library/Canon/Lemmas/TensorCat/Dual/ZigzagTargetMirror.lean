/-
The generators of `id ⊠ ev` are linear over the generators of the triple product
`Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)`.
-/
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.ZigzagGeneratorsMirror

/-!
# The second factor of the second zigzag on generators

Let `C` be a finite tensor category, `E` a product `C ⊠ Cᵐᵒᵖ`, `W` a triple product
`Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)`, and `J` a product `id ⊠ ev` of the identity bimodule category of the
monoidal opposite of `C` and the evaluation, a bimodule category from `W` to `Cᵐᵒᵖ`, the
latter presented as `Cᵐᵒᵖ ⊠ Vect`. The generators `z ⊠ u` of `J` form a functor
`Cᵐᵒᵖ × C ⥤ J` (`TensorCat.FinTensorCat.zigzagMirrorTarget`).

* `TensorCat.FinTensorCat.exists_linearOver_zigzagMirrorTarget`: this functor commutes with
  the left action `(d₁, c, d₂) ⊙ₗ (z, u) = (d₁ ⊗ z, (c ⊗ u) ⊗ d₂)` of the second zigzag
  through the generators `d₁ ⊠ (c ⊠ d₂)` of `W`, and with the right action
  `(z, u) ⊙ᵣ d = (z ⊗ d, u)` of `Cᵐᵒᵖ`, by compatible isomorphisms.

The left structure is the composite of two comparisons: of the two-sided action on `C`
with the action of `E` on the evaluation
(`TensorCat.FinTensorCat.Product.mirrorEvaluationLeftLinearOver`), and of the external
product with the componentwise actions. The right structure is the composite of the unit
isomorphism of the action of vector spaces on the evaluation
(`TensorCat.FinTensorCat.Product.mirrorEvaluationRightLinearOver`), of the external product,
and of the unit constraint `d ⊠ k ≅ d`.

The statement for the first zigzag is in `Canon.Lemmas.TensorCat.Dual.ZigzagTarget`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

namespace FinTensorCat

section Comparison

variable {A B D : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category D]

/-- A commutative square of isomorphisms, inverted. -/
private theorem comp_inv_eq_inv_comp {X Y X' Y' : D} {f : Y ⟶ Y'} {g : X ⟶ X'}
    (e : X ≅ Y) (e' : X' ≅ Y') (h : g ≫ e'.hom = e.hom ≫ f) :
    f ≫ e'.inv = e.inv ≫ g := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The left action of an object preserves one-sided inverses. -/
private theorem actionHomRight_comp_eq_id [MonoidalLeftAction A D] (X : A) {m n : D}
    {u : m ⟶ n} {v : n ⟶ m} (h : u ≫ v = 𝟙 m) : X ⊴ₗ u ≫ X ⊴ₗ v = 𝟙 (X ⊙ₗ m) := by
  simpa using congrArg (fun t => X ⊴ₗ t) h

/-- The left action on an object preserves one-sided inverses. -/
private theorem actionHomLeft_comp_eq_id [MonoidalLeftAction A D] {X Y : A} (m : D)
    {u : X ⟶ Y} {v : Y ⟶ X} (h : u ≫ v = 𝟙 X) : u ⊵ₗ m ≫ v ⊵ₗ m = 𝟙 (X ⊙ₗ m) := by
  simpa using congrArg (fun t => t ⊵ₗ m) h

/-- The associativity of a comparison of left actions, inverted. -/
private theorem leftComparison_inv_associativity [MonoidalLeftAction A D] {X Y Z : A}
    {m n p q : D} (f : X ⊗ Y ⟶ Z) (g : Z ⟶ X ⊗ Y) (h : g ≫ f = 𝟙 Z)
    (e₁ : Z ⊙ₗ m ≅ p) (e₂ : X ⊙ₗ n ≅ q) (e₃ : Y ⊙ₗ m ≅ n) (a : p ⟶ q)
    (w : f ⊵ₗ m ≫ e₁.hom ≫ a = (αₗ X Y m).hom ≫ X ⊴ₗ e₃.hom ≫ e₂.hom) :
    e₁.inv ≫ g ⊵ₗ m ≫ (αₗ X Y m).hom = a ≫ e₂.inv ≫ X ⊴ₗ e₃.inv := by
  have hg := actionHomLeft_comp_eq_id m h
  have h₃ := actionHomRight_comp_eq_id X e₃.hom_inv_id
  rw [Iso.inv_comp_eq]
  calc g ⊵ₗ m ≫ (αₗ X Y m).hom
      = g ⊵ₗ m ≫ ((αₗ X Y m).hom ≫ X ⊴ₗ e₃.hom ≫ e₂.hom) ≫ e₂.inv ≫ X ⊴ₗ e₃.inv := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, h₃, Category.comp_id]
    _ = g ⊵ₗ m ≫ (f ⊵ₗ m ≫ e₁.hom ≫ a) ≫ e₂.inv ≫ X ⊴ₗ e₃.inv := by rw [w]
    _ = e₁.hom ≫ a ≫ e₂.inv ≫ X ⊴ₗ e₃.inv := by
        simp only [Category.assoc]
        rw [reassoc_of% hg]

/-- The unitality of a comparison of left actions, inverted. -/
private theorem leftComparison_inv_unitality [MonoidalLeftAction A D] {Z : A} {m p : D}
    (f : 𝟙_ A ⟶ Z) (g : Z ⟶ 𝟙_ A) (h : g ≫ f = 𝟙 Z) (e : Z ⊙ₗ m ≅ p) (l : p ⟶ m)
    (w : f ⊵ₗ m ≫ e.hom ≫ l = (λₗ[A] m).hom) :
    e.inv ≫ g ⊵ₗ m ≫ (λₗ[A] m).hom = l := by
  have hg := actionHomLeft_comp_eq_id m h
  rw [Iso.inv_comp_eq, ← w, reassoc_of% hg]

/-- The inverse of the unit isomorphism of a right action is associative. -/
private theorem rightUnitIso_inv_associativity [MonoidalRightAction A D] (x : D) :
    (ρᵣ[A] x).inv ≫ x ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ (αᵣ x (𝟙_ A) (𝟙_ A)).hom =
      𝟙 x ≫ (ρᵣ[A] x).inv ≫ (ρᵣ[A] x).inv ⊵ᵣ (𝟙_ A) := by
  have h : x ⊴ᵣ (λ_ (𝟙_ A)).hom =
      (αᵣ x (𝟙_ A) (𝟙_ A)).hom ≫ (ρᵣ[A] x).hom ⊵ᵣ (𝟙_ A) := by
    exact MonoidalRightAction.actionHom_leftUnitor _ _
  have key₁ : ∀ {X Y : A} (u : X ⟶ Y) (v : Y ⟶ X), u ≫ v = 𝟙 X →
      x ⊴ᵣ u ≫ x ⊴ᵣ v = 𝟙 (x ⊙ᵣ X) :=
    fun u v huv => by simpa using congrArg (fun t => x ⊴ᵣ t) huv
  have key₂ : ∀ {y z : D} (u : y ⟶ z) (v : z ⟶ y), u ≫ v = 𝟙 y →
      u ⊵ᵣ (𝟙_ A) ≫ v ⊵ᵣ (𝟙_ A) = 𝟙 (y ⊙ᵣ (𝟙_ A)) :=
    fun u v huv => by simpa using congrArg (fun t => t ⊵ᵣ (𝟙_ A)) huv
  have h₁ := key₁ _ _ (λ_ (𝟙_ A)).inv_hom_id
  have h₂ := key₂ _ _ (ρᵣ[A] x).hom_inv_id
  have h₃ : (αᵣ x (𝟙_ A) (𝟙_ A)).hom =
      x ⊴ᵣ (λ_ (𝟙_ A)).hom ≫ (ρᵣ[A] x).inv ⊵ᵣ (𝟙_ A) := by
    rw [h, Category.assoc, h₂, Category.comp_id]
  rw [h₃, reassoc_of% h₁, Category.id_comp]

/-- An inverted comparison of left actions is compatible with the unit isomorphism of a right
action. -/
private theorem leftComparison_inv_rightUnitIso [MonoidalLeftAction A D]
    [MonoidalRightAction B D] (X : A) {m p : D} (e : X ⊙ₗ m ≅ p)
    (a : (X ⊙ₗ m) ⊙ᵣ (𝟙_ B) ⟶ X ⊙ₗ (m ⊙ᵣ (𝟙_ B)))
    (h : a ≫ X ⊴ₗ (ρᵣ[B] m).hom = (ρᵣ[B] (X ⊙ₗ m)).hom) :
    𝟙 p ≫ e.inv ≫ X ⊴ₗ (ρᵣ[B] m).inv = (ρᵣ[B] p).inv ≫ e.inv ⊵ᵣ (𝟙_ B) ≫ a := by
  have h₁ := actionHomRight_comp_eq_id X (ρᵣ[B] m).hom_inv_id
  have ha : a = (ρᵣ[B] (X ⊙ₗ m)).hom ≫ X ⊴ₗ (ρᵣ[B] m).inv := by
    rw [← h, Category.assoc, h₁, Category.comp_id]
  have hn := MonoidalRightAction.actionUnitIso_inv_naturality (C := B) (D := D) e.inv
  rw [ha, reassoc_of% hn, Iso.inv_hom_id_assoc, Category.id_comp]

end Comparison

section Composition

variable {A B R M N Q : Type*} [Category A] [MonoidalCategory A] [Category B]
  [MonoidalCategory B] [Category R] [MonoidalCategory R] [Category M] [Category N] [Category Q]

private theorem leftAction_comp_left [MonoidalLeftAction A M] {X Y Z : A} (u : X ⟶ Y)
    (v : Y ⟶ Z) (m : M) : (u ≫ v) ⊵ₗ m = u ⊵ₗ m ≫ v ⊵ₗ m := by
  simp

private theorem leftAction_comp_right [MonoidalLeftAction A M] (X : A) {m n p : M} (u : m ⟶ n)
    (v : n ⟶ p) : X ⊴ₗ (u ≫ v) = X ⊴ₗ u ≫ X ⊴ₗ v := by
  simp

private theorem rightAction_comp_left [MonoidalRightAction A M] {m n p : M} (u : m ⟶ n)
    (v : n ⟶ p) (X : A) : (u ≫ v) ⊵ᵣ X = u ⊵ᵣ X ≫ v ⊵ᵣ X := by
  simp

private theorem rightAction_comp_right [MonoidalRightAction A M] (m : M) {X Y Z : A}
    (u : X ⟶ Y) (v : Y ⟶ Z) : m ⊴ᵣ (u ≫ v) = m ⊴ᵣ u ≫ m ⊴ᵣ v := by
  simp

private theorem rightAction_id_left [MonoidalRightAction A M] (m : M) (X : A) :
    𝟙 m ⊵ᵣ X = 𝟙 (m ⊙ᵣ X) := by
  simp

private theorem rightAction_exchange [MonoidalRightAction A M] {X Y : A} {m n : M}
    (f : X ⟶ Y) (g : m ⟶ n) : m ⊴ᵣ f ≫ g ⊵ᵣ Y = g ⊵ᵣ X ≫ n ⊴ᵣ f := by
  simpa [MonoidalRightAction.actionHom_def] using
    (MonoidalRightAction.actionHom_comp (𝟙 m) g f (𝟙 Y)).symm

private theorem rightAction_assoc_naturality [MonoidalRightAction A M] (m : M) {X X' Y Y' : A}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    m ⊴ᵣ (f ⊗ₘ g) ≫ (αᵣ m X' Y').hom =
      (αᵣ m X Y).hom ≫ (m ⊴ᵣ f) ⊵ᵣ Y ≫ (m ⊙ᵣ X') ⊴ᵣ g := by
  have h := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 m) f g
  simpa only [MonoidalRightAction.actionHom_def, rightAction_id_left, Category.id_comp,
    Category.assoc] using h

/-- Two commutative squares, pasted. -/
private theorem pasteSquare {x₁ x₂ x₃ x₄ x₅ x₆ : Q} {a : x₁ ⟶ x₂} {i' : x₂ ⟶ x₃}
    {i : x₁ ⟶ x₄} {u : x₄ ⟶ x₃} {v' : x₃ ⟶ x₅} {v : x₄ ⟶ x₆} {u' : x₆ ⟶ x₅}
    (h : a ≫ i' = i ≫ u) (h' : u ≫ v' = v ≫ u') : a ≫ i' ≫ v' = (i ≫ v) ≫ u' := by
  rw [reassoc_of% h, h', Category.assoc]

/-- The image of a commutative square. -/
private theorem mapSquare (H : N ⥤ Q) {x₁ x₂ x₃ x₄ : N} {a : x₁ ⟶ x₂} {b : x₂ ⟶ x₃}
    {c : x₁ ⟶ x₄} {d : x₄ ⟶ x₃} (h : a ≫ b = c ≫ d) :
    H.map a ≫ H.map b = H.map c ≫ H.map d := by
  rw [← H.map_comp, h, H.map_comp]

/-- The associativity of a composite of two comparisons. -/
private theorem pasteAssociativity {H : N ⥤ Q} {m₀ m₁ m₂ m₃ n₁ n₂ : N}
    {i : m₀ ⟶ m₁} {u : m₁ ⟶ m₂} {a : m₂ ⟶ m₃} {b : m₀ ⟶ n₁} {i' : n₁ ⟶ n₂} {v : n₂ ⟶ m₃}
    {x₁ x₂ x₃ x₄ x₅ x₆ : Q}
    {p : H.obj m₁ ⟶ x₁} {q : H.obj m₂ ⟶ x₂} {u' : x₁ ⟶ x₂} {z : x₂ ⟶ x₃} {a' : x₃ ⟶ x₄}
    {r : H.obj m₃ ⟶ x₅} {s : x₅ ⟶ x₄} {t : H.obj n₂ ⟶ x₆} {v' : x₆ ⟶ x₅}
    {y : x₁ ⟶ x₃} {y' : x₆ ⟶ x₄}
    (h₁ : i ≫ u ≫ a = b ≫ i' ≫ v) (h₂ : q ≫ z ≫ a' = H.map a ≫ r ≫ s)
    (h₃ : H.map u ≫ q = p ≫ u') (h₄ : H.map v ≫ r = t ≫ v')
    (hy : y = u' ≫ z) (hy' : y' = v' ≫ s) :
    (H.map i ≫ p) ≫ y ≫ a' = H.map b ≫ (H.map i' ≫ t) ≫ y' := by
  have h : H.map i ≫ H.map u ≫ H.map a = H.map b ≫ H.map i' ≫ H.map v := by
    simpa only [Functor.map_comp] using congrArg (fun t => H.map t) h₁
  rw [hy, hy']
  simp only [Category.assoc]
  rw [← reassoc_of% h₃, h₂, reassoc_of% h, reassoc_of% h₄]

/-- The unitality of a composite of two comparisons. -/
private theorem pasteUnitality {H : N ⥤ Q} {m₀ m₁ m₂ m₃ : N}
    {i : m₀ ⟶ m₁} {u : m₁ ⟶ m₂} {a : m₂ ⟶ m₃} {b : m₀ ⟶ m₃} {x₁ x₂ x₃ : Q}
    {p : H.obj m₁ ⟶ x₁} {q : H.obj m₂ ⟶ x₂} {u' : x₁ ⟶ x₂} {z : x₂ ⟶ x₃}
    {a' : x₃ ⟶ H.obj m₃} {y : x₁ ⟶ x₃}
    (h₁ : i ≫ u ≫ a = b) (h₂ : q ≫ z ≫ a' = H.map a)
    (h₃ : H.map u ≫ q = p ≫ u') (hy : y = u' ≫ z) :
    (H.map i ≫ p) ≫ y ≫ a' = H.map b := by
  rw [hy, ← h₁]
  simp only [Category.assoc, Functor.map_comp]
  rw [← reassoc_of% h₃, h₂]

/-- The composite of two left linear structures. -/
private def leftLinearOverComp [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    [MonoidalLeftAction R Q] {F : A ⥤ B} [F.Monoidal] {F' : B ⥤ R} [F'.Monoidal]
    {G : M ⥤ N} {H : N ⥤ Q} (l : LeftLinearOver F G) (l' : LeftLinearOver F' H) :
    LeftLinearOver (F ⋙ F') (G ⋙ H) where
  iso X m := H.mapIso (l.iso X m) ≪≫ l'.iso (F.obj X) (G.obj m)
  naturality_left {X Y} f m := by
    have h := pasteSquare (mapSquare H (l.naturality_left f m))
      (l'.naturality_left (F.map f) (G.obj m))
    exact h
  naturality_right X {m n} g := by
    have h := pasteSquare (mapSquare H (l.naturality_right X g))
      (l'.naturality_right (F.obj X) (G.map g))
    exact h
  associativity X Y m := by
    have h := pasteAssociativity (H := H) (l.associativity X Y m)
      (l'.associativity (F.obj X) (F.obj Y) (G.obj m))
      (l'.naturality_left (δ F X Y) (G.obj m))
      (l'.naturality_right (F.obj X) (l.iso Y m).hom)
      (leftAction_comp_left _ _ _) (leftAction_comp_right _ _ _)
    exact h
  unitality m := by
    have h := pasteUnitality (H := H) (l.unitality m) (l'.unitality (G.obj m))
      (l'.naturality_left (η F) (G.obj m)) (leftAction_comp_left _ _ _)
    exact h

/-- The composite of two right linear structures. -/
private def rightLinearOverComp [MonoidalRightAction A M] [MonoidalRightAction B N]
    [MonoidalRightAction R Q] {F : A ⥤ B} [F.Monoidal] {F' : B ⥤ R} [F'.Monoidal]
    {G : M ⥤ N} {H : N ⥤ Q} (l : RightLinearOver F G) (l' : RightLinearOver F' H) :
    RightLinearOver (F ⋙ F') (G ⋙ H) where
  iso m X := H.mapIso (l.iso m X) ≪≫ l'.iso (G.obj m) (F.obj X)
  naturality_left {m n} g X := by
    have h := pasteSquare (mapSquare H (l.naturality_left g X))
      (l'.naturality_left (G.map g) (F.obj X))
    exact h
  naturality_right m {X Y} f := by
    have h := pasteSquare (mapSquare H (l.naturality_right m f))
      (l'.naturality_right (G.obj m) (F.map f))
    exact h
  associativity m X Y := by
    have h := pasteAssociativity (H := H) (l.associativity m X Y)
      (l'.associativity (G.obj m) (F.obj X) (F.obj Y))
      (l'.naturality_right (G.obj m) (δ F X Y))
      (l'.naturality_left (l.iso m X).hom (F.obj Y))
      (rightAction_comp_right _ _ _) (rightAction_comp_left _ _ _)
    exact h
  unitality m := by
    have h := pasteUnitality (H := H) (l.unitality m) (l'.unitality (G.obj m))
      (l'.naturality_right (G.obj m) (η F)) (rightAction_comp_right _ _ _)
    exact h

/-- A monoidal transformation commutes with the inverse tensor constraints. -/
private theorem isMonoidal_app_δ {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] (e : F ⟶ F')
    (he : NatTrans.IsMonoidal e) (X Y : A) :
    e.app (X ⊗ Y) ≫ δ F' X Y = δ F X Y ≫ (e.app X ⊗ₘ e.app Y) := by
  have h := he.tensor X Y
  calc e.app (X ⊗ Y) ≫ δ F' X Y
      = δ F X Y ≫ (μ F X Y ≫ e.app (X ⊗ Y)) ≫ δ F' X Y := by
        rw [Category.assoc, ← Category.assoc (δ F X Y), Functor.Monoidal.δ_μ, Category.id_comp]
    _ = δ F X Y ≫ ((e.app X ⊗ₘ e.app Y) ≫ μ F' X Y) ≫ δ F' X Y := by rw [h]
    _ = δ F X Y ≫ (e.app X ⊗ₘ e.app Y) := by
        rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- A monoidal transformation commutes with the inverse unit constraints. -/
private theorem isMonoidal_app_η {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] (e : F ⟶ F')
    (he : NatTrans.IsMonoidal e) : e.app (𝟙_ A) ≫ η F' = η F := by
  have h := he.unit
  calc e.app (𝟙_ A) ≫ η F'
      = η F ≫ (ε F ≫ e.app (𝟙_ A)) ≫ η F' := by
        rw [Category.assoc, ← Category.assoc (η F), Functor.Monoidal.η_ε, Category.id_comp]
    _ = η F ≫ ε F' ≫ η F' := by rw [h]
    _ = η F := by rw [Functor.Monoidal.ε_η, Category.comp_id]

/-- The right action on an object preserves isomorphisms. -/
private def rightActionIso [MonoidalRightAction A M] (m : M) {X Y : A} (f : X ≅ Y) :
    m ⊙ᵣ X ≅ m ⊙ᵣ Y where
  hom := m ⊴ᵣ f.hom
  inv := m ⊴ᵣ f.inv
  hom_inv_id := by
    rw [← rightAction_comp_right, f.hom_inv_id]
    simp
  inv_hom_id := by
    rw [← rightAction_comp_right, f.inv_hom_id]
    simp

private theorem ofIso_associativity [MonoidalRightAction B N] {X X' Y Y' Z Z' : B}
    {x y p q : N} {i : p ⟶ x ⊙ᵣ Z} {d : Z ⟶ X ⊗ Y} {d' : Z' ⟶ X' ⊗ Y'} {t : Z ⟶ Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {b : p ⟶ q} {i' : q ⟶ y ⊙ᵣ Y} {j : y ⟶ x ⊙ᵣ X}
    (h : i ≫ x ⊴ᵣ d ≫ (αᵣ x X Y).hom = b ≫ i' ≫ j ⊵ᵣ Y)
    (ht : t ≫ d' = d ≫ (f ⊗ₘ g)) :
    (i ≫ x ⊴ᵣ t) ≫ x ⊴ᵣ d' ≫ (αᵣ x X' Y').hom =
      b ≫ (i' ≫ y ⊴ᵣ g) ≫ (j ≫ x ⊴ᵣ f) ⊵ᵣ Y' := by
  have h₁ : x ⊴ᵣ t ≫ x ⊴ᵣ d' = x ⊴ᵣ d ≫ x ⊴ᵣ (f ⊗ₘ g) := by
    rw [← rightAction_comp_right x t d', ht, rightAction_comp_right]
  have h₂ := rightAction_assoc_naturality x f g
  have h₃ := rightAction_exchange g (j ≫ x ⊴ᵣ f)
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, reassoc_of% h, h₃, rightAction_comp_left, Category.assoc]

/-- A right linear structure, transported along a monoidal isomorphism of the functor between
the acting categories. -/
private def rightLinearOverOfIso [MonoidalRightAction A M] [MonoidalRightAction B N]
    {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] {G : M ⥤ N} (l : RightLinearOver F G)
    (e : F ≅ F') (he : NatTrans.IsMonoidal e.hom) : RightLinearOver F' G where
  iso m X := l.iso m X ≪≫ rightActionIso (G.obj m) (e.app X)
  naturality_left {m n} g X := by
    have h := pasteSquare (l.naturality_left g X)
      (rightAction_exchange (e.hom.app X) (G.map g)).symm
    exact h
  naturality_right m {X Y} f := by
    have h' : G.obj m ⊴ᵣ F.map f ≫ G.obj m ⊴ᵣ e.hom.app Y =
        G.obj m ⊴ᵣ e.hom.app X ≫ G.obj m ⊴ᵣ F'.map f := by
      rw [← rightAction_comp_right, e.hom.naturality f, rightAction_comp_right]
    have h := pasteSquare (l.naturality_right m f) h'
    exact h
  associativity m X Y := by
    have h := ofIso_associativity (l.associativity m X Y) (isMonoidal_app_δ e.hom he X Y)
    exact h
  unitality m := by
    have h₁ : G.obj m ⊴ᵣ e.hom.app (𝟙_ A) ≫ G.obj m ⊴ᵣ η F' = G.obj m ⊴ᵣ η F := by
      rw [← rightAction_comp_right, isMonoidal_app_η e.hom he]
    have h : ((l.iso m (𝟙_ A)).hom ≫ G.obj m ⊴ᵣ e.hom.app (𝟙_ A)) ≫
        G.obj m ⊴ᵣ η F' ≫ (ρᵣ[B] (G.obj m)).hom = G.map (ρᵣ[A] m).hom := by
      rw [Category.assoc, reassoc_of% h₁]
      exact l.unitality m
    exact h

/-- The compatibility of a left and a right comparison, transported along a morphism between
objects acting on the right. -/
private theorem ofIso_bilinearity [MonoidalLeftAction A N] [MonoidalRightAction B N] (X : A)
    {x y p q s : N} {Z Z' : B} (t : Z ⟶ Z') {g : p ⟶ q} {a : q ⟶ X ⊙ₗ s} {b : s ⟶ x ⊙ᵣ Z}
    {b' : p ⟶ y ⊙ᵣ Z} {a' : y ⟶ X ⊙ₗ x} {c : (X ⊙ₗ x) ⊙ᵣ Z ⟶ X ⊙ₗ (x ⊙ᵣ Z)}
    {c' : (X ⊙ₗ x) ⊙ᵣ Z' ⟶ X ⊙ₗ (x ⊙ᵣ Z')}
    (h : b' ≫ a' ⊵ᵣ Z ≫ c = g ≫ a ≫ X ⊴ₗ b)
    (hc : (X ⊙ₗ x) ⊴ᵣ t ≫ c' = c ≫ X ⊴ₗ (x ⊴ᵣ t)) :
    g ≫ a ≫ X ⊴ₗ (b ≫ x ⊴ᵣ t) = (b' ≫ y ⊴ᵣ t) ≫ a' ⊵ᵣ Z' ≫ c' := by
  have h₁ := rightAction_exchange t a'
  rw [leftAction_comp_right, Category.assoc, reassoc_of% h₁, hc, reassoc_of% h]

end Composition

/-- The functor `a ↦ (a, 𝟙)` is monoidal. -/
@[reducible]
private def mirrorUnitSectionMonoidal (A B : Type*) [Category A] [MonoidalCategory A]
    [Category B] [MonoidalCategory B] : (Prod.sectL A (𝟙_ B)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (A × B))
      μIso := fun X Y => (Iso.refl (X ⊗ Y)).prod (λ_ (𝟙_ B))
      μIso_hom_natural_left := by
        intro X Y f Z
        refine Prod.ext ?_ ?_
        · change f ▷ Z ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ Z
          simp
        · change 𝟙 (𝟙_ B) ▷ 𝟙_ B ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ 𝟙 (𝟙_ B)
          monoidal
      μIso_hom_natural_right := by
        intro X Y Z f
        refine Prod.ext ?_ ?_
        · change Z ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ Z ◁ f
          simp
        · change 𝟙_ B ◁ 𝟙 (𝟙_ B) ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ 𝟙 (𝟙_ B)
          monoidal
      associativity := by
        intro X Y Z
        refine Prod.ext ?_ ?_
        · change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
            (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
          simp
        · change (λ_ (𝟙_ B)).hom ▷ 𝟙_ B ≫ (λ_ (𝟙_ B)).hom ≫ 𝟙 (𝟙_ B) =
            (α_ (𝟙_ B) (𝟙_ B) (𝟙_ B)).hom ≫ 𝟙_ B ◁ (λ_ (𝟙_ B)).hom ≫ (λ_ (𝟙_ B)).hom
          monoidal
      left_unitality := by
        intro X
        refine Prod.ext ?_ ?_
        · change (λ_ X).hom = 𝟙 (𝟙_ A) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
          simp
        · change (λ_ (𝟙_ B)).hom = 𝟙 (𝟙_ B) ▷ 𝟙_ B ≫ (λ_ (𝟙_ B)).hom ≫ 𝟙 (𝟙_ B)
          monoidal
      right_unitality := by
        intro X
        refine Prod.ext ?_ ?_
        · change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ A) ≫ 𝟙 _ ≫ (ρ_ X).hom
          simp
        · change (ρ_ (𝟙_ B)).hom = 𝟙_ B ◁ 𝟙 (𝟙_ B) ≫ (λ_ (𝟙_ B)).hom ≫ 𝟙 (𝟙_ B)
          monoidal }

variable {k : Type w} [Field k] {C E W : FinTensorCat.{w, w, w + 1} k}
  {P : Product C C.mop E} {T : Product C.mop E W} {U : Product C.mop (vect k) C.mop}
  {J : FinBimodCat k W C.mop}

/-- The middle associativity isomorphism of a bimodule category is compatible with the unit
isomorphism of the right action. -/
private theorem middleAssocIso_hom_rightUnitIso {D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k E D) (X : E.carrier) (m : M.carrier) :
    (BimoduleCategory.middleAssocIso X m (𝟙_ D.carrier)).hom ≫ X ⊴ₗ (ρᵣ[D.carrier] m).hom =
      (ρᵣ[D.carrier] (X ⊙ₗ m)).hom := by
  exact (inferInstance : BimoduleCategory E.carrier D.carrier M.carrier).6 X m

attribute [local instance] zigzagMirrorLeftAction zigzagMirrorOuterRightAction
  zigzagMirrorLeftBimodule

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory
  mirrorUnitSectionMonoidal

namespace Product

/-- The identity functor of `Cᵐᵒᵖ × C`, with values in the product of the underlying
categories of the identity bimodule category of `Cᵐᵒᵖ` and of the evaluation. -/
def toMirrorEvaluationProd (P : Product C C.mop E) :
    C.mop.carrier × C.carrier ⥤ (FinBimodCat.regular C.mop).carrier × P.evaluation.carrier :=
  𝟭 (C.mop.carrier × C.carrier)

/-- The left action of the second zigzag of `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` on `Cᵐᵒᵖ × C` is the
componentwise action of `Cᵐᵒᵖ × E` on `Cᵐᵒᵖ` and on the evaluation, through the functor
`(d₁, c, d₂) ↦ (d₁, c ⊠ d₂)`. -/
noncomputable def mirrorEvaluationLeftLinearOver (P : Product C C.mop E) :
    LeftLinearOver ((𝟭 C.mop.carrier).prod P.functor) P.toMirrorEvaluationProd where
  iso ξ j := (Iso.refl (ξ.1 ⊗ j.1)).prod (P.evaluationIso ξ.2 j.2).symm
  naturality_left {ξ ξ'} f j :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (comp_inv_eq_inv_comp (P.evaluationIso ξ.2 j.2) (P.evaluationIso ξ'.2 j.2)
        (P.evaluationIso_naturality_left f.2 j.2))
  naturality_right ξ {j j'} g :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (comp_inv_eq_inv_comp (P.evaluationIso ξ.2 j.2) (P.evaluationIso ξ.2 j'.2)
        (P.evaluationIso_naturality_right ξ.2 g.2))
  associativity ξ ξ' j := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.1 ≫ (α_ ξ.1 ξ'.1 j.1).hom =
        (α_ ξ.1 ξ'.1 j.1).hom ≫ 𝟙 _ ≫ ξ.1 ◁ 𝟙 _
      simp
    · exact leftComparison_inv_associativity (μ P.functor ξ.2 ξ'.2) (δ P.functor ξ.2 ξ'.2)
        (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (P.evaluationIso_associativity ξ.2 ξ'.2 j.2).symm
  unitality j := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.1 ≫ (λ_ j.1).hom = (λ_ j.1).hom
      simp
    · exact leftComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _
        (P.evaluationIso_unitality j.2).symm

/-- The outer right action of `Cᵐᵒᵖ` on `Cᵐᵒᵖ × C` is the componentwise action of
`Cᵐᵒᵖ × Vect` on `Cᵐᵒᵖ` and on the evaluation, through the functor `d ↦ (d, k)`. -/
noncomputable def mirrorEvaluationRightLinearOver (P : Product C C.mop E) :
    RightLinearOver (Prod.sectL C.mop.carrier (𝟙_ (vect k).carrier))
      P.toMirrorEvaluationProd where
  iso j d := (Iso.refl (j.1 ⊗ d)).prod
    (ρᵣ[(vect k).carrier] (P.toMirrorEvaluationProd.obj j).2).symm
  naturality_left {j j'} g d :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (MonoidalRightAction.actionUnitIso_inv_naturality (C := (vect k).carrier)
        (D := P.evaluation.carrier) g.2).symm
  naturality_right j {d d'} f := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (ρᵣ[(vect k).carrier] (P.toMirrorEvaluationProd.obj j).2).inv =
      (ρᵣ[(vect k).carrier] (P.toMirrorEvaluationProd.obj j).2).inv ≫
        (P.toMirrorEvaluationProd.obj j).2 ⊴ᵣ 𝟙 (𝟙_ (vect k).carrier)
    simp
  associativity j d d' := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ j.1 ◁ 𝟙 _ ≫ (α_ j.1 d d').inv = (α_ j.1 d d').inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d'
      simp
    · exact rightUnitIso_inv_associativity (A := (vect k).carrier)
        (P.toMirrorEvaluationProd.obj j).2
  unitality j := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ j.1 ◁ 𝟙 _ ≫ (ρ_ j.1).hom = (ρ_ j.1).hom
      simp
    · change (ρᵣ[(vect k).carrier] (P.toMirrorEvaluationProd.obj j).2).inv ≫
        (P.toMirrorEvaluationProd.obj j).2 ⊴ᵣ 𝟙 (𝟙_ (vect k).carrier) ≫
          (ρᵣ[(vect k).carrier] (P.toMirrorEvaluationProd.obj j).2).hom = 𝟙 _
      simp

/-- The two linear structures of the identity functor of `Cᵐᵒᵖ × C` are compatible. -/
theorem isBilinearOver_mirrorEvaluation (P : Product C C.mop E) :
    IsBilinearOver P.mirrorEvaluationLeftLinearOver P.mirrorEvaluationRightLinearOver := by
  intro ξ j d
  refine Prod.ext ?_ ?_
  · change (α_ ξ.1 j.1 d).hom ≫ 𝟙 _ ≫ ξ.1 ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ d ≫ (α_ ξ.1 j.1 d).hom
    simp
  · refine leftComparison_inv_rightUnitIso (B := (vect k).carrier) (P.functor.obj ξ.2)
      (P.evaluationIso ξ.2 j.2) _ ?_
    exact middleAssocIso_hom_rightUnitIso P.evaluation (P.functor.obj ξ.2)
      (P.toMirrorEvaluationProd.obj j).2

end Product

/-- The generators `z ⊠ u` of `id ⊠ ev` commute with the left action of the second zigzag of
`Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` through the generators `d₁ ⊠ (c ⊠ d₂)` of the triple product, and with
the right action of `Cᵐᵒᵖ`; the two structures are compatible. -/
theorem exists_linearOver_zigzagMirrorTarget (hU : U.IsRightUnit)
    (eJ : FinBimodCat.ExternalProduct (FinBimodCat.regular C.mop) P.evaluation T U J) :
    ∃ (l : LeftLinearOver (P.zigzagMirrorGenerators T) (zigzagMirrorTarget eJ))
      (ro : RightLinearOver (𝟭 C.mop.carrier) (zigzagMirrorTarget eJ)),
      IsBilinearOver l ro := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  let eψ : Prod.sectL C.mop.carrier (𝟙_ (vect k).carrier) ⋙ U.functor ≅ 𝟭 C.mop.carrier :=
    NatIso.ofComponents ψ (fun f => hψ₁ f)
  have heψ : NatTrans.IsMonoidal eψ.hom :=
    { unit := by
        have h : ε (Prod.sectL C.mop.carrier (𝟙_ (vect k).carrier) ⋙ U.functor) =
            ε U.functor :=
          (congrArg (ε U.functor ≫ ·) (U.functor.map_id _)).trans (Category.comp_id _)
        exact (congrArg (· ≫ (ψ (𝟙_ C.mop.carrier)).hom) h).trans hψ₃
      tensor := fun c c' =>
        ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm }
  let l := leftLinearOverComp P.mirrorEvaluationLeftLinearOver eJ.leftLinearOver
  let r := rightLinearOverComp P.mirrorEvaluationRightLinearOver eJ.rightLinearOver
  let ro := rightLinearOverOfIso r eψ heψ
  have key : ∀ (X : W.carrier) (x : J.carrier) {Z Z' : C.mop.carrier} (t : Z ⟶ Z'),
      (X ⊙ₗ x) ⊴ᵣ t ≫ (BimoduleCategory.middleAssocIso X x Z').hom =
        (BimoduleCategory.middleAssocIso X x Z).hom ≫ X ⊴ₗ (x ⊴ᵣ t) := by
    intro X x Z Z' t
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 X) (𝟙 x) t
  refine ⟨l, ro, ?_⟩
  intro ξ j d
  have h := pasteAssociativity (Eq.symm (P.isBilinearOver_mirrorEvaluation ξ j d))
    (Eq.symm (eJ.isBilinearOver (((𝟭 C.mop.carrier).prod P.functor).obj ξ)
      (P.toMirrorEvaluationProd.obj j)
      ((Prod.sectL C.mop.carrier (𝟙_ (vect k).carrier)).obj d)))
    (eJ.rightLinearOver.naturality_left (P.mirrorEvaluationLeftLinearOver.iso ξ j).hom
      ((Prod.sectL C.mop.carrier (𝟙_ (vect k).carrier)).obj d))
    (eJ.leftLinearOver.naturality_right (((𝟭 C.mop.carrier).prod P.functor).obj ξ)
      (P.mirrorEvaluationRightLinearOver.iso j d).hom)
    (rightAction_comp_left _ _ _) (leftAction_comp_right _ _ _)
  refine ofIso_bilinearity _ (eψ.hom.app d) h ?_
  exact key _ _ (eψ.hom.app d)

end FinTensorCat

end TensorCat
