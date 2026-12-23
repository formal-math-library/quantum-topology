import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts

/-!
# Products of values on triples

Let spaces of pairs, triples and quadruples have pairs and triples as faces, and let monoidal
categories over them have pullbacks. For the values of a functor on pairs one may multiply a value
on the first pair of a triple with one on the last pair; the product is a value on the outer pair.

## Main definitions

* `MainEquivalence.FacedSpaces`: the spaces.
* `MainEquivalence.FacedSpaces.Hom`: maps between them.
* `MainEquivalence.FacedSpaces.HasAssociativeProducts`: products of three values.
* `MainEquivalence.FacedSpaces.Product`: natural and associative products.
* `MainEquivalence.FacedSpaces.Product.IsUniversal`,
  `MainEquivalence.FacedSpaces.Product.SeparatesTriples`: their maps to other values.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory SatakeTheory

namespace MainEquivalence

/-- Spaces of pairs, triples and quadruples, with the pairs in triples, and the pairs and triples in
quadruples. -/
structure FacedSpaces (ℬ : Type u₁) [Category.{v₁} ℬ] where
  /-- The pairs. -/
  pairs : ℬ
  /-- The triples. -/
  triples : ℬ
  /-- The quadruples. -/
  quadruples : ℬ
  /-- The pairs in a triple. -/
  pair (i j : Fin 3) : triples ⟶ pairs
  /-- The pairs in a quadruple. -/
  edge (i j : Fin 4) : quadruples ⟶ pairs
  /-- The triples in a quadruple. -/
  triple (a b c : Fin 4) : quadruples ⟶ triples
  triple_pair₀₁ (a b c : Fin 4) : triple a b c ≫ pair 0 1 = edge a b
  triple_pair₁₂ (a b c : Fin 4) : triple a b c ≫ pair 1 2 = edge b c
  triple_pair₀₂ (a b c : Fin 4) : triple a b c ≫ pair 0 2 = edge a c

namespace FacedSpaces

variable {ℬ : Type u₁} [Category.{v₁} ℬ]

/-- Maps of spaces of pairs, triples and quadruples that respect the pairs and the triples. -/
structure Hom (S' S : FacedSpaces ℬ) where
  /-- The map of pairs. -/
  pairs : S'.pairs ⟶ S.pairs
  /-- The map of triples. -/
  triples : S'.triples ⟶ S.triples
  /-- The map of quadruples. -/
  quadruples : S'.quadruples ⟶ S.quadruples
  pair_comp (i j : Fin 3) : S'.pair i j ≫ pairs = triples ≫ S.pair i j
  triple_comp (a b c : Fin 4) : S'.triple a b c ≫ triples = quadruples ≫ S.triple a b c

variable {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (S : FacedSpaces ℬ)

variable (pull) in
/-- The maps from the product of values on the first and the last pair of a triple to a value on the
outer pair. -/
abbrev Mul (A B D : 𝒞 S.pairs) :=
  (pull (S.pair 0 1)).obj A ⊗ (pull (S.pair 1 2)).obj B ⟶ (pull (S.pair 0 2)).obj D

variable (κ : PullbackComp pull)

/-- A product on a triple in a quadruple. -/
noncomputable def mulOn (a b c : Fin 4) {A B D : 𝒞 S.pairs} (m : S.Mul pull A B D) :
    (pull (S.edge a b)).obj A ⊗ (pull (S.edge b c)).obj B ⟶ (pull (S.edge a c)).obj D :=
  κ.pullMul (S.triple_pair₀₁ a b c) (S.triple_pair₁₂ a b c) (S.triple_pair₀₂ a b c) m

variable {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] (U : C ⥤ 𝒞 S.pairs)

/-- Three values have associative products, the last two of which are universal. -/
def HasAssociativeProducts (V W Z : C) : Prop :=
  ∃ (m₁ : S.Mul pull (U.obj V) (U.obj W) (U.obj (V ⊗ W)))
    (m₂ : S.Mul pull (U.obj (V ⊗ W)) (U.obj Z) (U.obj (V ⊗ W ⊗ Z)))
    (m₃ : S.Mul pull (U.obj W) (U.obj Z) (U.obj (W ⊗ Z)))
    (m₄ : S.Mul pull (U.obj V) (U.obj (W ⊗ Z)) (U.obj (V ⊗ W ⊗ Z))),
    (pull (S.pair 0 2)).IsUniversalArrowTo m₃ ∧ (pull (S.pair 0 2)).IsUniversalArrowTo m₄ ∧
      S.mulOn κ 0 1 2 m₁ ▷ _ ≫ S.mulOn κ 0 2 3 m₂ =
        (α_ _ _ _).hom ≫ _ ◁ S.mulOn κ 1 2 3 m₃ ≫ S.mulOn κ 0 1 3 m₄

/-- **Natural and associative products** of the values of a functor on pairs. -/
structure Product where
  /-- The products. -/
  mul (V W : C) : S.Mul pull (U.obj V) (U.obj W) (U.obj (V ⊗ W))
  naturality {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    ((pull _).map (U.map f) ⊗ₘ (pull _).map (U.map g)) ≫ mul V' W' =
      mul V W ≫ (pull _).map (U.map (f ⊗ₘ g))
  assoc (V W Z : C) :
    S.mulOn κ 0 1 2 (mul V W) ▷ _ ≫ S.mulOn κ 0 2 3 (mul (V ⊗ W) Z) ≫
        (pull _).map (U.map (α_ V W Z).hom) =
      (α_ _ _ _).hom ≫ _ ◁ S.mulOn κ 1 2 3 (mul W Z) ≫ S.mulOn κ 0 1 3 (mul V (W ⊗ Z))

namespace Product

variable {S κ U} (μ : S.Product κ U)

/-- Each product is a universal arrow to values on the outer pair. -/
def IsUniversal : Prop :=
  ∀ V W, (pull (S.pair 0 2)).IsUniversalArrowTo (μ.mul V W)

/-- Products of three values keep the maps out of them apart. -/
def SeparatesTriples : Prop :=
  ∀ ⦃V W Z O : C⦄ (f g : (V ⊗ W) ⊗ Z ⟶ O),
    S.mulOn κ 0 1 2 (μ.mul V W) ▷ _ ≫ S.mulOn κ 0 2 3 (μ.mul (V ⊗ W) Z) ≫
        (pull _).map (U.map f) =
      S.mulOn κ 0 1 2 (μ.mul V W) ▷ _ ≫ S.mulOn κ 0 2 3 (μ.mul (V ⊗ W) Z) ≫
        (pull _).map (U.map g) → f = g

end Product

end FacedSpaces

end MainEquivalence
