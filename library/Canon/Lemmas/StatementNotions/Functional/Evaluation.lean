/-
Values of products of 1-cells to a pseudomonoid in a category with its product.
-/
import Canon.Lemmas.DelignePseudomonoid.ObjectNaturality
import Canon.Lemmas.StatementNotions.Functional.Products

/-!
# Products of values

Let `Z` be a symmetric monoidal homomorphism to linear categories, `P` a balanced pseudomonoid of
its source and `A` a braided monoidal category with an equivalence to `Z P` that carries the
structure of `A` to that of the image of `P`.  If the values of two 1-cells to `P` are objects of
`A`, the value of their product is the tensor product of these objects, and the 2-cells of products
act by the structure of `A`.

## Main definitions

* `StatementNotions.Functional.Model`: a category with an equivalence to the image of `P`.
* `StatementNotions.Functional.Model.mulIso`: the value of a product.

## Main results

* `StatementNotions.Functional.Model.cell_assoc`, `cell_braid`, `cell_within`, `cell_mul`: the action
  of the 2-cells of products.
-/

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) (P : BalancedPseudomonoid B)
  (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The generator of the value of the unit object. -/
abbrev generator : (linear Z).obj B.monoidal.tensorUnit.unit :=
  let ι : V.monoidal.tensorUnit.unit ⟶ (linear Z).obj B.monoidal.tensorUnit.unit := Z.ι.hom
  ι.functor.obj V.unitObj

/-- A braided monoidal category with a functor to the image of a pseudomonoid that carries its
structure to that of the image. -/
structure Model where
  /-- The functor. -/
  functor : A ⥤ (linear Z).obj P.carrier
  /-- The comparison of the products. -/
  tensor (X Y : A) : functor.obj (X ⊗ Y) ≅
    (image (linear Z) P.mul).functor.obj (ext Z (functor.obj X) (functor.obj Y))
  /-- The comparison of the units. -/
  unit : functor.obj (𝟙_ A) ≅ point (linear Z) (generator Z) P.one
  natural {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') : functor.map (f ⊗ₘ g) ≫ (tensor X' Y').hom =
    (tensor X Y).hom ≫ (image (linear Z) P.mul).functor.map
      (extHom Z (functor.map f) (functor.map g))
  assoc (X Y W : A) : functor.map (α_ X Y W).hom ≫ (tensor X (Y ⊗ W)).hom ≫
      (image (linear Z) P.mul).functor.map (extHom Z (𝟙 _) (tensor Y W).hom) =
    (tensor (X ⊗ Y) W).hom ≫ (image (linear Z) P.mul).functor.map
      (extHom Z (tensor X Y).hom (𝟙 _)) ≫ mulAssoc Z P _ _ _
  braid (X Y : A) : functor.map (β_ X Y).hom ≫ (tensor Y X).hom =
    (tensor X Y).hom ≫ mulBraid Z P _ _

theorem mulAssoc_naturality {x x' y y' z z' : (linear Z).obj P.carrier} (f : x ⟶ x') (g : y ⟶ y')
    (h : z ⟶ z') : (image (linear Z) P.mul).functor.map
        (extHom Z ((image (linear Z) P.mul).functor.map (extHom Z f g)) h) ≫ mulAssoc Z P x' y' z' =
      mulAssoc Z P x y z ≫ (image (linear Z) P.mul).functor.map
        (extHom Z f ((image (linear Z) P.mul).functor.map (extHom Z g h))) := by
  have h₁ := V.assocObj_natural (A := V.imageObj Z P.carrier) (Z.mapMul P.toPseudomonoid)
    (Z.mapAssoc P.toPseudomonoid) f g h
  rw [assocObj_eq, assocObj_eq] at h₁
  exact h₁

theorem mulBraid_naturality {x x' y y' : (linear Z).obj P.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    (image (linear Z) P.mul).functor.map (extHom Z f g) ≫ mulBraid Z P x' y' =
      mulBraid Z P x y ≫ (image (linear Z) P.mul).functor.map (extHom Z g f) := by
  have h₁ := V.braidObj_natural (A := V.imageObj Z P.carrier) (Z.mapMul P.toPseudomonoid)
    (Z.mapBraid P.braid) f g
  rw [braidObj_eq, braidObj_eq] at h₁
  exact h₁

variable {A}

theorem exists_model [Preadditive A] [Linear k A] {E : A ≌ V.imageObj Z P.carrier}
    (hE : V.IsBraidedEquivalenceOfImage Z P E) : ∃ M : Model Z P A, M.functor = E.functor := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := hE
  refine ⟨⟨E.functor, τ, ε, hnat, fun X Y W => ?_, fun X Y => ?_⟩, rfl⟩
  · have h := hassoc X Y W
    rw [assocObj_eq] at h
    exact h
  · have h := hbraid X Y
    rw [braidObj_eq] at h
    exact h

namespace Model

variable {Z P} (M : Model Z P A) {a b c a' : B.carrier} {h : a ⟶ P.carrier} {l : b ⟶ P.carrier}
  {r : c ⟶ P.carrier} {x : (linear Z).obj a} {y : (linear Z).obj b} {z : (linear Z).obj c}
  {X Y W : A}

/-- The value of a product of 1-cells at an exterior product. -/
def mulIso (i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X)
    (j : (image (linear Z) l).functor.obj y ≅ M.functor.obj Y) :
    (image (linear Z) (prod P h l)).functor.obj (ext Z x y) ≅ M.functor.obj (X ⊗ Y) :=
  prodValue Z P h l x y ≪≫ (image (linear Z) P.mul).functor.mapIso
    ((tensorFunctor Z _ _).functor.mapIso (V.pureIso i j)) ≪≫ (M.tensor X Y).symm

theorem mulIso_hom (i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X)
    (j : (image (linear Z) l).functor.obj y ≅ M.functor.obj Y) : (M.mulIso i j).hom =
      (prodValue Z P h l x y).hom ≫ (image (linear Z) P.mul).functor.map (extHom Z i.hom j.hom) ≫
        (M.tensor X Y).inv :=
  rfl

theorem cell_braid (i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X)
    (j : (image (linear Z) l).functor.obj y ≅ M.functor.obj Y) :
    cell (linear Z) (ext Z x y) (prodBraid P h l) ≫
        (pointComp (linear Z) (ext Z x y) (B.symmetric.braiding.bApp a b) (prod P l h)).hom ≫
          (image (linear Z) (prod P l h)).functor.map (extBraid Z x y).hom ≫ (M.mulIso j i).hom =
      (M.mulIso i j).hom ≫ M.functor.map (β_ X Y).hom := by
  have h₁ := cell_prodBraid Z P h l x y
  have h₂ := mulBraid_naturality Z P i.hom j.hom
  have h₃ : mulBraid Z P _ _ ≫ (M.tensor Y X).inv =
      (M.tensor X Y).inv ≫ M.functor.map (β_ X Y).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, M.braid, Iso.inv_hom_id_assoc]
  rw [mulIso_hom, mulIso_hom, reassoc_of% h₁, ← reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

theorem cell_assoc (i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X)
    (j : (image (linear Z) l).functor.obj y ≅ M.functor.obj Y)
    (k : (image (linear Z) r).functor.obj z ≅ M.functor.obj W) :
    cell (linear Z) (ext Z (ext Z x y) z) (prodAssoc P h l r) ≫
        (pointComp (linear Z) (ext Z (ext Z x y) z) (B.monoidal.assocApp a b c)
          (prod P h (prod P l r))).hom ≫
          (image (linear Z) (prod P h (prod P l r))).functor.map (extAssoc Z x y z).hom ≫
            (M.mulIso i (M.mulIso j k)).hom =
      (M.mulIso (M.mulIso i j) k).hom ≫ M.functor.map (α_ X Y W).hom := by
  have h₁ := cell_prodAssoc Z P h l r x y z
  have h₂ := mulAssoc_naturality Z P i.hom j.hom k.hom
  have h₃ : mulAssoc Z P _ _ _ ≫ (image (linear Z) P.mul).functor.map
      (extHom Z (𝟙 _) (M.tensor Y W).inv) ≫ (M.tensor X (Y ⊗ W)).inv =
    (image (linear Z) P.mul).functor.map (extHom Z (M.tensor X Y).inv (𝟙 _)) ≫
      (M.tensor (X ⊗ Y) W).inv ≫ M.functor.map (α_ X Y W).hom := by
    let e₁ := M.tensor X (Y ⊗ W) ≪≫ (image (linear Z) P.mul).functor.mapIso
      ((tensorFunctor Z _ _).functor.mapIso (V.pureIso (Iso.refl _) (M.tensor Y W)))
    let e₂ := M.tensor (X ⊗ Y) W ≪≫ (image (linear Z) P.mul).functor.mapIso
      ((tensorFunctor Z _ _).functor.mapIso (V.pureIso (M.tensor X Y) (Iso.refl _)))
    have h₄ : M.functor.map (α_ X Y W).hom ≫ e₁.hom = e₂.hom ≫ mulAssoc Z P _ _ _ :=
      (M.assoc X Y W).trans (Category.assoc _ _ _).symm
    have h₅ : mulAssoc Z P _ _ _ ≫ e₁.inv = e₂.inv ≫ M.functor.map (α_ X Y W).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, h₄, Iso.inv_hom_id_assoc]
    exact h₅.trans (Category.assoc _ _ _)
  have h₄ := extHom_comp Z (𝟙 _) i.hom (prodValue Z P l r y z).hom
    ((image (linear Z) P.mul).functor.map (extHom Z j.hom k.hom) ≫ (M.tensor Y W).inv)
  rw [Category.id_comp] at h₄
  have h₅ := extHom_comp Z ((prodValue Z P h l x y).hom) ((image (linear Z) P.mul).functor.map
    (extHom Z i.hom j.hom) ≫ (M.tensor X Y).inv) (𝟙 _) k.hom
  have h₆ := extHom_comp Z i.hom (𝟙 _) ((image (linear Z) P.mul).functor.map
    (extHom Z j.hom k.hom)) (M.tensor Y W).inv
  have h₇ := extHom_comp Z ((image (linear Z) P.mul).functor.map
    (extHom Z i.hom j.hom)) (M.tensor X Y).inv k.hom (𝟙 _)
  rw [Category.id_comp] at h₅
  rw [Category.comp_id] at h₆ h₇
  rw [mulIso_hom M i (M.mulIso j k), mulIso_hom M j k, h₄, h₆, mulIso_hom M (M.mulIso i j) k,
    mulIso_hom M i j, h₅, h₇]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, ← reassoc_of% h₂, h₃]

theorem map_tensor_inv {h' : a' ⟶ P.carrier} {x' : (linear Z).obj a'} {X' : A}
    {i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X}
    {i' : (image (linear Z) h').functor.obj x' ≅ M.functor.obj X'}
    (k : (image (linear Z) r).functor.obj z ≅ M.functor.obj W)
    {ψ : (image (linear Z) h).functor.obj x ⟶ (image (linear Z) h').functor.obj x'} {f : X ⟶ X'}
    (hψ : ψ ≫ i'.hom = i.hom ≫ M.functor.map f) :
    (image (linear Z) P.mul).functor.map (extHom Z ψ (𝟙 _)) ≫
        (image (linear Z) P.mul).functor.map (extHom Z i'.hom k.hom) ≫ (M.tensor X' W).inv =
      (image (linear Z) P.mul).functor.map (extHom Z i.hom k.hom) ≫ (M.tensor X W).inv ≫
        M.functor.map (f ▷ W) := by
  have h₁ : (M.tensor X W).inv ≫ M.functor.map (f ▷ W) = (image (linear Z) P.mul).functor.map
      (extHom Z (M.functor.map f) (𝟙 _)) ≫ (M.tensor X' W).inv := by
    have h₂ := M.natural f (𝟙 W)
    rw [M.functor.map_id, tensorHom_id] at h₂
    rw [Iso.inv_comp_eq, ← reassoc_of% h₂, Iso.hom_inv_id, Category.comp_id]
  rw [h₁, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← extHom_comp, ← extHom_comp, hψ,
    Category.id_comp, Category.comp_id]

theorem cell_within {s : a ⟶ a'} {h' : a' ⟶ P.carrier} (γ : h ⟶ s ≫ h') {x' : (linear Z).obj a'}
    (κ : (image (linear Z) s).functor.obj x ⟶ x') {X' : A}
    {i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X}
    {i' : (image (linear Z) h').functor.obj x' ≅ M.functor.obj X'}
    (k : (image (linear Z) r).functor.obj z ≅ M.functor.obj W) {f : X ⟶ X'}
    (hγ : cell (linear Z) x γ ≫ (pointComp (linear Z) x s h').hom ≫
      (image (linear Z) h').functor.map κ ≫ i'.hom = i.hom ≫ M.functor.map f) :
    cell (linear Z) (ext Z x z) (prodWithin P γ r) ≫
        (pointComp (linear Z) (ext Z x z) (B.monoidal.tensorHom s (𝟙 c)) (prod P h' r)).hom ≫
          (image (linear Z) (prod P h' r)).functor.map
              ((extMap Z s (𝟙 c) x z).hom ≫ extHom Z κ (unitIso Z z).hom) ≫ (M.mulIso i' k).hom =
      (M.mulIso i k).hom ≫ M.functor.map (f ▷ W) := by
  have h₁ := cell_prodWithin Z P γ r κ z
  rw [mulIso_hom, reassoc_of% h₁, M.map_tensor_inv k (by simpa using hγ), mulIso_hom,
    Category.assoc, Category.assoc]

theorem cell_mul {h' : a ⟶ P.carrier} (δ : h ⟶ h') {X' : A}
    {i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X}
    {i' : (image (linear Z) h').functor.obj x ≅ M.functor.obj X'}
    (k : (image (linear Z) r).functor.obj z ≅ M.functor.obj W) {f : X ⟶ X'}
    (hδ : cell (linear Z) x δ ≫ i'.hom = i.hom ≫ M.functor.map f) :
    cell (linear Z) (ext Z x z) (prodCell P δ r) ≫ (M.mulIso i' k).hom =
      (M.mulIso i k).hom ≫ M.functor.map (f ▷ W) := by
  have h₁ := cell_prodCell Z P δ r x z
  rw [mulIso_hom, reassoc_of% h₁, M.map_tensor_inv k hδ, mulIso_hom, Category.assoc,
    Category.assoc]

theorem map_mul {x' : (linear Z).obj a} (g : x ⟶ x') {X' : A}
    {i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X}
    {i' : (image (linear Z) h).functor.obj x' ≅ M.functor.obj X'}
    (k : (image (linear Z) r).functor.obj z ≅ M.functor.obj W) {f : X ⟶ X'}
    (hg : (image (linear Z) h).functor.map g ≫ i'.hom = i.hom ≫ M.functor.map f) :
    (image (linear Z) (prod P h r)).functor.map (extHom Z g (𝟙 z)) ≫ (M.mulIso i' k).hom =
      (M.mulIso i k).hom ≫ M.functor.map (f ▷ W) := by
  have h₁ := map_prodValue Z P h r g (𝟙 z)
  rw [CategoryTheory.Functor.map_id (image (linear Z) r).functor] at h₁
  rw [mulIso_hom, reassoc_of% h₁, M.map_tensor_inv k hg, mulIso_hom, Category.assoc,
    Category.assoc]

end Model

end StatementNotions.Functional
