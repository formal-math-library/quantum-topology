/-
Products of 1-cells to a pseudomonoid and their values under a homomorphism.
-/
import Canon.Lemmas.StatementNotions.Functional.ExteriorMultiplication

/-!
# Products of 1-cells to a pseudomonoid

Let `Z` be a symmetric monoidal homomorphism to linear categories and `P` a balanced pseudomonoid
of its source.  Two 1-cells to the carrier of `P` have a product, and its value at an exterior
product is the product of the values.  The 2-cells that change the brackets, exchange the factors
or change the first factor of a product of 1-cells act on values by the associator, the braiding
and the product of the image of `P`.

## Main definitions

* `StatementNotions.Functional.prod`, `prodValue`: the product of 1-cells and its value.
* `StatementNotions.Functional.mulAssoc`, `mulBraid`: associator and braiding of the image of `P`.
* `StatementNotions.Functional.prodAssoc`, `prodBraid`, `prodWithin`, `prodCell`: the 2-cells.

## Main results

* `StatementNotions.Functional.cell_prodAssoc`, `cell_prodBraid`, `cell_prodWithin`, `cell_prodCell`:
  their values.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

section Cells

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type w} [Field k]
  (F : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {o a b c : B} (p : F.obj o)

theorem cell_associator_hom (f : o ⟶ a) (h : a ⟶ b) (r : b ⟶ c) :
    cell F p (α_ f h r).hom = (pointComp F p (f ≫ h) r).hom ≫
      (image F r).functor.map (pointComp F p f h).hom ≫ (pointComp F (point F p f) h r).inv ≫
        (pointComp F p f (h ≫ r)).inv := by
  rw [← pointComp_associator_hom]
  simp [← Functor.map_comp_assoc]

theorem cell_associator_inv (f : o ⟶ a) (h : a ⟶ b) (r : b ⟶ c) :
    cell F p (α_ f h r).inv = (pointComp F p f (h ≫ r)).hom ≫
      (pointComp F (point F p f) h r).hom ≫ (image F r).functor.map (pointComp F p f h).inv ≫
        (pointComp F p (f ≫ h) r).inv := by
  rw [← cancel_mono ((pointComp F p (f ≫ h) r).hom ≫ (image F r).functor.map
    (pointComp F p f h).hom), pointComp_associator]
  simp [← Functor.map_comp]

@[reassoc]
theorem cell_hom_inv {f f' : o ⟶ a} (e : f ≅ f') : cell F p e.hom ≫ cell F p e.inv = 𝟙 _ := by
  rw [← cell_comp, e.hom_inv_id, cell_id]

@[reassoc]
theorem cell_inv_hom {f f' : o ⟶ a} (e : f ≅ f') : cell F p e.inv ≫ cell F p e.hom = 𝟙 _ := by
  rw [← cell_comp, e.inv_hom_id, cell_id]

/-- The comparison `1 ⟶ F 1` before a 1-cell. -/
theorem map_mapId_inv (r : o ⟶ a) : (image F r).functor.map (appIso (F.mapId o) p).inv =
    cell F p (λ_ r).inv ≫ (pointComp F p (𝟙 o) r).hom := by
  refine (congrArg (fun t : 𝟙 (F.obj o) ≫ image F r ⟶ image F (𝟙 o) ≫ image F r =>
    NatTrans.app t p) (F.whiskerRight_mapId_inv r)).trans ?_
  exact Category.id_comp _

theorem square_hom (x : F.obj o) {f : o ⟶ a} {g : a ⟶ c} {f' : o ⟶ b} {g' : b ⟶ c}
    (n : f ≫ g ≅ f' ≫ g') : (square F x n).hom =
      (pointComp F x f g).inv ≫ cell F x n.hom ≫ (pointComp F x f' g').hom :=
  rfl

@[reassoc]
theorem map_square {x y : F.obj o} (ψ : x ⟶ y) {f : o ⟶ a} {g : a ⟶ c} {f' : o ⟶ b} {g' : b ⟶ c}
    (n : f ≫ g ≅ f' ≫ g') :
    (image F g).functor.map ((image F f).functor.map ψ) ≫ (square F y n).hom =
      (square F x n).hom ≫ (image F g').functor.map ((image F f').functor.map ψ) :=
  NatTrans.naturality (F.mapSquare n).hom ψ

end Cells

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) (P : BalancedPseudomonoid B)
  {a b c a' b' c' : B.carrier}

/-- The product of two 1-cells to a pseudomonoid. -/
abbrev prod (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) : B.monoidal.tensorObj a b ⟶ P.carrier :=
  B.monoidal.tensorHom h l ≫ P.mul

/-- The value of a product of 1-cells at an exterior product. -/
def prodValue (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) (x : (linear Z).obj a)
    (y : (linear Z).obj b) : (image (linear Z) (prod P h l)).functor.obj (ext Z x y) ≅
      (image (linear Z) P.mul).functor.obj
        (ext Z ((image (linear Z) h).functor.obj x) ((image (linear Z) l).functor.obj y)) :=
  pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h l) P.mul ≪≫
    (image (linear Z) P.mul).functor.mapIso (extMap Z h l x y)

/-- The exchange of the factors of a product of 1-cells. -/
def prodBraid (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) :
    prod P h l ⟶ B.symmetric.braiding.bApp a b ≫ prod P l h :=
  B.monoidal.tensorHom h l ◁ P.braid.hom ≫ (α_ _ _ _).inv ≫
    (B.symmetric.braiding.bNat h l).hom ▷ P.mul ≫ (α_ _ _ _).hom

/-- The braiding of the product of the image of `P`. -/
def mulBraid (x y : (linear Z).obj P.carrier) :
    (image (linear Z) P.mul).functor.obj (ext Z x y) ⟶
      (image (linear Z) P.mul).functor.obj (ext Z y x) :=
  cell (linear Z) (ext Z x y) P.braid.hom ≫
    (pointComp (linear Z) (ext Z x y) (B.symmetric.braiding.bApp _ _) P.mul).hom ≫
      (image (linear Z) P.mul).functor.map (extBraid Z x y).hom

theorem cell_prodBraid (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) (x : (linear Z).obj a)
    (y : (linear Z).obj b) :
    cell (linear Z) (ext Z x y) (prodBraid P h l) ≫
        (pointComp (linear Z) (ext Z x y) (B.symmetric.braiding.bApp a b) (prod P l h)).hom ≫
          (image (linear Z) (prod P l h)).functor.map (extBraid Z x y).hom ≫
            (prodValue Z P l h y x).hom =
      (prodValue Z P h l x y).hom ≫ mulBraid Z P ((image (linear Z) h).functor.obj x)
        ((image (linear Z) l).functor.obj y) := by
  have h₁ := extBraid_naturality Z h l x y
  rw [square_hom, Category.assoc, Category.assoc] at h₁
  simp only [prodBraid, mulBraid, cell_comp, cell_whiskerLeft, cell_whiskerRight,
    cell_associator_hom, cell_associator_inv, prodValue, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc, map_pointComp_assoc, map_cell_assoc]
  simp only [← Functor.map_comp, h₁]

theorem extHom_comp {x x' x'' : (linear Z).obj a} {y y' y'' : (linear Z).obj b} (f : x ⟶ x')
    (f' : x' ⟶ x'') (g : y ⟶ y') (g' : y' ⟶ y'') :
    extHom Z (f ≫ f') (g ≫ g') = extHom Z f g ≫ extHom Z f' g' :=
  (congrArg (tensorFunctor Z a b).functor.map (V.box.pureHom_comp f f' g g')).trans
    (Functor.map_comp _ _ _)

theorem extHom_id (x : (linear Z).obj a) (y : (linear Z).obj b) :
    extHom Z (𝟙 x) (𝟙 y) = 𝟙 (ext Z x y) :=
  (congrArg (tensorFunctor Z a b).functor.map (V.box.pureHom_id x y)).trans
    (CategoryTheory.Functor.map_id _ _)

/-- A tensor product of a composite as a composite of tensor products. -/
def splitLeft (h : a ⟶ a') (m : a' ⟶ c) (r : b ⟶ b') : B.monoidal.tensorHom (h ≫ m) r ≅
    B.monoidal.tensorHom h r ≫ B.monoidal.tensorHom m (𝟙 b') :=
  B.monoidal.tensorHomIso (Iso.refl _) (ρ_ r).symm ≪≫
    (tensorator B.monoidal.tensor h m r (𝟙 _)).symm

theorem cell_splitLeft (h : a ⟶ a') (m : a' ⟶ c) (r : b ⟶ b') (x : (linear Z).obj a)
    (y : (linear Z).obj b) : cell (linear Z) (ext Z x y) (splitLeft h m r).hom ≫
        (pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h r)
          (B.monoidal.tensorHom m (𝟙 b'))).hom ≫
          (image (linear Z) (B.monoidal.tensorHom m (𝟙 b'))).functor.map (extMap Z h r x y).hom ≫
            (extLeft Z m ((image (linear Z) h).functor.obj x)
              ((image (linear Z) r).functor.obj y)).hom =
      (extMap Z (h ≫ m) r x y).hom ≫ extHom Z (pointComp (linear Z) x h m).hom (𝟙 _) := by
  have h₁ := extMap_comp Z h m r (𝟙 b') x y
  have h₂ : cell (linear Z) y (ρ_ r).inv ≫ (pointComp (linear Z) y r (𝟙 b')).hom ≫
      (unitIso Z ((image (linear Z) r).functor.obj y)).hom = 𝟙 _ := by
    rw [← Category.assoc, ← mapId_inv_app, Iso.inv_hom_id]
  have h₃ : cell (linear Z) (ext Z x y) (B.monoidal.tensorHomIso (Iso.refl (h ≫ m))
      (ρ_ r).symm).hom ≫ (extMap Z (h ≫ m) (r ≫ 𝟙 b') x y).hom = (extMap Z (h ≫ m) r x y).hom ≫
        extHom Z (𝟙 _) (cell (linear Z) y (ρ_ r).inv) := by
    refine (cell_extMap Z (𝟙 (h ≫ m)) (ρ_ r).inv x y).trans ?_
    rw [cell_id]
  have h₄ : (extLeft Z m ((image (linear Z) h).functor.obj x)
      ((image (linear Z) r).functor.obj y)).hom = (extMap Z m (𝟙 b') _ _).hom ≫
        extHom Z (𝟙 _) (unitIso Z ((image (linear Z) r).functor.obj y)).hom := rfl
  rw [splitLeft, Iso.trans_hom, Iso.symm_hom, cell_comp, h₄, Category.assoc, reassoc_of% h₁,
    cell_inv_hom_assoc, reassoc_of% h₃, ← extHom_comp, ← extHom_comp, h₂, Category.id_comp,
    Category.comp_id]

/-- A tensor product with a composite as a composite of tensor products. -/
def splitRight (h : a ⟶ a') (l : b ⟶ b') (m : b' ⟶ c) : B.monoidal.tensorHom h (l ≫ m) ≅
    B.monoidal.tensorHom h l ≫ B.monoidal.tensorHom (𝟙 a') m :=
  B.monoidal.tensorHomIso (ρ_ h).symm (Iso.refl _) ≪≫
    (tensorator B.monoidal.tensor h (𝟙 _) l m).symm

theorem cell_splitRight (h : a ⟶ a') (l : b ⟶ b') (m : b' ⟶ c) (x : (linear Z).obj a)
    (y : (linear Z).obj b) : cell (linear Z) (ext Z x y) (splitRight h l m).hom ≫
        (pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h l)
          (B.monoidal.tensorHom (𝟙 a') m)).hom ≫
          (image (linear Z) (B.monoidal.tensorHom (𝟙 a') m)).functor.map (extMap Z h l x y).hom ≫
            (extRight Z m ((image (linear Z) h).functor.obj x)
              ((image (linear Z) l).functor.obj y)).hom =
      (extMap Z h (l ≫ m) x y).hom ≫ extHom Z (𝟙 _) (pointComp (linear Z) y l m).hom := by
  have h₁ := extMap_comp Z h (𝟙 a') l m x y
  have h₂ : cell (linear Z) x (ρ_ h).inv ≫ (pointComp (linear Z) x h (𝟙 a')).hom ≫
      (unitIso Z ((image (linear Z) h).functor.obj x)).hom = 𝟙 _ := by
    rw [← Category.assoc, ← mapId_inv_app, Iso.inv_hom_id]
  have h₃ : cell (linear Z) (ext Z x y) (B.monoidal.tensorHomIso (ρ_ h).symm
      (Iso.refl (l ≫ m))).hom ≫ (extMap Z (h ≫ 𝟙 a') (l ≫ m) x y).hom =
        (extMap Z h (l ≫ m) x y).hom ≫ extHom Z (cell (linear Z) x (ρ_ h).inv) (𝟙 _) := by
    refine (cell_extMap Z (ρ_ h).inv (𝟙 (l ≫ m)) x y).trans ?_
    rw [cell_id]
  have h₄ : (extRight Z m ((image (linear Z) h).functor.obj x)
      ((image (linear Z) l).functor.obj y)).hom = (extMap Z (𝟙 a') m _ _).hom ≫
        extHom Z (unitIso Z ((image (linear Z) h).functor.obj x)).hom (𝟙 _) := rfl
  rw [splitRight, Iso.trans_hom, Iso.symm_hom, cell_comp, h₄, Category.assoc, reassoc_of% h₁,
    cell_inv_hom_assoc, reassoc_of% h₃, ← extHom_comp, ← extHom_comp, h₂, Category.id_comp,
    Category.comp_id]

theorem map_extLeft (h : a ⟶ c) {x x' : (linear Z).obj a} {y y' : (linear Z).obj b}
    (f : x ⟶ x') (g : y ⟶ y') :
    (image (linear Z) (B.monoidal.tensorHom h (𝟙 b))).functor.map (extHom Z f g) ≫
        (extLeft Z h x' y').hom =
      (extLeft Z h x y).hom ≫ extHom Z ((image (linear Z) h).functor.map f) g := by
  have h₁ (x : (linear Z).obj a) (y : (linear Z).obj b) : (extLeft Z h x y).hom =
      (extMap Z h (𝟙 b) x y).hom ≫ extHom Z (𝟙 _) (unitIso Z y).hom := rfl
  have h₂ : (image (linear Z) (𝟙 b)).functor.map g ≫ (unitIso Z y').hom =
      (unitIso Z y).hom ≫ g := NatTrans.naturality ((linear Z).mapId b).hom g
  rw [h₁, h₁, ← Category.assoc, map_extHom, Category.assoc, Category.assoc, ← extHom_comp,
    ← extHom_comp, h₂, Category.id_comp, Category.comp_id]

theorem map_extRight (h : b ⟶ c) {x x' : (linear Z).obj a} {y y' : (linear Z).obj b}
    (f : x ⟶ x') (g : y ⟶ y') :
    (image (linear Z) (B.monoidal.tensorHom (𝟙 a) h)).functor.map (extHom Z f g) ≫
        (extRight Z h x' y').hom =
      (extRight Z h x y).hom ≫ extHom Z f ((image (linear Z) h).functor.map g) := by
  have h₁ (x : (linear Z).obj a) (y : (linear Z).obj b) : (extRight Z h x y).hom =
      (extMap Z (𝟙 a) h x y).hom ≫ extHom Z (unitIso Z x).hom (𝟙 _) := rfl
  have h₂ : (image (linear Z) (𝟙 a)).functor.map f ≫ (unitIso Z x').hom =
      (unitIso Z x).hom ≫ f := NatTrans.naturality ((linear Z).mapId a).hom f
  rw [h₁, h₁, ← Category.assoc, map_extHom, Category.assoc, Category.assoc, ← extHom_comp,
    ← extHom_comp, h₂, Category.id_comp, Category.comp_id]

/-- The associator of the product of the image of `P`. -/
def mulAssoc (x y z : (linear Z).obj P.carrier) :
    (image (linear Z) P.mul).functor.obj
        (ext Z ((image (linear Z) P.mul).functor.obj (ext Z x y)) z) ⟶
      (image (linear Z) P.mul).functor.obj
        (ext Z x ((image (linear Z) P.mul).functor.obj (ext Z y z))) :=
  (image (linear Z) P.mul).functor.map (extLeft Z P.mul (ext Z x y) z).inv ≫
    (square (linear Z) (ext Z (ext Z x y) z) P.assoc).hom ≫
      (pointComp (linear Z) _ (B.monoidal.tensorHom (𝟙 _) P.mul) P.mul).hom ≫
        (image (linear Z) P.mul).functor.map
          ((image (linear Z) (B.monoidal.tensorHom (𝟙 _) P.mul)).functor.map
            (extAssoc Z x y z).hom ≫ (extRight Z P.mul x (ext Z y z)).hom)

/-- The change of brackets in a product of 1-cells. -/
def prodAssoc (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) (r : c ⟶ P.carrier) :
    prod P (prod P h l) r ⟶ B.monoidal.assocApp a b c ≫ prod P h (prod P l r) :=
  (splitLeft (B.monoidal.tensorHom h l) P.mul r).hom ▷ P.mul ≫ (α_ _ _ _).hom ≫
    B.monoidal.tensorHom (B.monoidal.tensorHom h l) r ◁ P.assoc.hom ≫ (α_ _ _ _).inv ≫
      (B.monoidal.assocNat h l r).hom ▷ (B.monoidal.tensorHom (𝟙 _) P.mul ≫ P.mul) ≫
        (α_ _ _ _).hom ≫ B.monoidal.assocApp a b c ◁
          ((α_ _ _ _).inv ≫ (splitRight h (B.monoidal.tensorHom l r) P.mul).inv ▷ P.mul)

theorem cell_prodAssoc (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) (r : c ⟶ P.carrier)
    (x : (linear Z).obj a) (y : (linear Z).obj b) (z : (linear Z).obj c) :
    cell (linear Z) (ext Z (ext Z x y) z) (prodAssoc P h l r) ≫
        (pointComp (linear Z) (ext Z (ext Z x y) z) (B.monoidal.assocApp a b c)
          (prod P h (prod P l r))).hom ≫
          (image (linear Z) (prod P h (prod P l r))).functor.map (extAssoc Z x y z).hom ≫
            (prodValue Z P h (prod P l r) x (ext Z y z)).hom ≫
              (image (linear Z) P.mul).functor.map (extHom Z (𝟙 _) (prodValue Z P l r y z).hom) =
      (prodValue Z P (prod P h l) r (ext Z x y) z).hom ≫
        (image (linear Z) P.mul).functor.map (extHom Z (prodValue Z P h l x y).hom (𝟙 _)) ≫
          mulAssoc Z P ((image (linear Z) h).functor.obj x) ((image (linear Z) l).functor.obj y)
            ((image (linear Z) r).functor.obj z) := by
  let M := (extMap Z (B.monoidal.tensorHom h l) r (ext Z x y) z).hom ≫
    extHom Z (extMap Z h l x y).hom (𝟙 _)
  have h₁ : (extMap Z (prod P h l) r (ext Z x y) z).hom ≫
      extHom Z (prodValue Z P h l x y).hom (𝟙 _) ≫ (extLeft Z P.mul _ _).inv =
    cell (linear Z) (ext Z (ext Z x y) z) (splitLeft (B.monoidal.tensorHom h l) P.mul r).hom ≫
      (pointComp (linear Z) _ _ _).hom ≫
        (image (linear Z) (B.monoidal.tensorHom P.mul (𝟙 _))).functor.map M := by
    have h₂ := cell_splitLeft Z (B.monoidal.tensorHom h l) P.mul r (ext Z x y) z
    rw [← Category.assoc, Iso.comp_inv_eq, prodValue, Iso.trans_hom, Functor.mapIso_hom]
    have h₃ := extHom_comp Z (pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h l) P.mul).hom
      ((image (linear Z) P.mul).functor.map (extMap Z h l x y).hom)
      (𝟙 ((image (linear Z) r).functor.obj z)) (𝟙 _)
    rw [Category.comp_id] at h₃
    rw [h₃, ← reassoc_of% h₂]
    simp only [M, Functor.map_comp, Category.assoc, map_extLeft]
  have h₂ : (extMap Z h (prod P l r) x (ext Z y z)).hom ≫
      extHom Z (𝟙 _) (prodValue Z P l r y z).hom =
    cell (linear Z) (ext Z x (ext Z y z)) (splitRight h (B.monoidal.tensorHom l r) P.mul).hom ≫
      (pointComp (linear Z) _ _ _).hom ≫
        (image (linear Z) (B.monoidal.tensorHom (𝟙 _) P.mul)).functor.map
          ((extMap Z h (B.monoidal.tensorHom l r) x (ext Z y z)).hom ≫
            extHom Z (𝟙 _) (extMap Z l r y z).hom) ≫ (extRight Z P.mul _ _).hom := by
    have h₃ := cell_splitRight Z h (B.monoidal.tensorHom l r) P.mul x (ext Z y z)
    have h₄ := extHom_comp Z (𝟙 ((image (linear Z) h).functor.obj x)) (𝟙 _)
      (pointComp (linear Z) (ext Z y z) (B.monoidal.tensorHom l r) P.mul).hom
      ((image (linear Z) P.mul).functor.map (extMap Z l r y z).hom)
    rw [Category.comp_id] at h₄
    rw [prodValue, Iso.trans_hom, Functor.mapIso_hom, h₄, ← reassoc_of% h₃]
    simp only [Functor.map_comp, Category.assoc, map_extRight]
  have h₃ := extAssoc_naturality Z h l r x y z
  have h₄ {a b : B.carrier} (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) (x : (linear Z).obj a)
      (y : (linear Z).obj b) : (prodValue Z P h l x y).hom =
        (pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h l) P.mul).hom ≫
          (image (linear Z) P.mul).functor.map (extMap Z h l x y).hom := rfl
  have h₅ := congrArg (image (linear Z) P.mul).functor.map h₁
  have h₆ := congrArg (image (linear Z) P.mul).functor.map h₂
  simp only [Functor.map_comp] at h₅ h₆
  rw [h₄ h (prod P l r), h₄ (prod P h l) r, mulAssoc, Category.assoc, Category.assoc, h₆,
    reassoc_of% h₅, map_square_assoc]
  simp only [prodAssoc, cell_comp, cell_whiskerLeft, cell_whiskerRight, cell_associator_hom,
    cell_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, map_pointComp_assoc, square_hom]
  have h₇ : (image (linear Z) (B.monoidal.assocApp P.carrier P.carrier P.carrier)).functor.map M ≫
      (extAssoc Z _ _ _).hom = _ := h₃
  rw [square_hom, Category.assoc, Category.assoc] at h₇
  simp only [← Functor.map_comp]
  rw [map_cell_assoc, cell_inv_hom_assoc, map_pointComp_assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc (image (linear Z) (B.monoidal.tensorHom (𝟙 P.carrier) P.mul)).functor _
      (extAssoc Z _ _ _).hom, h₇]
  simp only [Functor.map_comp, Category.assoc]

/-- A change of the first factor in a product of 1-cells. -/
def prodWithin {h : a ⟶ P.carrier} {s : a ⟶ a'} {h' : a' ⟶ P.carrier} (γ : h ⟶ s ≫ h')
    (r : b ⟶ P.carrier) : prod P h r ⟶ B.monoidal.tensorHom s (𝟙 b) ≫ prod P h' r :=
  (B.monoidal.tensor.map₂ (γ ×ₘ (λ_ r).inv) ≫ (tensorator B.monoidal.tensor s h' (𝟙 b) r).inv) ▷
    P.mul ≫ (α_ _ _ _).hom

theorem cell_prodWithin {h : a ⟶ P.carrier} {s : a ⟶ a'} {h' : a' ⟶ P.carrier} (γ : h ⟶ s ≫ h')
    (r : b ⟶ P.carrier) {x : (linear Z).obj a} {x' : (linear Z).obj a'}
    (κ : (image (linear Z) s).functor.obj x ⟶ x') (z : (linear Z).obj b) :
    cell (linear Z) (ext Z x z) (prodWithin P γ r) ≫
        (pointComp (linear Z) (ext Z x z) (B.monoidal.tensorHom s (𝟙 b)) (prod P h' r)).hom ≫
          (image (linear Z) (prod P h' r)).functor.map
              ((extMap Z s (𝟙 b) x z).hom ≫ extHom Z κ (unitIso Z z).hom) ≫
            (prodValue Z P h' r x' z).hom =
      (prodValue Z P h r x z).hom ≫ (image (linear Z) P.mul).functor.map
        (extHom Z (cell (linear Z) x γ ≫ (pointComp (linear Z) x s h').hom ≫
          (image (linear Z) h').functor.map κ) (𝟙 _)) := by
  have h₁ := extMap_comp Z s h' (𝟙 b) r x z
  have h₂ : cell (linear Z) z (λ_ r).inv ≫ (pointComp (linear Z) z (𝟙 b) r).hom ≫
      (image (linear Z) r).functor.map (unitIso Z z).hom = 𝟙 _ := by
    rw [← Category.assoc, ← map_mapId_inv, ← Functor.map_comp, Iso.inv_hom_id]
    exact CategoryTheory.Functor.map_id _ _
  have h₃ := cell_extMap Z γ (λ_ r).inv x z
  have h₄ := map_extHom Z h' r κ (unitIso Z z).hom
  simp only [prodWithin, prodValue, cell_comp, cell_whiskerRight, cell_associator_hom,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc, map_pointComp_assoc]
  simp only [← Functor.map_comp, Category.assoc]
  rw [Functor.map_comp (image (linear Z) (B.monoidal.tensorHom h' r)).functor, Category.assoc, h₄,
    reassoc_of% h₁, cell_inv_hom_assoc, reassoc_of% h₃, ← extHom_comp, ← extHom_comp, h₂]

/-- A 2-cell of the first factor in a product of 1-cells. -/
def prodCell {h h' : a ⟶ P.carrier} (δ : h ⟶ h') (r : b ⟶ P.carrier) :
    prod P h r ⟶ prod P h' r :=
  B.monoidal.tensor.map₂ (δ ×ₘ 𝟙 r) ▷ P.mul

theorem cell_prodCell {h h' : a ⟶ P.carrier} (δ : h ⟶ h') (r : b ⟶ P.carrier)
    (x : (linear Z).obj a) (z : (linear Z).obj b) :
    cell (linear Z) (ext Z x z) (prodCell P δ r) ≫ (prodValue Z P h' r x z).hom =
      (prodValue Z P h r x z).hom ≫
        (image (linear Z) P.mul).functor.map (extHom Z (cell (linear Z) x δ) (𝟙 _)) := by
  have h₁ := cell_extMap Z δ (𝟙 r) x z
  rw [cell_id] at h₁
  simp only [prodCell, prodValue, cell_whiskerRight, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, h₁, Functor.map_comp]

/-- The value of a product of 1-cells is natural in the objects. -/
theorem map_prodValue (h : a ⟶ P.carrier) (r : b ⟶ P.carrier) {x x' : (linear Z).obj a}
    {z z' : (linear Z).obj b} (f : x ⟶ x') (g : z ⟶ z') :
    (image (linear Z) (prod P h r)).functor.map (extHom Z f g) ≫ (prodValue Z P h r x' z').hom =
      (prodValue Z P h r x z).hom ≫ (image (linear Z) P.mul).functor.map
        (extHom Z ((image (linear Z) h).functor.map f) ((image (linear Z) r).functor.map g)) := by
  simp only [prodValue, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, map_pointComp_assoc]
  rw [← Functor.map_comp, map_extHom, Functor.map_comp]

end StatementNotions.Functional
