/-
The product that the image of a pseudomonoid gives, by exterior products.
-/
import Canon.Lemmas.StatementNotions.Functional.ExteriorNaturality

/-!
# The product of the image of a pseudomonoid

Let `Z` be a symmetric monoidal homomorphism to linear categories and `P` a balanced pseudomonoid
of its source.  The product of two objects of `Z P` is the image of their exterior product under
the multiplication of `P`.  Its associativity and braiding isomorphisms, defined by the cells of
the image of `P`, are the images of the cells of `P` followed by the images of exterior products
under the associator and the braiding.

## Main definitions

* `StatementNotions.Functional.extLeft`, `extRight`: the image of an exterior product under a 1-cell
  of one factor.

## Main results

* `StatementNotions.Functional.assocObj_eq`, `braidObj_eq`: the two isomorphisms.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) {a b c : B.carrier}
  {m : FinSemisimpleLinCat.{w, v, u} k}

/-- The comparison `Z 1 ≅ 1` at an object. -/
abbrev unitIso (x : (linear Z).obj a) : (image (linear Z) (𝟙 a)).functor.obj x ≅ x :=
  appIso ((linear Z).mapId a) x

/-- The image of an exterior product under a 1-cell of the first factor. -/
def extLeft (h : a ⟶ c) (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (image (linear Z) (B.monoidal.tensorHom h (𝟙 b))).functor.obj (ext Z x y) ≅
      ext Z ((image (linear Z) h).functor.obj x) y :=
  extMap Z h (𝟙 b) x y ≪≫
    (tensorFunctor Z c b).functor.mapIso (V.pureIso (Iso.refl _) (unitIso Z y))

/-- The image of an exterior product under a 1-cell of the second factor. -/
def extRight (h : b ⟶ c) (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (image (linear Z) (B.monoidal.tensorHom (𝟙 a) h)).functor.obj (ext Z x y) ≅
      ext Z x ((image (linear Z) h).functor.obj y) :=
  extMap Z (𝟙 a) h x y ≪≫
    (tensorFunctor Z a c).functor.mapIso (V.pureIso (unitIso Z x) (Iso.refl _))

/-- The naturality square of the comparison at a 1-cell and an identity. -/
abbrev leftSquare (h : a ⟶ c) (b : B.carrier) :
    V.monoidal.tensorHom (image (linear Z) h) (𝟙 ((linear Z).obj b)) ≫ tensorFunctor Z c b ≅
      tensorFunctor Z a b ≫ image (linear Z) (B.monoidal.tensorHom h (𝟙 b)) :=
  TensorComparison.χNatRight Z.χ.hom h b

/-- The naturality square of the comparison at an identity and a 1-cell. -/
abbrev rightSquare (b : B.carrier) (h : a ⟶ c) :
    V.monoidal.tensorHom (𝟙 ((linear Z).obj b)) (image (linear Z) h) ≫ tensorFunctor Z b c ≅
      tensorFunctor Z b a ≫ image (linear Z) (B.monoidal.tensorHom (𝟙 b) h) :=
  TensorComparison.χNatLeft Z.χ.hom b h

/-- The factors of the image under a 1-cell of the first factor. -/
theorem extLeft_eq (h : a ⟶ c) (x : (linear Z).obj a) (y : (linear Z).obj b) :
    extLeft Z h x y = (appIso (leftSquare Z h b) (V.box.pure x y)).symm ≪≫
      (tensorFunctor Z c b).functor.mapIso (V.box.mapPure (image (linear Z) h) (𝟙 _) x y) := by
  have h₁ := V.appIso_tensorHomIso_pure (Iso.refl (image (linear Z) h))
    ((linear Z).mapId b).symm x y
  have h₂ : appIso (leftSquare Z h b) (V.box.pure x y) = (tensorFunctor Z c b).functor.mapIso
      (appIso (V.monoidal.tensorHomIso (Iso.refl (image (linear Z) h)) ((linear Z).mapId b).symm)
        (V.box.pure x y)) ≪≫ appIso (tensorSquare Z h (𝟙 b)) (V.box.pure x y) := rfl
  rw [h₂, h₁, extLeft, extMap]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  rfl

/-- The factors of the image under a 1-cell of the second factor. -/
theorem extRight_eq (h : b ⟶ c) (x : (linear Z).obj a) (y : (linear Z).obj b) :
    extRight Z h x y = (appIso (rightSquare Z a h) (V.box.pure x y)).symm ≪≫
      (tensorFunctor Z a c).functor.mapIso (V.box.mapPure (𝟙 _) (image (linear Z) h) x y) := by
  have h₁ := V.appIso_tensorHomIso_pure ((linear Z).mapId a).symm
    (Iso.refl (image (linear Z) h)) x y
  have h₂ : appIso (rightSquare Z a h) (V.box.pure x y) = (tensorFunctor Z a c).functor.mapIso
      (appIso (V.monoidal.tensorHomIso ((linear Z).mapId a).symm (Iso.refl (image (linear Z) h)))
        (V.box.pure x y)) ≪≫ appIso (tensorSquare Z (𝟙 a) h) (V.box.pure x y) := rfl
  rw [h₂, h₁, extRight, extMap]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  rfl

variable (P : BalancedPseudomonoid B)

section Cells

/-- The cell that moves the image of a 1-cell of the first factor past the comparison. -/
abbrev mulLeftCell (g : m ⟶ (linear Z).obj a) (f : a ⟶ P.carrier) :
    V.monoidal.tensorHom (g ≫ image (linear Z) f) (𝟙 _) ≫ tensorFunctor Z _ _ ≫
        image (linear Z) P.mul ≅ V.monoidal.tensorHom g (𝟙 _) ≫ tensorFunctor Z _ _ ≫
      image (linear Z) (B.monoidal.tensorHom f (𝟙 _)) ≫ image (linear Z) P.mul :=
  TensorComparison.mapMulLeft Z.χ.hom P.toPseudomonoid g f

/-- The cell that moves the image of a 1-cell of the second factor past the comparison. -/
abbrev mulRightCell (g : m ⟶ (linear Z).obj a) (f : a ⟶ P.carrier) :
    V.monoidal.tensorHom (𝟙 _) (g ≫ image (linear Z) f) ≫ tensorFunctor Z _ _ ≫
        image (linear Z) P.mul ≅ V.monoidal.tensorHom (𝟙 _) g ≫ tensorFunctor Z _ _ ≫
      image (linear Z) (B.monoidal.tensorHom (𝟙 _) f) ≫ image (linear Z) P.mul :=
  TensorComparison.mapMulRight Z.χ.hom P.toPseudomonoid g f

/-- The components of `mulLeftCell`. -/
theorem app_mulLeftCell (g : m ⟶ (linear Z).obj a) (f : a ⟶ P.carrier)
    (p : V.monoidal.tensorObj m ((linear Z).obj P.carrier)) :
    (appIso (mulLeftCell Z P g f) p).hom = (image (linear Z) P.mul).functor.map
      ((tensorFunctor Z _ _).functor.map
        (appIso (V.monoidal.tensorCompRight g (image (linear Z) f) _) p).hom ≫
          (appIso (leftSquare Z f P.carrier)
            ((V.monoidal.tensorHom g (𝟙 _)).functor.obj p)).hom) := by
  have h : (appIso (mulLeftCell Z P g f) p).hom = (image (linear Z) P.mul).functor.map
      ((tensorFunctor Z _ _).functor.map
        (appIso (V.monoidal.tensorCompRight g (image (linear Z) f) _) p).hom) ≫
      (𝟙 _ ≫ (image (linear Z) P.mul).functor.map ((tensorFunctor Z _ _).functor.map (𝟙 _)) ≫
        𝟙 _) ≫ (image (linear Z) P.mul).functor.map
        (appIso (leftSquare Z f P.carrier) ((V.monoidal.tensorHom g (𝟙 _)).functor.obj p)).hom ≫
      (𝟙 _ ≫ (image (linear Z) (B.monoidal.tensorHom f (𝟙 _)) ≫
        image (linear Z) P.mul).functor.map (𝟙 _)) ≫ 𝟙 _ := rfl
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  rw [Functor.map_comp]
  exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The components of `mulRightCell`. -/
theorem app_mulRightCell (g : m ⟶ (linear Z).obj a) (f : a ⟶ P.carrier)
    (p : V.monoidal.tensorObj ((linear Z).obj P.carrier) m) :
    (appIso (mulRightCell Z P g f) p).hom = (image (linear Z) P.mul).functor.map
      ((tensorFunctor Z _ _).functor.map
        (appIso (V.monoidal.tensorCompLeft _ g (image (linear Z) f)) p).hom ≫
          (appIso (rightSquare Z P.carrier f)
            ((V.monoidal.tensorHom (𝟙 _) g).functor.obj p)).hom) := by
  have h : (appIso (mulRightCell Z P g f) p).hom = (image (linear Z) P.mul).functor.map
      ((tensorFunctor Z _ _).functor.map
        (appIso (V.monoidal.tensorCompLeft _ g (image (linear Z) f)) p).hom) ≫
      (𝟙 _ ≫ (image (linear Z) P.mul).functor.map ((tensorFunctor Z _ _).functor.map (𝟙 _)) ≫
        𝟙 _) ≫ (image (linear Z) P.mul).functor.map
        (appIso (rightSquare Z P.carrier f) ((V.monoidal.tensorHom (𝟙 _) g).functor.obj p)).hom ≫
      (𝟙 _ ≫ (image (linear Z) (B.monoidal.tensorHom (𝟙 _) f) ≫
        image (linear Z) P.mul).functor.map (𝟙 _)) ≫ 𝟙 _ := rfl
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  rw [Functor.map_comp]
  exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The cell `mulLeftCell` at a pure tensor. -/
theorem mulLeftCell_pure (g : m ⟶ (linear Z).obj a) (f : a ⟶ P.carrier) (y : m)
    (z : (linear Z).obj P.carrier) :
    (appIso (mulLeftCell Z P g f) (V.box.pure y z)).hom = (image (linear Z) P.mul).functor.map
      ((tensorFunctor Z _ _).functor.map (V.box.mapPure (g ≫ image (linear Z) f) (𝟙 _) y z).hom ≫
        (extLeft Z f (g.functor.obj y) z).inv ≫
          (image (linear Z) (B.monoidal.tensorHom f (𝟙 _))).functor.map
            ((tensorFunctor Z _ _).functor.map (V.box.mapPure g (𝟙 _) y z).inv)) := by
  rw [app_mulLeftCell]
  refine congrArg (image (linear Z) P.mul).functor.map ?_
  have h₁ := V.appIso_tensorCompRight_pure g (image (linear Z) f) y z
  have h₂ := NatTrans.naturality (leftSquare Z f P.carrier).hom (V.box.mapPure g (𝟙 _) y z).inv
  rw [h₁, extLeft_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Functor.mapIso_inv, Category.assoc,
    Iso.trans_inv, Iso.symm_inv]
  exact congrArg (fun t => _ ≫ _ ≫ t) h₂

/-- The cell `mulRightCell` at a pure tensor. -/
theorem mulRightCell_pure (g : m ⟶ (linear Z).obj a) (f : a ⟶ P.carrier)
    (z : (linear Z).obj P.carrier) (y : m) :
    (appIso (mulRightCell Z P g f) (V.box.pure z y)).hom = (image (linear Z) P.mul).functor.map
      ((tensorFunctor Z _ _).functor.map (V.box.mapPure (𝟙 _) (g ≫ image (linear Z) f) z y).hom ≫
        (extRight Z f z (g.functor.obj y)).inv ≫
          (image (linear Z) (B.monoidal.tensorHom (𝟙 _) f)).functor.map
            ((tensorFunctor Z _ _).functor.map (V.box.mapPure (𝟙 _) g z y).inv)) := by
  rw [app_mulRightCell]
  refine congrArg (image (linear Z) P.mul).functor.map ?_
  have h₁ := V.appIso_tensorCompLeft_pure g (image (linear Z) f) z y
  have h₂ := NatTrans.naturality (rightSquare Z P.carrier f).hom (V.box.mapPure (𝟙 _) g z y).inv
  rw [h₁, extRight_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Functor.mapIso_inv, Category.assoc,
    Iso.trans_inv, Iso.symm_inv]
  exact congrArg (fun t => _ ≫ _ ≫ t) h₂

end Cells

/-- The braiding isomorphism of the product. -/
theorem braidObj_eq (x y : V.imageObj Z P.carrier) :
    (V.braidObj (A := V.imageObj Z P.carrier) (Z.mapMul P.toPseudomonoid) (Z.mapBraid P.braid)
      x y).hom = cell (linear Z) (ext Z x y) P.braid.hom ≫
        (pointComp (linear Z) (ext Z x y) (B.symmetric.braiding.bApp _ _) P.mul).hom ≫
          (image (linear Z) P.mul).functor.map (extBraid Z x y).hom := by
  have h₁ : (V.braidObj (A := V.imageObj Z P.carrier) (Z.mapMul P.toPseudomonoid)
      (Z.mapBraid P.braid) x y).hom =
    ((cell (linear Z) (ext Z x y) P.braid.hom ≫
        (pointComp (linear Z) (ext Z x y) (B.symmetric.braiding.bApp _ _) P.mul).hom) ≫ 𝟙 _ ≫
          (image (linear Z) P.mul).functor.map (appIso (braidCell Z _ _) (V.box.pure x y)).inv ≫
            𝟙 _) ≫ (image (linear Z) P.mul).functor.map
              ((tensorFunctor Z _ _).functor.map (V.braidPure x y).hom) := rfl
  rw [h₁]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) (Functor.map_comp _ _ _).symm

/-- Identities between the factors of a composite. -/
theorem drop_identities {A B B' : Type*} [Category A] [Category B] [Category B'] (F : B ⥤ A)
    (F' : B' ⥤ A) {b : B} {b' : B'} {x y z : A} (f : x ⟶ y) (g : y ⟶ F.obj b)
    (h : F.obj b ⟶ F'.obj b') (l : F'.obj b' ⟶ z) :
    f ≫ g ≫ ((F.map (𝟙 b) ≫ 𝟙 _) ≫ 𝟙 _) ≫ h ≫ (𝟙 _ ≫ 𝟙 _ ≫ F'.map (𝟙 b')) ≫ l =
      f ≫ g ≫ h ≫ l := by
  simp

/-- The diagram that computes the associativity isomorphism. -/
theorem assocObj_chase {A : Type*} [Category A] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ X₁₁ : A}
    (p₁ : X₁ ≅ X₀) (L : X₁ ⟶ X₂) (l : X₀ ⟶ X₃) (i₁ : X₃ ⟶ X₂) (G : X₂ ⟶ X₄) (G₀ : X₃ ⟶ X₅)
    (i₂ : X₅ ⟶ X₄) (w : X₄ ⟶ X₆) (R : X₇ ≅ X₆) (s : X₇ ⟶ X₈) (R' : X₈ ≅ X₉) (s' : X₆ ⟶ X₉)
    (p₂ : X₈ ≅ X₁₀) (e : X₁₁ ≅ X₁₀) (j : X₉ ≅ X₁₁) (hL : L = p₁.hom ≫ l ≫ i₁)
    (hG : i₁ ≫ G = G₀ ≫ i₂) (hs : s ≫ R'.hom = R.hom ≫ s')
    (hR : R'.hom = p₂.hom ≫ e.inv ≫ j.inv) :
    p₁.inv ≫ (L ≫ G ≫ w ≫ R.inv) ≫ s ≫ p₂.hom = l ≫ G₀ ≫ (i₂ ≫ w ≫ s' ≫ j.hom) ≫ e.hom := by
  have h₁ : R.inv ≫ s ≫ p₂.hom = s' ≫ j.hom ≫ e.hom := by
    rw [Iso.inv_comp_eq, ← reassoc_of% hs, hR]
    simp
  simp only [hL, Category.assoc, h₁, Iso.inv_hom_id_assoc, reassoc_of% hG]

/-- The associativity isomorphism of the product. -/
theorem assocObj_eq (x y z : V.imageObj Z P.carrier) :
    (V.assocObj (A := V.imageObj Z P.carrier) (Z.mapMul P.toPseudomonoid)
      (Z.mapAssoc P.toPseudomonoid) x y z).hom =
      (image (linear Z) P.mul).functor.map (extLeft Z P.mul (ext Z x y) z).inv ≫
        (square (linear Z) (ext Z (ext Z x y) z) P.assoc).hom ≫
          (pointComp (linear Z) _ (B.monoidal.tensorHom (𝟙 _) P.mul) P.mul).hom ≫
            (image (linear Z) P.mul).functor.map
              ((image (linear Z) (B.monoidal.tensorHom (𝟙 _) P.mul)).functor.map
                (extAssoc Z x y z).hom ≫ (extRight Z P.mul x (ext Z y z)).hom) := by
  let m := tensorFunctor Z P.carrier P.carrier ≫ image (linear Z) P.mul
  let t : V.monoidal.tensorHom m (𝟙 _) ≫ m ≅ V.monoidal.assocApp _ _ _ ≫
      V.monoidal.tensorHom (𝟙 _) m ≫ m := Z.mapAssoc P.toPseudomonoid
  let q := V.box.pure (V.box.pure x y) z
  let r : (linear Z).obj (B.monoidal.tensorObj (B.monoidal.tensorObj P.carrier P.carrier)
      P.carrier) := (tensorFunctor Z _ _).functor.obj
        ((V.monoidal.tensorHom (tensorFunctor Z P.carrier P.carrier) (𝟙 _)).functor.obj q)
  let f := image (linear Z) (B.monoidal.tensorHom (𝟙 _) P.mul) ≫ image (linear Z) P.mul
  have h : (appIso t q).hom = (appIso (mulLeftCell Z P (tensorFunctor Z _ _) P.mul) q).hom ≫
      ((pointComp (linear Z) r (B.monoidal.tensorHom P.mul (𝟙 _)) P.mul).inv ≫
        cell (linear Z) r P.assoc.hom ≫
          (pointComp (linear Z) r (B.monoidal.assocApp _ _ _) _).hom ≫
            (pointComp (linear Z) _ (B.monoidal.tensorHom (𝟙 _) P.mul) P.mul).hom) ≫
      ((f.functor.map ((image (linear Z) (B.monoidal.assocApp _ _ _)).functor.map (𝟙 _)) ≫ 𝟙 _) ≫
        𝟙 _) ≫ f.functor.map (appIso (assocCell Z _ _ _) q).hom ≫
      (𝟙 _ ≫ 𝟙 _ ≫ f.functor.map ((tensorFunctor Z _ _).functor.map (𝟙 _))) ≫
      (appIso (mulRightCell Z P (tensorFunctor Z _ _) P.mul)
        ((V.monoidal.assocApp _ _ _).functor.obj q)).inv := rfl
  let i := (tensorFunctor Z (B.monoidal.tensorObj P.carrier P.carrier) P.carrier).functor.mapIso
    (V.box.mapPure (tensorFunctor Z _ _) (𝟙 _) (V.box.pure x y) z)
  let j := (tensorFunctor Z P.carrier (B.monoidal.tensorObj P.carrier P.carrier)).functor.mapIso
    (V.box.mapPure (𝟙 _) (tensorFunctor Z _ _) x (V.box.pure y z))
  let γ : image (linear Z) (B.monoidal.tensorHom P.mul (𝟙 _)) ≫ image (linear Z) P.mul ⟶
      image (linear Z) (B.monoidal.assocApp _ _ _) ≫ f :=
    ((linear Z).mapComp _ _).inv ≫ (linear Z).map₂ P.assoc.hom ≫ ((linear Z).mapComp₃ _ _ _).hom
  have hL := mulLeftCell_pure Z P (tensorFunctor Z _ _) P.mul (V.box.pure x y) z
  have hR := mulRightCell_pure Z P (tensorFunctor Z _ _) P.mul x (V.box.pure y z)
  have hG := NatTrans.naturality γ i.inv
  have hs := NatTrans.naturality (mulRightCell Z P (tensorFunctor Z _ _) P.mul).hom
    (V.assocPure x y z).hom
  simp only [Functor.map_comp] at hL hR
  have key := assocObj_chase (m.functor.mapIso (V.box.mapPure m (𝟙 _) (V.box.pure x y) z))
    _ _ _ _ _ _ (f.functor.map (appIso (assocCell Z _ _ _) q).hom)
    (appIso (mulRightCell Z P (tensorFunctor Z _ _) P.mul) _) _
    (appIso (mulRightCell Z P (tensorFunctor Z _ _) P.mul) _) _
    (m.functor.mapIso (V.box.mapPure (𝟙 _) m x (V.box.pure y z)))
    ((image (linear Z) P.mul).functor.mapIso (extRight Z P.mul x (ext Z y z))) (f.functor.mapIso j)
    hL hG hs hR
  have h₁ : (appIso t q).hom = (appIso (mulLeftCell Z P (tensorFunctor Z _ _) P.mul) q).hom ≫
      NatTrans.app γ r ≫ f.functor.map (appIso (assocCell Z _ _ _) q).hom ≫
        (appIso (mulRightCell Z P (tensorFunctor Z _ _) P.mul)
          ((V.monoidal.assocApp _ _ _).functor.obj q)).inv :=
    h.trans (drop_identities (image (linear Z) (B.monoidal.assocApp _ _ _) ≫ f).functor
      (tensorFunctor Z _ _ ≫ f).functor _ _ _ _)
  have h₂ : m.functor.map (V.box.mapPure m (𝟙 _) (V.box.pure x y) z).inv ≫ (appIso t q).hom ≫
      m.functor.map ((V.monoidal.tensorHom (𝟙 _) m).functor.map (V.assocPure x y z).hom ≫
        (V.box.mapPure (𝟙 _) m x (V.box.pure y z)).hom) = (image (linear Z) P.mul).functor.map
          (extLeft Z P.mul (ext Z x y) z).inv ≫ NatTrans.app γ (ext Z (ext Z x y) z) ≫
            f.functor.map (extAssoc Z x y z).hom ≫ (image (linear Z) P.mul).functor.map
              (extRight Z P.mul x (ext Z y z)).hom := by
    rw [h₁, Functor.map_comp]
    refine key.trans ?_
    rw [extAssoc_hom]
    simp only [Functor.map_comp]
    rfl
  refine h₂.trans ?_
  rw [Functor.map_comp]
  change _ ≫ (_ ≫ _ ≫ _ ≫ _) ≫ _ = _ ≫ (_ ≫ _ ≫ _) ≫ _
  simp only [Category.assoc]
  rfl

end StatementNotions.Functional
