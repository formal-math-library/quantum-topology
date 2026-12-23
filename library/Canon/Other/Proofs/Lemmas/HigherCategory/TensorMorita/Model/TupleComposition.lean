import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ProductComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleConstraint

/-!
# Composition and the constraints of a tupling

The associativity, symmetry and unit isomorphisms of a tupling commute with composition and
respect units, as the comparisons of the pairings do on pure cells.

Original citation: Segal, Categories and cohomology theories.
See more: Mandell, An inverse K-theory functor, arXiv:1002.3622, Section 3; Sagave, Spectra of
units for periodic ring spectra and group completion of graded E∞ spaces, arXiv:1111.6731, Section
3, Definitions 3.3 and 3.5 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

namespace Tupling

variable (M : Tupling B) {E S T U V TU UV W : Fin m → Bool} {i j l : P}

theorem α_comp (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W) (d₃ : IsColourSum U V UV)
    (d₄ : IsColourSum T UV W) (h : i ≤ j) (h' : j ≤ l) (X : (M.span T).collage.Cell i j h)
    (Y : (M.span U).collage.Cell i j h) (Z : (M.span V).collage.Cell i j h)
    (X' : (M.span T).collage.Cell j l h') (Y' : (M.span U).collage.Cell j l h')
    (Z' : (M.span V).collage.Cell j l h') :
    ((M.product d₂).interchange h h' _ _ _ _).hom ≫
        (M.product d₂).map (h.trans h') ((M.product d₁).interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (M.α d₁ d₂ d₃ d₄ (h.trans h') _ _ _).hom =
      (M.span W).collage.mulHom h h' (M.α d₁ d₂ d₃ d₄ h X Y Z).hom
          (M.α d₁ d₂ d₃ d₄ h' X' Y' Z').hom ≫
        ((M.product d₄).interchange h h' _ _ _ _).hom ≫
          (M.product d₄).map (h.trans h') (𝟙 _)
            ((M.product d₃).interchange h h' Y Z Y' Z').hom := by
  refine M.hom_ext₃_mul d₁ d₂ h h' fun x a b c y a' b' c' ↦ ?_
  let xT := (TupleCell.left d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)
  let xU := (TupleCell.right d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)
  let xV := (TupleCell.right d₂ i j h).obj x
  let yT := (TupleCell.left d₁ j l h').obj ((TupleCell.left d₂ j l h').obj y)
  let yU := (TupleCell.right d₁ j l h').obj ((TupleCell.left d₂ j l h').obj y)
  let yV := (TupleCell.right d₂ j l h').obj y
  have key : ((M.product d₂).interchange h h' _ _ _ _).hom ≫ (M.product d₂).map (h.trans h')
        ((M.product d₁).interchange h h' (M.cell T h xT) (M.cell U h xU) (M.cell T h' yT)
          (M.cell U h' yU)).hom
        (𝟙 ((M.span V).collage.mul h h' (M.cell V h xV) (M.cell V h' yV))) ≫
          (M.α d₁ d₂ d₃ d₄ (h.trans h') _ _ _).hom =
      (M.span W).collage.mulHom h h' (M.α d₁ d₂ d₃ d₄ h _ _ _).hom
          (M.α d₁ d₂ d₃ d₄ h' _ _ _).hom ≫
        ((M.product d₄).interchange h h' _ _ _ _).hom ≫ (M.product d₄).map (h.trans h') (𝟙 _)
          ((M.product d₃).interchange h h' (M.cell U h xU) (M.cell V h xV) (M.cell U h' yU)
            (M.cell V h' yV)).hom :=
    (cancel_mono ((M.product d₄).mapIso (h.trans h') ((M.span T).μ h h' xT yT)
        ((M.product d₃).mapIso (h.trans h') ((M.span U).μ h h' xU yU)
          ((M.span V).μ h h' xV yV)) ≪≫
      (M.product d₄).mapIso (h.trans h') (Iso.refl _) ((M.pairing d₃).ν (h.trans h')
        ((TupleCell.right d₄ i l (h.trans h')).obj (TupleCell.mul h h' x y))) ≪≫
      (M.pairing d₄).ν (h.trans h') (TupleCell.mul h h' x y)).hom).1
      (CollageProduct.comp_assoc_iso _ _ _ _
        ((M.pairing d₁).ν_comp h h' ((TupleCell.left d₂ i j h).obj x)
          ((TupleCell.left d₂ j l h').obj y))
        ((M.pairing d₂).ν_comp h h' x y)
        ((M.pairing d₃).ν_comp h h' ((TupleCell.right d₄ i j h).obj x)
          ((TupleCell.right d₄ j l h').obj y))
        ((M.pairing d₄).ν_comp h h' x y) (M.α_naturality d₁ d₂ d₃ d₄ (h.trans h') _ _ _)
        (M.α_pure d₁ d₂ d₃ d₄ h x) (M.α_pure d₁ d₂ d₃ d₄ h' y)
        (M.α_pure d₁ d₂ d₃ d₄ (h.trans h') (TupleCell.mul h h' x y)))
  rw [reassoc_of% (M.product d₂).interchange_naturality h h', CollageProduct.map_comp_assoc,
    (M.product d₁).interchange_naturality h h', Category.comp_id,
    ← Category.id_comp ((M.span V).collage.mulHom h h' c c'), ← CollageProduct.map_comp_assoc,
    M.α_naturality, Collage.mulHom_comp_assoc, M.α_naturality, M.α_naturality,
    ← Collage.mulHom_comp_assoc, reassoc_of% (M.product d₄).interchange_naturality h h',
    CollageProduct.map_comp, Category.comp_id, (M.product d₃).interchange_naturality h h',
    ← Category.id_comp ((M.span T).collage.mulHom h h' a a'), ← CollageProduct.map_comp,
    reassoc_of% key]
  simp only [Category.id_comp]
  rfl

theorem α_unit (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W) (d₃ : IsColourSum U V UV)
    (d₄ : IsColourSum T UV W) (i : P) :
    ((M.product d₂).unitIso i).hom ≫
        (M.product d₂).map le_rfl ((M.product d₁).unitIso i).hom (𝟙 _) ≫
          (M.α d₁ d₂ d₃ d₄ le_rfl _ _ _).hom =
      ((M.product d₄).unitIso i).hom ≫
        (M.product d₄).map le_rfl (𝟙 _) ((M.product d₃).unitIso i).hom :=
  (cancel_mono ((M.product d₄).mapIso le_rfl ((M.span T).ε i)
      ((M.product d₃).mapIso le_rfl ((M.span U).ε i) ((M.span V).ε i)) ≪≫
    (M.product d₄).mapIso le_rfl (Iso.refl _) ((M.pairing d₃).ν le_rfl
      ((TupleCell.right d₄ i i le_rfl).obj (TupleCell.unit B W i))) ≪≫
    (M.pairing d₄).ν le_rfl (TupleCell.unit B W i)).hom).1
    (CollageProduct.unit_assoc_iso _ _ _ _ ((M.pairing d₁).ν_unit i) ((M.pairing d₂).ν_unit i)
      ((M.pairing d₃).ν_unit i) ((M.pairing d₄).ν_unit i)
      (M.α_naturality d₁ d₂ d₃ d₄ le_rfl _ _ _)
      (M.α_pure d₁ d₂ d₃ d₄ le_rfl (TupleCell.unit B W i)))

theorem σ_comp (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (h : i ≤ j) (h' : j ≤ l)
    (X : (M.span T).collage.Cell i j h) (Y : (M.span U).collage.Cell i j h)
    (X' : (M.span T).collage.Cell j l h') (Y' : (M.span U).collage.Cell j l h') :
    ((M.product d₁).interchange h h' X Y X' Y').hom ≫ (M.σ d₁ d₂ (h.trans h') _ _).hom =
      (M.span W).collage.mulHom h h' (M.σ d₁ d₂ h X Y).hom (M.σ d₁ d₂ h' X' Y').hom ≫
        ((M.product d₂).interchange h h' Y X Y' X').hom := by
  refine M.hom_ext₂_mul d₁ h h' fun x a b y a' b' ↦ ?_
  let xT := (TupleCell.left d₁ i j h).obj x
  let xU := (TupleCell.right d₁ i j h).obj x
  let yT := (TupleCell.left d₁ j l h').obj y
  let yU := (TupleCell.right d₁ j l h').obj y
  have key : ((M.product d₁).interchange h h' (M.cell T h xT) (M.cell U h xU) (M.cell T h' yT)
        (M.cell U h' yU)).hom ≫ (M.σ d₁ d₂ (h.trans h') _ _).hom =
      (M.span W).collage.mulHom h h' (M.σ d₁ d₂ h _ _).hom (M.σ d₁ d₂ h' _ _).hom ≫
        ((M.product d₂).interchange h h' (M.cell U h xU) (M.cell T h xT) (M.cell U h' yU)
          (M.cell T h' yT)).hom :=
    (cancel_mono ((M.product d₂).mapIso (h.trans h') ((M.span U).μ h h' xU yU)
        ((M.span T).μ h h' xT yT) ≪≫
      (M.pairing d₂).ν (h.trans h') (TupleCell.mul h h' x y)).hom).1
      (CollageProduct.comp_symm_iso _ _ ((M.pairing d₁).ν_comp h h' x y)
        ((M.pairing d₂).ν_comp h h' x y) (M.σ_naturality d₁ d₂ (h.trans h') _ _)
        (M.σ_pure d₁ d₂ h x) (M.σ_pure d₁ d₂ h' y)
        (M.σ_pure d₁ d₂ (h.trans h') (TupleCell.mul h h' x y)))
  rw [reassoc_of% (M.product d₁).interchange_naturality h h', M.σ_naturality,
    Collage.mulHom_comp_assoc, M.σ_naturality, M.σ_naturality, ← Collage.mulHom_comp_assoc,
    (M.product d₂).interchange_naturality h h', reassoc_of% key]

theorem σ_unit (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (i : P) :
    ((M.product d₁).unitIso i).hom ≫ (M.σ d₁ d₂ le_rfl _ _).hom =
      ((M.product d₂).unitIso i).hom := by
  refine (cancel_mono ((M.product d₂).mapIso le_rfl ((M.span U).ε i) ((M.span T).ε i) ≪≫
    (M.pairing d₂).ν le_rfl (TupleCell.unit B W i)).hom).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((M.pairing d₂).ν_unit i).symm)
  refine ((congrArg (_ ≫ ·) ?_).trans ((M.pairing d₁).ν_unit i))
  exact ((reassoc_of% M.σ_naturality d₁ d₂ le_rfl ((M.span T).ε i).hom ((M.span U).ε i).hom)
    _).symm.trans (congrArg (_ ≫ ·) (M.σ_pure d₁ d₂ le_rfl (TupleCell.unit B W i)))

end Tupling

end Canon

end
