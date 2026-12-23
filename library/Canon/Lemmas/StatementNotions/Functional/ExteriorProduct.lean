/-
Exterior products of objects in the values of a symmetric monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.StatementNotions.Functional.Correspondence

/-!
# Exterior products in the values of a homomorphism

Let `Z` be a symmetric monoidal homomorphism to linear categories.  Objects of `Z a` and `Z b`
have an exterior product in `Z (a ⊗ b)`, the image of their Deligne product under the comparison
of `Z`.  The images of tensor products of 1-cells, of the associator and of the braiding take
exterior products to exterior products.

## Main definitions

* `StatementNotions.Functional.ext`: the exterior product.
* `StatementNotions.Functional.extMap`, `extAssoc`, `extBraid`: its images under tensor products of
  1-cells, under the associator and under the braiding.

## Main results

* `StatementNotions.Functional.map_extHom`, `cell_extMap`, `extMap_comp`: the image under a tensor
  product is natural and respects 2-cells and composites.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) {a b c a' b' c' a'' b'' : B.carrier}

/-- A homomorphism as a pseudofunctor to linear categories. -/
abbrev linear : Pseudofunctor B.carrier (FinSemisimpleLinCat.{w, v, u} k) := Z.toPseudofunctor

/-- The comparison of the tensor products, as a linear functor. -/
abbrev tensorFunctor (a b : B.carrier) :
    V.monoidal.tensorObj ((linear Z).obj a) ((linear Z).obj b) ⟶
      (linear Z).obj (B.monoidal.tensorObj a b) :=
  Z.χApp a b

/-- The exterior product of two objects. -/
abbrev ext (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (linear Z).obj (B.monoidal.tensorObj a b) :=
  (tensorFunctor Z a b).functor.obj (V.box.pure x y)

/-- The exterior product of two morphisms. -/
abbrev extHom {x x' : (linear Z).obj a} {y y' : (linear Z).obj b} (f : x ⟶ x') (g : y ⟶ y') :
    ext Z x y ⟶ ext Z x' y' :=
  (tensorFunctor Z a b).functor.map (V.box.pureHom f g)

/-- The naturality square of the comparison at two 1-cells. -/
abbrev tensorSquare (h : a ⟶ a') (l : b ⟶ b') :
    V.monoidal.tensorHom (image (linear Z) h) (image (linear Z) l) ≫ tensorFunctor Z a' b' ≅
      tensorFunctor Z a b ≫ image (linear Z) (B.monoidal.tensorHom h l) :=
  TensorComparison.χNat Z.χ.hom h l

/-- The image of an exterior product under a tensor product of 1-cells. -/
def extMap (h : a ⟶ a') (l : b ⟶ b') (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (image (linear Z) (B.monoidal.tensorHom h l)).functor.obj (ext Z x y) ≅
      ext Z ((image (linear Z) h).functor.obj x) ((image (linear Z) l).functor.obj y) :=
  (appIso (tensorSquare Z h l) (V.box.pure x y)).symm ≪≫
    (tensorFunctor Z a' b').functor.mapIso
      (V.box.mapPure (image (linear Z) h) (image (linear Z) l) x y)

/-- The image of an exterior product is natural in the two objects. -/
theorem map_extHom (h : a ⟶ a') (l : b ⟶ b') {x x' : (linear Z).obj a} {y y' : (linear Z).obj b}
    (f : x ⟶ x') (g : y ⟶ y') :
    (image (linear Z) (B.monoidal.tensorHom h l)).functor.map (extHom Z f g) ≫
        (extMap Z h l x' y').hom =
      (extMap Z h l x y).hom ≫ extHom Z ((image (linear Z) h).functor.map f)
        ((image (linear Z) l).functor.map g) := by
  have h₁ := NatTrans.naturality (tensorSquare Z h l).inv (V.box.pureHom f g)
  have h₂ := (V.box.boxMap (image (linear Z) h) (image (linear Z) l)).hom.naturality (f ×ₘ g)
  change (_ ≫ (appIso (tensorSquare Z h l) (V.box.pure x' y')).inv ≫
    (tensorFunctor Z a' b').functor.map _) = ((appIso (tensorSquare Z h l) (V.box.pure x y)).inv ≫
      (tensorFunctor Z a' b').functor.map _) ≫ (tensorFunctor Z a' b').functor.map _
  rw [Category.assoc, ← Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Functor.map_comp _ _ _).symm.trans (congrArg (tensorFunctor Z a' b').functor.map h₂)

/-- The image of an exterior product under tensor products of 2-cells. -/
theorem cell_extMap {h h' : a ⟶ a'} {l l' : b ⟶ b'} (γ : h ⟶ h') (δ : l ⟶ l')
    (x : (linear Z).obj a) (y : (linear Z).obj b) :
    cell (linear Z) (ext Z x y) (B.monoidal.tensor.map₂ (γ ×ₘ δ)) ≫ (extMap Z h' l' x y).hom =
      (extMap Z h l x y).hom ≫ extHom Z (cell (linear Z) x γ) (cell (linear Z) y δ) := by
  let t : image (linear Z) h ⟶ image (linear Z) h' := Z.map₂ γ
  let s : image (linear Z) l ⟶ image (linear Z) l' := Z.map₂ δ
  have h₀ := Z.χ.hom.naturality_naturality (f := h ×ₘ l) (g := h' ×ₘ l') (γ ×ₘ δ)
  have h₁ : (tensorFunctor Z a' b').functor.map
        (NatTrans.app (V.monoidal.tensor.map₂ (t ×ₘ s)) (V.box.pure x y)) ≫
          (appIso (tensorSquare Z h' l') (V.box.pure x y)).hom =
      (appIso (tensorSquare Z h l) (V.box.pure x y)).hom ≫
        cell (linear Z) (ext Z x y) (B.monoidal.tensor.map₂ (γ ×ₘ δ)) :=
    congrArg (fun t : V.monoidal.tensorHom (image (linear Z) h) (image (linear Z) l) ≫
      tensorFunctor Z a' b' ⟶ tensorFunctor Z a b ≫
        image (linear Z) (B.monoidal.tensorHom h' l') => NatTrans.app t (V.box.pure x y))
      h₀
  have h₂ := V.box.boxMap_map₂ t s x y
  rw [← cancel_epi (appIso (tensorSquare Z h l) (V.box.pure x y)).hom, ← Category.assoc, ← h₁]
  simp only [extMap, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Functor.mapIso_hom]
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ h₂).trans (Functor.map_comp _ _ _))

/-- The image of an exterior product under a composite. -/
theorem extMap_comp (h : a ⟶ a') (h' : a' ⟶ a'') (l : b ⟶ b') (l' : b' ⟶ b'')
    (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h l) (B.monoidal.tensorHom h' l')).hom ≫
        (image (linear Z) (B.monoidal.tensorHom h' l')).functor.map (extMap Z h l x y).hom ≫
          (extMap Z h' l' _ _).hom =
      cell (linear Z) (ext Z x y) (tensorator B.monoidal.tensor h h' l l').hom ≫
        (extMap Z (h ≫ h') (l ≫ l') x y).hom ≫ extHom Z (pointComp (linear Z) x h h').hom
          (pointComp (linear Z) y l l').hom := by
  have h₀ := Z.χ.hom.naturality_comp (f := h ×ₘ l) (g := h' ×ₘ l')
  let t : image (linear Z) (h ≫ h') ≅ image (linear Z) h ≫ image (linear Z) h' := Z.mapComp h h'
  let s : image (linear Z) (l ≫ l') ≅ image (linear Z) l ≫ image (linear Z) l' := Z.mapComp l l'
  let T := tensorFunctor Z a'' b''
  let u : T.functor.obj ((V.monoidal.tensorHom (image (linear Z) (h ≫ h'))
      (image (linear Z) (l ≫ l'))).functor.obj (V.box.pure x y)) ⟶ T.functor.obj
        ((V.monoidal.tensorHom (image (linear Z) h') (image (linear Z) l')).functor.obj
          ((V.monoidal.tensorHom (image (linear Z) h) (image (linear Z) l)).functor.obj
            (V.box.pure x y))) :=
    T.functor.map (NatTrans.app (V.monoidal.tensor.map₂ (t.hom ×ₘ s.hom)) (V.box.pure x y) ≫
      NatTrans.app (tensorator V.monoidal.tensor (image (linear Z) h) (image (linear Z) h')
        (image (linear Z) l) (image (linear Z) l')).inv (V.box.pure x y))
  have h₁ : (appIso (tensorSquare Z (h ≫ h') (l ≫ l')) (V.box.pure x y)).hom ≫
      cell (linear Z) (ext Z x y) (tensorator B.monoidal.tensor h h' l l').inv ≫
        (pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h l)
          (B.monoidal.tensorHom h' l')).hom =
      u ≫ (appIso (tensorSquare Z h' l') ((V.monoidal.tensorHom (image (linear Z) h)
        (image (linear Z) l)).functor.obj (V.box.pure x y))).hom ≫
      (image (linear Z) (B.monoidal.tensorHom h' l')).functor.map
        (appIso (tensorSquare Z h l) (V.box.pure x y)).hom := by
    have h₂ := congrArg (fun t : V.monoidal.tensorHom (image (linear Z) (h ≫ h'))
      (image (linear Z) (l ≫ l')) ≫ tensorFunctor Z a'' b'' ⟶ tensorFunctor Z a b ≫
        image (linear Z) (B.monoidal.tensorHom h l) ≫
          image (linear Z) (B.monoidal.tensorHom h' l') => NatTrans.app t (V.box.pure x y)) h₀
    have h₃ : u ≫ 𝟙 _ ≫ (appIso (tensorSquare Z h' l') ((V.monoidal.tensorHom (image (linear Z) h)
        (image (linear Z) l)).functor.obj (V.box.pure x y))).hom ≫ 𝟙 _ ≫
      (image (linear Z) (B.monoidal.tensorHom h' l')).functor.map
        (appIso (tensorSquare Z h l) (V.box.pure x y)).hom ≫ 𝟙 _ =
      u ≫ (appIso (tensorSquare Z h' l') ((V.monoidal.tensorHom (image (linear Z) h)
        (image (linear Z) l)).functor.obj (V.box.pure x y))).hom ≫
      (image (linear Z) (B.monoidal.tensorHom h' l')).functor.map
        (appIso (tensorSquare Z h l) (V.box.pure x y)).hom := by
      simp only [Category.id_comp, Category.comp_id]
    exact h₂.trans h₃
  have h₃ : (image (linear Z) (B.monoidal.tensorHom h' l')).functor.map
        ((tensorFunctor Z a' b').functor.map (V.box.mapPure (image (linear Z) h)
          (image (linear Z) l) x y).hom) ≫ (appIso (tensorSquare Z h' l') _).inv =
      (appIso (tensorSquare Z h' l') _).inv ≫ (tensorFunctor Z a'' b'').functor.map
        ((V.monoidal.tensorHom (image (linear Z) h') (image (linear Z) l')).functor.map
          (V.box.mapPure (image (linear Z) h) (image (linear Z) l) x y).hom) :=
    NatTrans.naturality (tensorSquare Z h' l').inv _
  have h₄ := V.box.boxMap_map₂ t.hom s.hom x y
  have h₅ := V.box.boxMap_comp (image (linear Z) h) (image (linear Z) h') (image (linear Z) l)
    (image (linear Z) l') x y
  have h₆ : u ≫ T.functor.map ((V.monoidal.tensorHom (image (linear Z) h')
      (image (linear Z) l')).functor.map (V.box.mapPure (image (linear Z) h)
        (image (linear Z) l) x y).hom) ≫ T.functor.map (V.box.mapPure (image (linear Z) h')
          (image (linear Z) l') _ _).hom =
      T.functor.map (V.box.mapPure (image (linear Z) (h ≫ h')) (image (linear Z) (l ≫ l'))
          x y).hom ≫
        T.functor.map (V.box.pureHom (NatTrans.app t.hom x) (NatTrans.app s.hom y)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg T.functor.map (Eq.trans ?_ h₄)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (congrArg (_ ≫ ·) h₅.symm).trans ?_
    exact Iso.inv_hom_id_assoc (appIso (tensorator V.monoidal.tensor (image (linear Z) h)
      (image (linear Z) h') (image (linear Z) l) (image (linear Z) l')) (V.box.pure x y)) _
  have h₇ : (pointComp (linear Z) (ext Z x y) (B.monoidal.tensorHom h l)
      (B.monoidal.tensorHom h' l')).hom = cell (linear Z) (ext Z x y)
        (tensorator B.monoidal.tensor h h' l l').hom ≫
          (appIso (tensorSquare Z (h ≫ h') (l ≫ l')) (V.box.pure x y)).inv ≫ u ≫
            (appIso (tensorSquare Z h' l') _).hom ≫
              (image (linear Z) (B.monoidal.tensorHom h' l')).functor.map
                (appIso (tensorSquare Z h l) (V.box.pure x y)).hom := by
    rw [← h₁]
    simp [← cell_comp_assoc, cell_id]
  rw [h₇]
  simp only [extMap, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  refine congrArg (cell (linear Z) (ext Z x y) (tensorator B.monoidal.tensor h h' l l').hom ≫
    (appIso (tensorSquare Z (h ≫ h') (l ≫ l')) (V.box.pure x y)).inv ≫ ·) ?_
  refine Eq.trans ?_ h₆
  refine congrArg (u ≫ ·) ?_
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc ((image (linear Z) _).functor.map _), h₃, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The image of an exterior product under the braiding. -/
def extBraid (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (image (linear Z) (B.symmetric.braiding.bApp a b)).functor.obj (ext Z x y) ≅ ext Z y x :=
  let u : V.symmetric.braiding.bApp ((linear Z).obj a) ((linear Z).obj b) ≫ tensorFunctor Z b a ≅
    tensorFunctor Z a b ≫ image (linear Z) (B.symmetric.braiding.bApp a b) := Z.u a b
  (appIso u (V.box.pure x y)).symm ≪≫ (tensorFunctor Z b a).functor.mapIso (V.braidPure x y)

/-- The image of an exterior product of three objects under the associator. -/
def extAssoc (x : (linear Z).obj a) (y : (linear Z).obj b) (z : (linear Z).obj c) :
    (image (linear Z) (B.monoidal.assocApp a b c)).functor.obj (ext Z (ext Z x y) z) ≅
      ext Z x (ext Z y z) :=
  let ω : V.monoidal.tensorHom (tensorFunctor Z a b) (𝟙 ((linear Z).obj c)) ≫
      tensorFunctor Z (B.monoidal.tensorObj a b) c ≫ image (linear Z) (B.monoidal.assocApp a b c) ≅
    V.monoidal.assocApp ((linear Z).obj a) ((linear Z).obj b) ((linear Z).obj c) ≫
      V.monoidal.tensorHom (𝟙 ((linear Z).obj a)) (tensorFunctor Z b c) ≫
        tensorFunctor Z a (B.monoidal.tensorObj b c) := Z.ω a b c
  (image (linear Z) (B.monoidal.assocApp a b c)).functor.mapIso
      ((tensorFunctor Z (B.monoidal.tensorObj a b) c).functor.mapIso
        (V.box.mapPure (tensorFunctor Z a b) (𝟙 _) (V.box.pure x y) z).symm) ≪≫
    appIso ω (V.box.pure (V.box.pure x y) z) ≪≫
    (tensorFunctor Z a (B.monoidal.tensorObj b c)).functor.mapIso
      ((V.monoidal.tensorHom (𝟙 ((linear Z).obj a)) (tensorFunctor Z b c)).functor.mapIso
          (V.assocPure x y z) ≪≫
        V.box.mapPure (𝟙 _) (tensorFunctor Z b c) x (V.box.pure y z))

end StatementNotions.Functional
