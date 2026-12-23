/-
Symmetric monoidal transformations and exterior products.
-/
import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.StatementNotions.Functional.Diagonal

/-!
# Exterior products under a transformation

A symmetric monoidal transformation `θ` between homomorphisms to linear categories takes the
exterior product of two objects to the exterior product of their images, and the generator to the
generator.  Together with the naturality of `θ` in 1-cells, these identifications are compatible
with the whole structure of exterior products.

## Main definitions

* `StatementNotions.Functional.transMap`: the naturality of a transformation at an object.
* `StatementNotions.Functional.transExt`: the image of an exterior product.
* `StatementNotions.Functional.transOne`: the image of the generator.

## Main results

* `StatementNotions.Functional.transMap_comp`, `StatementNotions.Functional.transMap_id`: composites
  and identities of 1-cells.
* `StatementNotions.Functional.transExt_extMap`: tensor products of 1-cells.
* `StatementNotions.Functional.transExt_extAssoc`, `StatementNotions.Functional.transExt_extBraid`,
  `StatementNotions.Functional.transExt_extUnit`: the associator, the braiding and the left unitor.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {Z Z' : SymmetricMonoidalHomomorphism B V.toSymMonBicat}
  (θ : SymmetricMonoidalTransformation Z Z') {a b c a' b' : B.carrier}

/-- The functor of a transformation at an object. -/
abbrev component (a : B.carrier) : (linear Z).obj a ⟶ (linear Z').obj a := θ.app a

/-- The naturality of a transformation at an object. -/
def transMap (h : a ⟶ a') (x : (linear Z).obj a) :
    (component θ a').functor.obj ((image (linear Z) h).functor.obj x) ≅
      (image (linear Z') h).functor.obj ((component θ a).functor.obj x) :=
  let n : image (linear Z) h ≫ component θ a' ≅ component θ a ≫ image (linear Z') h :=
    θ.naturality h
  appIso n x

/-- The tensor square of a transformation. -/
abbrev transSquare (a b : B.carrier) :
    V.monoidal.tensorHom (component θ a) (component θ b) ≫ tensorFunctor Z' a b ≅
      tensorFunctor Z a b ≫ component θ (B.monoidal.tensorObj a b) :=
  θ.tensorMod a b

/-- A transformation takes exterior products to exterior products. -/
def transExt (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (component θ (B.monoidal.tensorObj a b)).functor.obj (ext Z x y) ≅
      ext Z' ((component θ a).functor.obj x) ((component θ b).functor.obj y) :=
  (appIso (transSquare θ a b) (V.box.pure x y)).symm ≪≫
    (tensorFunctor Z' a b).functor.mapIso (V.box.mapPure (component θ a) (component θ b) x y)

/-- A transformation takes the generator to the generator. -/
def transOne : (component θ B.monoidal.tensorUnit.unit).functor.obj (generator Z) ≅ generator Z' :=
  let ι : V.monoidal.tensorUnit.unit ⟶ (linear Z).obj B.monoidal.tensorUnit.unit := Z.ι.hom
  let ι' : V.monoidal.tensorUnit.unit ⟶ (linear Z').obj B.monoidal.tensorUnit.unit := Z'.ι.hom
  let m : ι ≫ component θ B.monoidal.tensorUnit.unit ≅ ι' := θ.unitMod
  appIso m V.unitObj

/-- The naturality of a transformation is natural in the object. -/
@[reassoc]
theorem map_transMap (h : a ⟶ a') {x x' : (linear Z).obj a} (φ : x ⟶ x') :
    (component θ a').functor.map ((image (linear Z) h).functor.map φ) ≫ (transMap θ h x').hom =
      (transMap θ h x).hom ≫
        (image (linear Z') h).functor.map ((component θ a).functor.map φ) :=
  let n : image (linear Z) h ≫ component θ a' ≅ component θ a ≫ image (linear Z') h :=
    θ.naturality h
  NatTrans.naturality n.hom φ

/-- The naturality of a transformation is natural in the 1-cell. -/
theorem transMap_cell {h h' : a ⟶ a'} (γ : h ⟶ h') (x : (linear Z).obj a) :
    (component θ a').functor.map (cell (linear Z) x γ) ≫ (transMap θ h' x).hom =
      (transMap θ h x).hom ≫ cell (linear Z') ((component θ a).functor.obj x) γ :=
  congrArg (fun t : image (linear Z) h ≫ component θ a' ⟶ component θ a ≫ image (linear Z') h' =>
    NatTrans.app t x) (θ.naturality_naturality γ)

/-- The naturality of a transformation at a composite of 1-cells. -/
theorem transMap_comp (f : a ⟶ b) (h : b ⟶ c) (x : (linear Z).obj a) :
    (component θ c).functor.map (pointComp (linear Z) x f h).hom ≫
        (transMap θ h ((image (linear Z) f).functor.obj x)).hom ≫
          (image (linear Z') h).functor.map (transMap θ f x).hom =
      (transMap θ (f ≫ h) x).hom ≫
        (pointComp (linear Z') ((component θ a).functor.obj x) f h).hom := by
  have h₁ := congrArg (fun t : image (linear Z) (f ≫ h) ≫ component θ c ⟶
    component θ a ≫ image (linear Z') f ≫ image (linear Z') h => NatTrans.app t x)
      (θ.naturality_comp f h)
  have h₂ : (transMap θ (f ≫ h) x).hom ≫
      (pointComp (linear Z') ((component θ a).functor.obj x) f h).hom =
    (component θ c).functor.map (pointComp (linear Z) x f h).hom ≫ 𝟙 _ ≫
      (transMap θ h ((image (linear Z) f).functor.obj x)).hom ≫ 𝟙 _ ≫
        (image (linear Z') h).functor.map (transMap θ f x).hom ≫ 𝟙 _ := h₁
  simpa only [Category.id_comp, Category.comp_id] using h₂.symm

/-- The naturality of a transformation at an identity. -/
theorem transMap_id (x : (linear Z).obj a) :
    (component θ a).functor.map (unitIso Z x).hom =
      (transMap θ (𝟙 a) x).hom ≫ (unitIso Z' ((component θ a).functor.obj x)).hom := by
  have h₁ := congrArg (fun t : image (linear Z) (𝟙 a) ≫ component θ a ⟶
    component θ a ≫ 𝟙 _ => NatTrans.app t x) (θ.naturality_id a)
  have h₂ : (transMap θ (𝟙 a) x).hom ≫ (unitIso Z' ((component θ a).functor.obj x)).hom =
    (component θ a).functor.map (unitIso Z x).hom ≫ 𝟙 _ ≫ 𝟙 _ := h₁
  simpa only [Category.comp_id] using h₂.symm

/-- The image of an exterior product is natural in the two objects. -/
theorem map_transExt {x x' : (linear Z).obj a} {y y' : (linear Z).obj b} (f : x ⟶ x')
    (g : y ⟶ y') :
    (component θ (B.monoidal.tensorObj a b)).functor.map (extHom Z f g) ≫
        (transExt θ x' y').hom =
      (transExt θ x y).hom ≫
        extHom Z' ((component θ a).functor.map f) ((component θ b).functor.map g) := by
  have h₁ := NatTrans.naturality (transSquare θ a b).inv (V.box.pureHom f g)
  have h₂ := congrArg (tensorFunctor Z' a b).functor.map
    (V.mapPure_natural (component θ a) (component θ b) f g)
  simp only [Functor.map_comp] at h₂
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- The diagram that proves the compatibility with tensor products of 1-cells. -/
theorem ext_chase {C : Type*} [Category C] {O₀ O₁ O₂ O₃ O₄ O₅ O₆ P₁ P₂ P₃ P₄ : C} (q : O₀ ≅ O₁)
    (s : O₁ ≅ O₂) (m : O₁ ⟶ O₃) (q' : O₄ ≅ O₃) (e : O₄ ⟶ O₅) (n : O₀ ⟶ O₄) (t : O₂ ⟶ O₆)
    (r : P₁ ≅ O₆) (μ : P₁ ⟶ P₂) (s' : P₃ ≅ P₂) (e' : P₃ ⟶ O₅) (ν : O₀ ⟶ P₄) (σ : P₄ ⟶ P₁)
    (κ : P₄ ⟶ P₃) (h₁ : n ≫ q'.hom = q.hom ≫ m) (h₂ : q.hom ≫ s.hom ≫ t = ν ≫ σ ≫ r.hom)
    (h₃ : κ ≫ s'.hom = σ ≫ μ) (h₄ : n ≫ e = ν ≫ κ ≫ e') :
    (s.inv ≫ m) ≫ q'.inv ≫ e = t ≫ (r.inv ≫ μ) ≫ s'.inv ≫ e' := by
  rw [← cancel_epi (q ≪≫ s).hom]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h₁, Iso.hom_inv_id_assoc, reassoc_of% h₂, Iso.hom_inv_id_assoc,
    ← reassoc_of% h₃, Iso.hom_inv_id_assoc, h₄]

/-- **The images of exterior products are compatible with tensor products of 1-cells.** -/
theorem transExt_extMap (h : a ⟶ a') (l : b ⟶ b') (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (component θ (B.monoidal.tensorObj a' b')).functor.map (extMap Z h l x y).hom ≫
        (transExt θ ((image (linear Z) h).functor.obj x) ((image (linear Z) l).functor.obj y)).hom ≫
          extHom Z' (transMap θ h x).hom (transMap θ l y).hom =
      (transMap θ (B.monoidal.tensorHom h l) (ext Z x y)).hom ≫
        (image (linear Z') (B.monoidal.tensorHom h l)).functor.map (transExt θ x y).hom ≫
          (extMap Z' h l ((component θ a).functor.obj x) ((component θ b).functor.obj y)).hom := by
  let p := V.box.pure x y
  let T := V.monoidal.tensorHom (image (linear Z) h) (image (linear Z) l)
  let T' := V.monoidal.tensorHom (component θ a) (component θ b)
  let σ : image (linear Z) h ≫ component θ a' ≅ component θ a ≫ image (linear Z') h :=
    θ.naturality h
  let τ : image (linear Z) l ≫ component θ b' ≅ component θ b ≫ image (linear Z') l :=
    θ.naturality l
  let m := (V.box.mapPure (image (linear Z) h) (image (linear Z) l) x y).hom
  let μ := (V.box.mapPure (component θ a) (component θ b) x y).hom
  have h₁ := NatTrans.naturality (transSquare θ a' b').hom m
  have h₂ : (appIso (transSquare θ a' b') (T.functor.obj p)).hom ≫
      (component θ (B.monoidal.tensorObj a' b')).functor.map
        (appIso (tensorSquare Z h l) p).hom ≫
          (transMap θ (B.monoidal.tensorHom h l) (ext Z x y)).hom =
      (tensorFunctor Z' a' b').functor.map (appIso (V.monoidal.tensorNat σ τ) p).hom ≫
        (appIso (tensorSquare Z' h l) (T'.functor.obj p)).hom ≫
          (image (linear Z') (B.monoidal.tensorHom h l)).functor.map
            (appIso (transSquare θ a b) p).hom := by
    have h₃ := congrArg (fun t : T ≫ V.monoidal.tensorHom (component θ a') (component θ b') ≫
      tensorFunctor Z' a' b' ⟶ (tensorFunctor Z a b ≫ component θ (B.monoidal.tensorObj a b)) ≫
        image (linear Z') (B.monoidal.tensorHom h l) => NatTrans.app t p)
          (θ.tensorMod_naturality h l)
    have h₄ : (appIso (transSquare θ a' b') (T.functor.obj p)).hom ≫ 𝟙 _ ≫
        (component θ (B.monoidal.tensorObj a' b')).functor.map
          (appIso (tensorSquare Z h l) p).hom ≫ 𝟙 _ ≫
            (transMap θ (B.monoidal.tensorHom h l) (ext Z x y)).hom ≫ 𝟙 _ =
        (𝟙 _ ≫ (tensorFunctor Z' a' b').functor.map (appIso (V.monoidal.tensorNat σ τ) p).hom ≫
          𝟙 _ ≫ (appIso (tensorSquare Z' h l) (T'.functor.obj p)).hom ≫ 𝟙 _) ≫
            (image (linear Z') (B.monoidal.tensorHom h l)).functor.map
              (appIso (transSquare θ a b) p).hom := h₃
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h₄
  have h₃ := NatTrans.naturality (tensorSquare Z' h l).hom μ
  have h₄ := congrArg (tensorFunctor Z' a' b').functor.map (tensorNat_pure V σ τ x y)
  simp only [Functor.map_comp] at h₄
  have h₅ := ext_chase (appIso (transSquare θ a' b') (T.functor.obj p))
    ((component θ (B.monoidal.tensorObj a' b')).functor.mapIso (appIso (tensorSquare Z h l) p))
    _ (appIso (transSquare θ a' b') _) _ _ _
    ((image (linear Z') (B.monoidal.tensorHom h l)).functor.mapIso (appIso (transSquare θ a b) p))
    _ (appIso (tensorSquare Z' h l) _) _ _ _ _ h₁ h₂ h₃ h₄
  refine Eq.trans ?_ (h₅.trans ?_)
  · refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  · exact congrArg (fun t => _ ≫ t ≫ _) (Functor.map_comp _ _ _).symm

section Paste

variable {m n m' n' : FinSemisimpleLinCat.{w, v, u} k} {u : m ⟶ m'} {v : n ⟶ n'}
  {f : m ⟶ (linear Z).obj a} {g : n ⟶ (linear Z).obj b} {f' : m' ⟶ (linear Z').obj a}
  {g' : n' ⟶ (linear Z').obj b} (σ : u ≫ f' ≅ f ≫ component θ a) (τ : v ≫ g' ≅ g ≫ component θ b)

/-- The tensor square of a transformation after a tensor product of squares. -/
def transPaste : V.monoidal.tensorHom u v ≫ V.monoidal.tensorHom f' g' ≫ tensorFunctor Z' a b ≅
    (V.monoidal.tensorHom f g ≫ tensorFunctor Z a b) ≫ component θ (B.monoidal.tensorObj a b) :=
  pasteNat (V.monoidal.tensorNat σ τ) (transSquare θ a b)

/-- The component of the pasted square. -/
theorem app_transPaste (p : V.monoidal.tensorObj m n) :
    (appIso (transPaste θ σ τ) p).hom =
      (tensorFunctor Z' a b).functor.map (appIso (V.monoidal.tensorNat σ τ) p).hom ≫
        (appIso (transSquare θ a b) ((V.monoidal.tensorHom f g).functor.obj p)).hom := by
  have h₁ : (appIso (transPaste θ σ τ) p).hom = 𝟙 _ ≫ (tensorFunctor Z' a b).functor.map
    (appIso (V.monoidal.tensorNat σ τ) p).hom ≫ 𝟙 _ ≫ (appIso (transSquare θ a b)
      ((V.monoidal.tensorHom f g).functor.obj p)).hom ≫ 𝟙 _ := rfl
  simpa only [Category.id_comp, Category.comp_id] using h₁

/-- The pasted square at a pure tensor, followed by identifications of the images. -/
theorem transPaste_transExt {x : m} {y : n} {x' : m'} {y' : n'} (ξ : u.functor.obj x ⟶ x')
    (ζ : v.functor.obj y ⟶ y')
    {φ : (component θ a).functor.obj (f.functor.obj x) ⟶ f'.functor.obj x'}
    {ψ : (component θ b).functor.obj (g.functor.obj y) ⟶ g'.functor.obj y'}
    (hφ : (appIso σ x).hom ≫ φ = f'.functor.map ξ) (hψ : (appIso τ y).hom ≫ ψ = g'.functor.map ζ) :
    (appIso (transPaste θ σ τ) (V.box.pure x y)).hom ≫
        (component θ (B.monoidal.tensorObj a b)).functor.map
          ((tensorFunctor Z a b).functor.map (V.box.mapPure f g x y).hom) ≫
            (transExt θ (f.functor.obj x) (g.functor.obj y)).hom ≫ extHom Z' φ ψ =
      (tensorFunctor Z' a b).functor.map ((V.monoidal.tensorHom f' g').functor.map
          ((V.box.mapPure u v x y).hom ≫ V.box.pureHom ξ ζ)) ≫
        (tensorFunctor Z' a b).functor.map (V.box.mapPure f' g' x' y').hom := by
  have h₁ := congrArg (tensorFunctor Z' a b).functor.map (tensorNat_pure V σ τ x y)
  have h₂ := NatTrans.naturality (transSquare θ a b).hom (V.box.mapPure f g x y).hom
  have h₃ : extHom Z' (appIso σ x).hom (appIso τ y).hom ≫ extHom Z' φ ψ =
      extHom Z' (f'.functor.map ξ) (g'.functor.map ζ) := by
    rw [← extHom_comp, hφ, hψ]
  have h₄ := congrArg (tensorFunctor Z' a b).functor.map (V.mapPure_natural f' g' ξ ζ)
  have h₅ : (appIso (transPaste θ σ τ) (V.box.pure x y)).hom ≫
      (component θ (B.monoidal.tensorObj a b)).functor.map
        ((tensorFunctor Z a b).functor.map (V.box.mapPure f g x y).hom) ≫
          (transExt θ (f.functor.obj x) (g.functor.obj y)).hom =
      (tensorFunctor Z' a b).functor.map ((V.monoidal.tensorHom f' g').functor.map
          (V.box.mapPure u v x y).hom) ≫
        (tensorFunctor Z' a b).functor.map (V.box.mapPure f' g' _ _).hom ≫
          extHom Z' (appIso σ x).hom (appIso τ y).hom := by
    simp only [Functor.map_comp] at h₁
    refine Eq.trans ?_ h₁.symm
    rw [app_transPaste, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact Iso.hom_inv_id_assoc (appIso (transSquare θ a b) _) _
  have h₆ := congrArg (· ≫ extHom Z' φ ψ) h₅
  simp only [Category.assoc, h₃] at h₆
  simp only [Functor.map_comp, Category.assoc] at h₄ ⊢
  exact h₆.trans (congrArg (_ ≫ ·) h₄.symm)

end Paste

/-- **The images of exterior products are compatible with the associator.** -/
theorem transExt_extAssoc (x : (linear Z).obj a) (y : (linear Z).obj b) (z : (linear Z).obj c) :
    (component θ (B.monoidal.tensorObj a (B.monoidal.tensorObj b c))).functor.map
        (extAssoc Z x y z).hom ≫ (transExt θ x (ext Z y z)).hom ≫
          extHom Z' (𝟙 _) (transExt θ y z).hom =
      (transMap θ (B.monoidal.assocApp a b c) (ext Z (ext Z x y) z)).hom ≫
        (image (linear Z') (B.monoidal.assocApp a b c)).functor.map
          ((transExt θ (ext Z x y) z).hom ≫ extHom Z' (transExt θ x y).hom (𝟙 _)) ≫
            (extAssoc Z' ((component θ a).functor.obj x) ((component θ b).functor.obj y)
              ((component θ c).functor.obj z)).hom := by
  let T := V.monoidal.tensorHom (V.monoidal.tensorHom (component θ a) (component θ b))
    (component θ c)
  let N := V.monoidal.assocNat (component θ a) (component θ b) (component θ c)
  let p := V.box.pure (V.box.pure x y) z
  let σ := transPaste θ (transSquare θ a b) (idNat (component θ c))
  let σ' := transPaste θ (idNat (component θ a)) (transSquare θ b c)
  have h₁ := V.assocPure_map (component θ a) (component θ b) (component θ c) x y z
  have h₂ := transPaste_transExt θ (transSquare θ a b) (idNat (component θ c))
    (V.box.mapPure (component θ a) (component θ b) x y).hom
    (𝟙 ((component θ c).functor.obj z)) (φ := (transExt θ x y).hom) (ψ := 𝟙 _)
    (Iso.hom_inv_id_assoc (appIso (transSquare θ a b) _) _)
    ((Category.comp_id _).trans (Category.comp_id (𝟙 _)))
  have h₃ := transPaste_transExt θ (idNat (component θ a)) (transSquare θ b c)
    (𝟙 ((component θ a).functor.obj x))
    (V.box.mapPure (component θ b) (component θ c) y z).hom
    (φ := 𝟙 _) (ψ := (transExt θ y z).hom)
    ((Category.comp_id _).trans (Category.comp_id (𝟙 _)))
    (Iso.hom_inv_id_assoc (appIso (transSquare θ b c) _) _)
  let χR := V.monoidal.tensorHom (𝟙 ((linear Z').obj a)) (tensorFunctor Z' b c) ≫
    tensorFunctor Z' a (B.monoidal.tensorObj b c)
  let q : (linear Z).obj (B.monoidal.tensorObj (B.monoidal.tensorObj a b) c) :=
    (tensorFunctor Z (B.monoidal.tensorObj a b) c).functor.obj
      ((V.monoidal.tensorHom (tensorFunctor Z a b) (𝟙 _)).functor.obj p)
  have h₄ : (appIso (assocCell Z' a b c) (T.functor.obj p)).hom ≫
      χR.functor.map (appIso N p).hom ≫
      (appIso σ' ((V.monoidal.assocApp _ _ _).functor.obj p)).hom =
      (image (linear Z') (B.monoidal.assocApp a b c)).functor.map (appIso σ p).hom ≫
        (transMap θ (B.monoidal.assocApp a b c) q).inv ≫
          (component θ (B.monoidal.tensorObj a (B.monoidal.tensorObj b c))).functor.map
            (appIso (assocCell Z a b c) p).hom := by
    have h₅ := congrArg (fun t : T ≫ V.monoidal.assocApp _ _ _ ≫
        V.monoidal.tensorHom (𝟙 _) (tensorFunctor Z' b c) ≫ tensorFunctor Z' a _ ⟶
      ((V.monoidal.tensorHom (tensorFunctor Z a b) (𝟙 _) ≫ tensorFunctor Z _ c) ≫
        image (linear Z) (B.monoidal.assocApp a b c)) ≫
          component θ (B.monoidal.tensorObj a (B.monoidal.tensorObj b c)) => NatTrans.app t p)
      (θ.toMonoidalTransformationData.mbta1_iff_assocCube.1 θ.mbta1 a b c)
    have h₆ : ((appIso (assocCell Z' a b c) (T.functor.obj p)).inv ≫ 𝟙 _) ≫ 𝟙 _ ≫
        (image (linear Z') (B.monoidal.assocApp a b c)).functor.map (appIso σ p).hom ≫ 𝟙 _ ≫
          (transMap θ (B.monoidal.assocApp a b c) q).inv ≫ 𝟙 _ =
        (𝟙 _ ≫ χR.functor.map (appIso N p).hom ≫ 𝟙 _ ≫
          (appIso σ' ((V.monoidal.assocApp _ _ _).functor.obj p)).hom ≫ 𝟙 _) ≫
          (component θ (B.monoidal.tensorObj a (B.monoidal.tensorObj b c))).functor.map
            ((appIso (assocCell Z a b c) p).inv ≫ 𝟙 _) := h₅
    simp only [Category.id_comp, Category.comp_id, Category.assoc] at h₆
    have aux {C : Type _} [Category C] {O P Q R : C} (i : O ≅ P) (j : Q ≅ R) {f : O ⟶ R}
        {g : P ⟶ Q} (h : i.inv ≫ f = g ≫ j.hom) : i.hom ≫ g = f ≫ j.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← h, Iso.hom_inv_id_assoc]
    have h₇ := aux (appIso (assocCell Z' a b c) (T.functor.obj p))
      ((component θ (B.monoidal.tensorObj a (B.monoidal.tensorObj b c))).functor.mapIso
        (appIso (assocCell Z a b c) p).symm) (h₆.trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).trans (h₇.trans
      (Category.assoc _ _ _)))
  have h₅ := NatTrans.naturality (assocCell Z' a b c).hom
    ((V.box.mapPure (V.monoidal.tensorHom (component θ a) (component θ b))
      (component θ c) (V.box.pure x y) z).hom ≫ V.box.pureHom
        (V.box.mapPure (component θ a) (component θ b) x y).hom (𝟙 _))
  have h₆ := NatTrans.naturality σ'.hom (V.assocPure x y z).hom
  let i := (tensorFunctor Z (B.monoidal.tensorObj a b) c).functor.mapIso
    (V.box.mapPure (tensorFunctor Z a b) (𝟙 _) (V.box.pure x y) z)
  let ν : image (linear Z) (B.monoidal.assocApp a b c) ≫
      component θ (B.monoidal.tensorObj a (B.monoidal.tensorObj b c)) ≅
    component θ (B.monoidal.tensorObj (B.monoidal.tensorObj a b) c) ≫
      image (linear Z') (B.monoidal.assocApp a b c) := θ.naturality (B.monoidal.assocApp a b c)
  have h₇ := NatTrans.naturality ν.inv i.hom
  let i' := (tensorFunctor Z' (B.monoidal.tensorObj a b) c).functor.mapIso
    (V.box.mapPure (tensorFunctor Z' a b) (𝟙 _) (V.box.pure ((component θ a).functor.obj x)
      ((component θ b).functor.obj y)) ((component θ c).functor.obj z))
  have h₈ := map_comp_comp χR.functor h₁
  have h₉ := map_comp_comp (image (linear Z') (B.monoidal.assocApp a b c)).functor h₂
  have := assoc_chase
    ((image (linear Z') (B.monoidal.assocApp a b c)).functor.mapIso (appIso σ p))
    ((image (linear Z') (B.monoidal.assocApp a b c)).functor.mapIso
      ((component θ (B.monoidal.tensorObj (B.monoidal.tensorObj a b) c)).functor.mapIso i))
    _ _ ((image (linear Z') (B.monoidal.assocApp a b c)).functor.mapIso i')
    _ _ _ _ _ _ _ _ _ _ ((component θ
      (B.monoidal.tensorObj a (B.monoidal.tensorObj b c))).functor.mapIso
        ((image (linear Z) (B.monoidal.assocApp a b c)).functor.mapIso i)) _ _ _ _ _ _
    h₈.symm h₉ h₃ h₄ h₅ h₇ h₆.symm
  rw [← Iso.inv_comp_eq, extAssoc_hom, extAssoc_hom]
  simp only [Functor.map_comp] at this ⊢
  exact this.symm

/-- **The images of exterior products are compatible with the braiding.** -/
theorem transExt_extBraid (x : (linear Z).obj a) (y : (linear Z).obj b) :
    (component θ (B.monoidal.tensorObj b a)).functor.map (extBraid Z x y).hom ≫
        (transExt θ y x).hom =
      (transMap θ (B.symmetric.braiding.bApp a b) (ext Z x y)).hom ≫
        (image (linear Z') (B.symmetric.braiding.bApp a b)).functor.map (transExt θ x y).hom ≫
          (extBraid Z' ((component θ a).functor.obj x) ((component θ b).functor.obj y)).hom := by
  let p := V.box.pure x y
  let T := V.monoidal.tensorHom (component θ a) (component θ b)
  let N := V.symmetric.braiding.bNat (component θ a) (component θ b)
  have h₁ := V.braidPure_map (component θ a) (component θ b) x y
  have h₂ := NatTrans.naturality (braidCell Z' a b).hom
    (V.box.mapPure (component θ a) (component θ b) x y).hom
  have h₃ := NatTrans.naturality (transSquare θ b a).hom (V.braidPure x y).hom
  have h₄ : (appIso (braidCell Z' a b) (T.functor.obj p)).hom ≫
      (image (linear Z') (B.symmetric.braiding.bApp a b)).functor.map
        (appIso (transSquare θ a b) p).hom ≫
          (transMap θ (B.symmetric.braiding.bApp a b) (ext Z x y)).inv =
      (tensorFunctor Z' b a).functor.map (appIso N p).hom ≫
        (appIso (transSquare θ b a) ((V.symmetric.braiding.bApp _ _).functor.obj p)).hom ≫
          (component θ (B.monoidal.tensorObj b a)).functor.map
            (appIso (braidCell Z a b) p).hom := by
    have h₅ := congrArg (fun t : T ≫ V.symmetric.braiding.bApp _ _ ≫ tensorFunctor Z' b a ⟶
      tensorFunctor Z a b ≫ image (linear Z) (B.symmetric.braiding.bApp a b) ≫
        component θ (B.monoidal.tensorObj b a) => NatTrans.app t p) (θ.bta1 a b)
    have h₆ : (appIso (braidCell Z' a b) (T.functor.obj p)).hom ≫ 𝟙 _ ≫
        (image (linear Z') (B.symmetric.braiding.bApp a b)).functor.map
          (appIso (transSquare θ a b) p).hom ≫ 𝟙 _ ≫
            (transMap θ (B.symmetric.braiding.bApp a b) (ext Z x y)).inv =
        𝟙 _ ≫ (tensorFunctor Z' b a).functor.map (appIso N p).hom ≫ 𝟙 _ ≫
          (appIso (transSquare θ b a) ((V.symmetric.braiding.bApp _ _).functor.obj p)).hom ≫
            𝟙 _ ≫ (component θ (B.monoidal.tensorObj b a)).functor.map
              (appIso (braidCell Z a b) p).hom ≫ 𝟙 _ := h₅
    simpa only [Category.id_comp, Category.comp_id] using h₆
  have h₅ := congrArg (tensorFunctor Z' b a).functor.map h₁
  simp only [Functor.map_comp] at h₅
  have h₆ := braid_chase
    ((image (linear Z') (B.symmetric.braiding.bApp a b)).functor.mapIso
      (appIso (transSquare θ a b) p)) _ (appIso (braidCell Z' a b) _)
    ((tensorFunctor Z' b a).functor.map (V.braidPure _ _).hom)
    (appIso (braidCell Z' a b) (T.functor.obj p))
    _ _ _ _ (appIso (transSquare θ b a) ((V.symmetric.braiding.bApp _ _).functor.obj p))
    ((component θ (B.monoidal.tensorObj b a)).functor.mapIso (appIso (braidCell Z a b) p)) _ _
    (appIso (transSquare θ b a) (V.box.pure y x)) h₂ h₅ h₄ h₃
  rw [← Iso.inv_comp_eq]
  refine Eq.trans ?_ (h₆.symm.trans ?_)
  · exact congrArg (fun t => _ ≫ t ≫ _) (Functor.map_comp _ _ _)
  · exact congrArg (· ≫ _) (Functor.map_comp _ _ _).symm

/-- The diagram that proves the compatibility with the left unitor. -/
theorem unit_chase {C : Type*} [Category C] {O₀ O₁ O₂ O₃ O₄ P₀ P₁ Q₀ Q₁ Q₂ R : C} (g : P₀ ≅ O₀)
    (W : O₀ ≅ O₁) (i : O₁ ≅ O₂) (e : O₂ ⟶ O₃) (m : O₀ ⟶ O₄) (j : O₄ ≅ O₃) (w : P₀ ⟶ P₁)
    (g' : P₁ ≅ O₄) (l' : P₁ ⟶ R) (n : P₀ ⟶ Q₀) (g₀ : Q₀ ≅ Q₁) (i₀ : Q₁ ≅ Q₂) (l : Q₀ ⟶ R)
    (ν : O₁ ⟶ Q₁) (ν' : O₂ ⟶ Q₂) (h₁ : W.hom ≫ i.hom ≫ e = m ≫ j.hom)
    (h₂ : w ≫ g'.hom = g.hom ≫ m) (h₃ : g.hom ≫ W.hom ≫ ν = n ≫ g₀.hom)
    (h₄ : i.hom ≫ ν' = ν ≫ i₀.hom) (h₅ : n ≫ l = w ≫ l') :
    ν' ≫ i₀.inv ≫ g₀.inv ≫ l = e ≫ j.inv ≫ g'.inv ≫ l' := by
  rw [← cancel_epi (g ≪≫ W ≪≫ i).hom]
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h₄, Iso.hom_inv_id_assoc, reassoc_of% h₃, Iso.hom_inv_id_assoc, h₅,
    reassoc_of% h₁, Iso.hom_inv_id_assoc, ← reassoc_of% h₂, Iso.hom_inv_id_assoc]

/-- **The images of exterior products are compatible with the left unitor.** -/
theorem transExt_extUnit (x : (linear Z).obj a) :
    (component θ a).functor.map (extUnit Z x).hom =
      (transMap θ (B.monoidal.tensorUnit.lApp a) (ext Z (generator Z) x)).hom ≫
        (image (linear Z') (B.monoidal.tensorUnit.lApp a)).functor.map
          ((transExt θ (generator Z) x).hom ≫ extHom Z' (transOne θ).hom (𝟙 _)) ≫
            (extUnit Z' ((component θ a).functor.obj x)).hom := by
  let I := V.monoidal.tensorUnit.unit
  let I' := B.monoidal.tensorUnit.unit
  let l := B.monoidal.tensorUnit.lApp a
  let ι : I ⟶ (linear Z).obj I' := Z.ι.hom
  let ι' : I ⟶ (linear Z').obj I' := Z'.ι.hom
  let μ : ι ≫ component θ I' ≅ ι' := θ.unitMod
  let p := V.box.pure V.unitObj x
  let T := V.monoidal.tensorHom (𝟙 I) (component θ a)
  let γ : V.monoidal.tensorUnit.lApp ((linear Z).obj a) ≅
      V.monoidal.tensorHom ι (𝟙 _) ≫ tensorFunctor Z I' a ≫ image (linear Z) l := Z.γ a
  let γ' : V.monoidal.tensorUnit.lApp ((linear Z').obj a) ≅
      V.monoidal.tensorHom ι' (𝟙 _) ≫ tensorFunctor Z' I' a ≫ image (linear Z') l := Z'.γ a
  let N := V.monoidal.tensorUnit.lNat (component θ a)
  let σ := transPaste θ (λ_ ι' ≪≫ μ.symm) (idNat (component θ a))
  let q : (linear Z).obj (B.monoidal.tensorObj I' a) :=
    (tensorFunctor Z I' a).functor.obj ((V.monoidal.tensorHom ι (𝟙 _)).functor.obj p)
  have h₁ := transPaste_transExt θ (λ_ ι' ≪≫ μ.symm) (idNat (component θ a))
    (𝟙 V.unitObj) (𝟙 ((component θ a).functor.obj x)) (φ := (transOne θ).hom) (ψ := 𝟙 _)
    ((Category.assoc _ _ _).trans ((Category.id_comp _).trans
      ((Iso.inv_hom_id (appIso μ V.unitObj)).trans (CategoryTheory.Functor.map_id _ _).symm)))
    ((Category.comp_id _).trans (Category.comp_id (𝟙 _)))
  let m := V.box.mapPure (𝟙 I) (component θ a) V.unitObj x
  have h₂ := NatTrans.naturality γ'.hom
    (m.hom ≫ V.box.pureHom (𝟙 V.unitObj) (𝟙 ((component θ a).functor.obj x)))
  have h₃ : (appIso γ' (T.functor.obj p)).hom ≫
      (image (linear Z') l).functor.map (appIso σ p).hom ≫ (transMap θ l q).inv =
        (appIso N p).hom ≫ (component θ a).functor.map (appIso γ p).hom := by
    have h₄ := θ.toMonoidalTransformationData.mbta2_iff_leftUnitCube.1 θ.mbta2 a
    rw [SymBicatGeneral.unitSquareL, TensorAssociator.tensorNat_symm] at h₄
    have h₅ := congrArg (fun t : T ≫ V.monoidal.tensorUnit.lApp _ ≫ 𝟙 _ ⟶
      ((V.monoidal.tensorHom ι (𝟙 _) ≫ tensorFunctor Z I' a) ≫ image (linear Z) l) ≫
        component θ a => NatTrans.app t p) h₄
    have h₆ : (𝟙 _ ≫ (appIso γ' (T.functor.obj p)).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫
        (image (linear Z') l).functor.map (appIso σ p).hom ≫ 𝟙 _ ≫ (transMap θ l q).inv ≫ 𝟙 _ =
          (𝟙 _ ≫ (appIso N p).hom ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫
            (component θ a).functor.map (𝟙 _ ≫ (appIso γ p).hom ≫ 𝟙 _) := h₅
    simpa only [Category.id_comp, Category.comp_id] using h₆
  let i := (tensorFunctor Z I' a).functor.mapIso (V.box.mapPure ι (𝟙 _) V.unitObj x)
  let i' := (tensorFunctor Z' I' a).functor.mapIso
    (V.box.mapPure ι' (𝟙 _) V.unitObj ((component θ a).functor.obj x))
  let ν : image (linear Z) l ≫ component θ a ≅
    component θ (B.monoidal.tensorObj I' a) ≫ image (linear Z') l := θ.naturality l
  have h₄ := NatTrans.naturality ν.inv i.hom
  have h₅ := (V.leftPure_map (component θ a) x).trans (congrArg (· ≫ _) (congrArg
    (V.monoidal.tensorUnit.lApp _).functor.map ((congrArg (m.hom ≫ ·)
      (V.box.pureHom_id V.unitObj ((component θ a).functor.obj x))).trans
        (Category.comp_id _))).symm)
  have h₆ := unit_chase (appIso γ' (T.functor.obj p))
    ((image (linear Z') l).functor.mapIso (appIso σ p))
    ((image (linear Z') l).functor.mapIso
      ((component θ (B.monoidal.tensorObj I' a)).functor.mapIso i)) _ _
    ((image (linear Z') l).functor.mapIso i') _ (appIso γ' _) _ _
    ((component θ a).functor.mapIso (appIso γ p))
    ((component θ a).functor.mapIso ((image (linear Z) l).functor.mapIso i)) _ _ _
    (map_comp_comp (image (linear Z') l).functor h₁) h₂ h₃ h₄ h₅
  rw [← Iso.inv_comp_eq]
  refine Eq.trans (congrArg (fun t => _ ≫ t) ?_) h₆
  exact (Functor.map_comp _ _ _).trans (congrArg (fun t => _ ≫ t) (Functor.map_comp _ _ _))

end StatementNotions.Functional
