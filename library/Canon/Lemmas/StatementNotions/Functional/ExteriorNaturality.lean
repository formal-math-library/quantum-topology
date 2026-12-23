/-
The images of exterior products under the associator and the braiding, natural in 1-cells.
-/
import Canon.Lemmas.DelignePseudomonoid.Calculus
import Canon.Lemmas.StatementNotions.Functional.ExteriorProduct

/-!
# Naturality of the structure of exterior products

Let `Z` be a symmetric monoidal homomorphism to linear categories.  The associator and the
braiding of its source take exterior products to exterior products.  These identifications are
compatible with the images of tensor products of 1-cells.

## Main definitions

* `StatementNotions.Functional.square`: the image at an object of a square of 1-cells.

## Main results

* `StatementNotions.Functional.extAssoc_naturality`: the associator is natural in three 1-cells.
* `StatementNotions.Functional.extBraid_naturality`: the braiding is natural in two 1-cells.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

section Square

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type w} [Field k]
  (F : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {o a b c : B} (x : F.obj o)

/-- The image at an object of an invertible 2-cell between composites. -/
def square {f : o ⟶ a} {g : a ⟶ c} {f' : o ⟶ b} {g' : b ⟶ c} (n : f ≫ g ≅ f' ≫ g') :
    (image F g).functor.obj ((image F f).functor.obj x) ≅
      (image F g').functor.obj ((image F f').functor.obj x) :=
  appIso (F.mapSquare n) x

end Square

section TensorSquare

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {a b a' b' c d c' d' : FinSemisimpleLinCat.{w, v, u} k}

/-- The tensor product of two squares at a pure tensor. -/
theorem tensorNat_pure {u : a ⟶ a'} {u' : b ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'} {v : c ⟶ c'}
    {v' : d ⟶ d'} {g : c ⟶ d} {g' : c' ⟶ d'} (σ : u ≫ f' ≅ f ≫ u') (τ : v ≫ g' ≅ g ≫ v')
    (x : a) (y : c) :
    (V.monoidal.tensorHom f' g').functor.map (V.box.mapPure u v x y).hom ≫
        (V.box.mapPure f' g' _ _).hom ≫ V.box.pureHom (appIso σ x).hom (appIso τ y).hom =
      (appIso (V.monoidal.tensorNat σ τ) (V.box.pure x y)).hom ≫
        (V.monoidal.tensorHom u' v').functor.map (V.box.mapPure f g x y).hom ≫
          (V.box.mapPure u' v' _ _).hom := by
  have h₁ := V.box.boxMap_comp u f' v g' x y
  have h₂ := V.box.boxMap_comp f u' g v' x y
  have h₃ := V.box.boxMap_map₂ σ.hom τ.hom x y
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) h₁.symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃.symm).trans ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₂)
  have h₄ : (appIso (V.monoidal.tensorNat σ τ) (V.box.pure x y)).hom ≫
      (appIso (tensorator V.monoidal.tensor f u' g v') (V.box.pure x y)).hom =
        (appIso (tensorator V.monoidal.tensor u f' v g') (V.box.pure x y)).hom ≫
          (appIso (V.monoidal.tensorHomIso σ τ) (V.box.pure x y)).hom := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    rfl
  exact ((reassoc_of% h₄) _).symm

end TensorSquare

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) {a b a' b' : B.carrier}
  {m n m' n' : FinSemisimpleLinCat.{w, v, u} k}

/-- The naturality square of a comparison of tensor products after a tensor product of 1-cells. -/
def extSquare {h : a ⟶ a'} {l : b ⟶ b'} {u : m ⟶ m'} {v : n ⟶ n'} {f : m ⟶ (linear Z).obj a}
    {g : n ⟶ (linear Z).obj b} {f' : m' ⟶ (linear Z).obj a'} {g' : n' ⟶ (linear Z).obj b'}
    (σ : u ≫ f' ≅ f ≫ image (linear Z) h) (τ : v ≫ g' ≅ g ≫ image (linear Z) l) :
    V.monoidal.tensorHom u v ≫ V.monoidal.tensorHom f' g' ≫ tensorFunctor Z a' b' ≅
      (V.monoidal.tensorHom f g ≫ tensorFunctor Z a b) ≫
        image (linear Z) (B.monoidal.tensorHom h l) :=
  pasteNat (V.monoidal.tensorNat σ τ) (tensorSquare Z h l)

/-- The component of the square of a comparison of tensor products. -/
theorem app_extSquare {h : a ⟶ a'} {l : b ⟶ b'} {u : m ⟶ m'} {v : n ⟶ n'}
    {f : m ⟶ (linear Z).obj a} {g : n ⟶ (linear Z).obj b} {f' : m' ⟶ (linear Z).obj a'}
    {g' : n' ⟶ (linear Z).obj b'} (σ : u ≫ f' ≅ f ≫ image (linear Z) h)
    (τ : v ≫ g' ≅ g ≫ image (linear Z) l) (p : V.monoidal.tensorObj m n) :
    (appIso (extSquare Z σ τ) p).hom =
      (tensorFunctor Z a' b').functor.map (appIso (V.monoidal.tensorNat σ τ) p).hom ≫
        (appIso (tensorSquare Z h l) ((V.monoidal.tensorHom f g).functor.obj p)).hom := by
  have h₁ : (appIso (extSquare Z σ τ) p).hom = 𝟙 _ ≫ (tensorFunctor Z a' b').functor.map
    (appIso (V.monoidal.tensorNat σ τ) p).hom ≫ 𝟙 _ ≫ (appIso (tensorSquare Z h l)
      ((V.monoidal.tensorHom f g).functor.obj p)).hom ≫ 𝟙 _ := rfl
  simpa only [Category.id_comp, Category.comp_id] using h₁

/-- The square of a comparison of tensor products at a pure tensor. -/
theorem extSquare_pure {h : a ⟶ a'} {l : b ⟶ b'} {u : m ⟶ m'} {v : n ⟶ n'}
    {f : m ⟶ (linear Z).obj a} {g : n ⟶ (linear Z).obj b} {f' : m' ⟶ (linear Z).obj a'}
    {g' : n' ⟶ (linear Z).obj b'} (σ : u ≫ f' ≅ f ≫ image (linear Z) h)
    (τ : v ≫ g' ≅ g ≫ image (linear Z) l) (x : m) (y : n) :
    (appIso (extSquare Z σ τ) (V.box.pure x y)).hom ≫
        (image (linear Z) (B.monoidal.tensorHom h l)).functor.map
          ((tensorFunctor Z a b).functor.map (V.box.mapPure f g x y).hom) ≫
            (extMap Z h l (f.functor.obj x) (g.functor.obj y)).hom =
      (tensorFunctor Z a' b').functor.map ((V.monoidal.tensorHom f' g').functor.map
          (V.box.mapPure u v x y).hom) ≫
        (tensorFunctor Z a' b').functor.map (V.box.mapPure f' g' _ _).hom ≫
          extHom Z (appIso σ x).hom (appIso τ y).hom := by
  have h₁ := congrArg (tensorFunctor Z a' b').functor.map (tensorNat_pure V σ τ x y)
  have h₂ := NatTrans.naturality (tensorSquare Z h l).hom (V.box.mapPure f g x y).hom
  simp only [Functor.map_comp] at h₁
  refine Eq.trans ?_ h₁.symm
  rw [app_extSquare, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact Iso.hom_inv_id_assoc (appIso (tensorSquare Z h l) _) _

/-- The square of a comparison of tensor products at a pure tensor, followed by identifications of
the images. -/
theorem extSquare_extMap {h : a ⟶ a'} {l : b ⟶ b'} {u : m ⟶ m'} {v : n ⟶ n'}
    {f : m ⟶ (linear Z).obj a} {g : n ⟶ (linear Z).obj b} {f' : m' ⟶ (linear Z).obj a'}
    {g' : n' ⟶ (linear Z).obj b'} (σ : u ≫ f' ≅ f ≫ image (linear Z) h)
    (τ : v ≫ g' ≅ g ≫ image (linear Z) l) {x : m} {y : n} {x' : m'} {y' : n'}
    (ξ : u.functor.obj x ⟶ x') (ζ : v.functor.obj y ⟶ y')
    {φ : (image (linear Z) h).functor.obj (f.functor.obj x) ⟶ f'.functor.obj x'}
    {ψ : (image (linear Z) l).functor.obj (g.functor.obj y) ⟶ g'.functor.obj y'}
    (hφ : (appIso σ x).hom ≫ φ = f'.functor.map ξ) (hψ : (appIso τ y).hom ≫ ψ = g'.functor.map ζ) :
    (appIso (extSquare Z σ τ) (V.box.pure x y)).hom ≫
        (image (linear Z) (B.monoidal.tensorHom h l)).functor.map
          ((tensorFunctor Z a b).functor.map (V.box.mapPure f g x y).hom) ≫
            (extMap Z h l (f.functor.obj x) (g.functor.obj y)).hom ≫ extHom Z φ ψ =
      (tensorFunctor Z a' b').functor.map ((V.monoidal.tensorHom f' g').functor.map
          ((V.box.mapPure u v x y).hom ≫ V.box.pureHom ξ ζ)) ≫
        (tensorFunctor Z a' b').functor.map (V.box.mapPure f' g' x' y').hom := by
  have h₁ := congrArg (· ≫ extHom Z φ ψ) (extSquare_pure Z σ τ x y)
  have h₂ : extHom Z (appIso σ x).hom (appIso τ y).hom ≫ extHom Z φ ψ =
      extHom Z (f'.functor.map ξ) (g'.functor.map ζ) := by
    rw [← hφ, ← hψ, extHom, extHom, ← Functor.map_comp]
    exact congrArg _ (V.box.pureHom_comp _ _ _ _).symm
  have h₃ := congrArg (tensorFunctor Z a' b').functor.map (V.mapPure_natural f' g' ξ ζ)
  simp only [Category.assoc, h₂] at h₁
  simp only [Functor.map_comp, Category.assoc] at h₃ ⊢
  exact h₁.trans (congrArg (_ ≫ ·) h₃.symm)

variable {c c' : B.carrier}

/-- The associativity cell of the comparison. -/
abbrev assocCell (a b c : B.carrier) :
    V.monoidal.tensorHom (tensorFunctor Z a b) (𝟙 ((linear Z).obj c)) ≫
      tensorFunctor Z (B.monoidal.tensorObj a b) c ≫ image (linear Z) (B.monoidal.assocApp a b c) ≅
    V.monoidal.assocApp ((linear Z).obj a) ((linear Z).obj b) ((linear Z).obj c) ≫
      V.monoidal.tensorHom (𝟙 ((linear Z).obj a)) (tensorFunctor Z b c) ≫
        tensorFunctor Z a (B.monoidal.tensorObj b c) :=
  Z.ω a b c

/-- The factors of the image under the associator. -/
theorem extAssoc_hom (x : (linear Z).obj a) (y : (linear Z).obj b) (z : (linear Z).obj c) :
    (extAssoc Z x y z).hom = (image (linear Z) (B.monoidal.assocApp a b c)).functor.map
        ((tensorFunctor Z (B.monoidal.tensorObj a b) c).functor.map
          (V.box.mapPure (tensorFunctor Z a b) (𝟙 _) (V.box.pure x y) z).inv) ≫
      (appIso (assocCell Z a b c) (V.box.pure (V.box.pure x y) z)).hom ≫
        (tensorFunctor Z a (B.monoidal.tensorObj b c)).functor.map
          ((V.monoidal.tensorHom (𝟙 _) (tensorFunctor Z b c)).functor.map
            (V.assocPure x y z).hom) ≫
          (tensorFunctor Z a (B.monoidal.tensorObj b c)).functor.map
            (V.box.mapPure (𝟙 _) (tensorFunctor Z b c) x (V.box.pure y z)).hom :=
  congrArg (fun t => _ ≫ _ ≫ t) (Functor.map_comp _ _ _)

/-- The image of an equation of composites. -/
theorem map_comp_comp {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {x₁ x₂ x₃ x₄ x₅ : C}
    {f₁ : x₁ ⟶ x₂} {f₂ : x₂ ⟶ x₃} {f₃ : x₃ ⟶ x₅} {g₁ : x₁ ⟶ x₄} {g₂ : x₄ ⟶ x₅}
    (h : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂) : G.map f₁ ≫ G.map f₂ ≫ G.map f₃ = G.map g₁ ≫ G.map g₂ := by
  rw [← G.map_comp, ← G.map_comp, ← G.map_comp, h]

/-- The diagram that proves the naturality of the associator. -/
theorem assoc_chase {C : Type*} [Category C] {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ P₁ P₂ P₃ Q₀ Q₁ Q₂ Q₃ Q₄ : C}
    (W₁ : O₀ ≅ O₁) (W₂ : O₁ ≅ O₂) (e : O₂ ⟶ O₃) (m : O₀ ⟶ O₄) (j : O₄ ≅ O₃) (w' : O₄ ⟶ O₅)
    (A' : O₅ ⟶ O₆) (i' : O₆ ⟶ O₇) (w : O₀ ⟶ P₁) (m' : P₁ ⟶ O₅) (n : P₁ ⟶ P₂) (t : P₂ ⟶ P₃)
    (μ' : P₃ ⟶ O₆) (sq : O₂ ⟶ Q₁) (sq' : O₁ ⟶ Q₀) (j₀ : Q₀ ≅ Q₁) (w₀ : Q₀ ⟶ Q₂) (A₀ : Q₂ ⟶ Q₃)
    (i₀ : Q₃ ⟶ Q₄) (s : P₂ ⟶ Q₂) (s' : P₃ ⟶ Q₃) (e₀ : Q₄ ⟶ O₇)
    (h₁ : m' ≫ A' = n ≫ t ≫ μ') (h₂ : W₁.hom ≫ W₂.hom ≫ e = m ≫ j.hom)
    (h₃ : s' ≫ i₀ ≫ e₀ = μ' ≫ i') (h₄ : w ≫ n ≫ s = W₁.hom ≫ sq' ≫ w₀)
    (h₅ : m ≫ w' = w ≫ m') (h₆ : W₂.hom ≫ sq = sq' ≫ j₀.hom) (h₇ : s ≫ A₀ = t ≫ s') :
    e ≫ j.inv ≫ w' ≫ A' ≫ i' = sq ≫ (j₀.inv ≫ w₀ ≫ A₀ ≫ i₀) ≫ e₀ := by
  rw [← cancel_epi (W₁ ≪≫ W₂).hom]
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h₂, Iso.hom_inv_id_assoc, reassoc_of% h₅, reassoc_of% h₁, reassoc_of% h₆,
    Iso.hom_inv_id_assoc, ← reassoc_of% h₄, reassoc_of% h₇, h₃]

/-- **The image of an exterior product under the associator is natural in 1-cells.** -/
theorem extAssoc_naturality (h : a ⟶ a') (l : b ⟶ b') (r : c ⟶ c') (x : (linear Z).obj a)
    (y : (linear Z).obj b) (z : (linear Z).obj c) :
    (image (linear Z) (B.monoidal.assocApp a' b' c')).functor.map
        ((extMap Z (B.monoidal.tensorHom h l) r (ext Z x y) z).hom ≫
          extHom Z (extMap Z h l x y).hom (𝟙 _)) ≫
        (extAssoc Z ((image (linear Z) h).functor.obj x) ((image (linear Z) l).functor.obj y)
          ((image (linear Z) r).functor.obj z)).hom =
      (square (linear Z) (ext Z (ext Z x y) z) (B.monoidal.assocNat h l r)).hom ≫
        (image (linear Z) (B.monoidal.tensorHom h (B.monoidal.tensorHom l r))).functor.map
          (extAssoc Z x y z).hom ≫ (extMap Z h (B.monoidal.tensorHom l r) x (ext Z y z)).hom ≫
            extHom Z (𝟙 _) (extMap Z l r y z).hom := by
  let T := V.monoidal.tensorHom (V.monoidal.tensorHom (image (linear Z) h) (image (linear Z) l))
    (image (linear Z) r)
  let T' := V.monoidal.tensorHom (image (linear Z) h)
    (V.monoidal.tensorHom (image (linear Z) l) (image (linear Z) r))
  let N := V.monoidal.assocNat (image (linear Z) h) (image (linear Z) l) (image (linear Z) r)
  let p := V.box.pure (V.box.pure x y) z
  let σ := extSquare Z (tensorSquare Z h l) (idNat (image (linear Z) r))
  let σ' := extSquare Z (idNat (image (linear Z) h)) (tensorSquare Z l r)
  have h₀ := Z.ω_naturality (f := h) (g := l) (h := r)
  have h₁ := V.assocPure_map (image (linear Z) h) (image (linear Z) l) (image (linear Z) r) x y z
  have h₂ := extSquare_extMap Z (tensorSquare Z h l) (idNat (image (linear Z) r))
    (V.box.mapPure (image (linear Z) h) (image (linear Z) l) x y).hom
    (𝟙 ((image (linear Z) r).functor.obj z)) (φ := (extMap Z h l x y).hom) (ψ := 𝟙 _)
    (Iso.hom_inv_id_assoc (appIso (tensorSquare Z h l) _) _)
    ((Category.comp_id _).trans (Category.comp_id (𝟙 _)))
  have h₃ := extSquare_extMap Z (idNat (image (linear Z) h)) (tensorSquare Z l r)
    (𝟙 ((image (linear Z) h).functor.obj x))
    (V.box.mapPure (image (linear Z) l) (image (linear Z) r) y z).hom
    (φ := 𝟙 _) (ψ := (extMap Z l r y z).hom)
    ((Category.comp_id _).trans (Category.comp_id (𝟙 _)))
    (Iso.hom_inv_id_assoc (appIso (tensorSquare Z l r) _) _)
  let χR := V.monoidal.tensorHom (𝟙 ((linear Z).obj a')) (tensorFunctor Z b' c') ≫
    tensorFunctor Z a' (B.monoidal.tensorObj b' c')
  let q : (linear Z).obj (B.monoidal.tensorObj (B.monoidal.tensorObj a b) c) :=
    (tensorFunctor Z (B.monoidal.tensorObj a b) c).functor.obj
      ((V.monoidal.tensorHom (tensorFunctor Z a b) (𝟙 _)).functor.obj p)
  have h₄ : (appIso (assocCell Z a' b' c') (T.functor.obj p)).hom ≫
      χR.functor.map (appIso N p).hom ≫
      (appIso σ' ((V.monoidal.assocApp _ _ _).functor.obj p)).hom =
      (image (linear Z) (B.monoidal.assocApp a' b' c')).functor.map (appIso σ p).hom ≫
        (square (linear Z) q (B.monoidal.assocNat h l r)).hom ≫
          (image (linear Z) (B.monoidal.tensorHom h (B.monoidal.tensorHom l r))).functor.map
            (appIso (assocCell Z a b c) p).hom := by
    have h₅ := congrArg (fun t : T ≫ V.monoidal.tensorHom (tensorFunctor Z a' b') (𝟙 _) ≫
        tensorFunctor Z _ c' ≫ image (linear Z) (B.monoidal.assocApp a' b' c') ⟶
      (V.monoidal.assocApp _ _ _ ≫ V.monoidal.tensorHom (𝟙 _) (tensorFunctor Z b c) ≫
        tensorFunctor Z a _) ≫ image (linear Z)
          (B.monoidal.tensorHom h (B.monoidal.tensorHom l r)) => NatTrans.app t p) h₀
    have h₆ : (appIso (assocCell Z a' b' c') (T.functor.obj p)).hom ≫ 𝟙 _ ≫
        χR.functor.map (appIso N p).hom ≫ 𝟙 _ ≫
          (appIso σ' ((V.monoidal.assocApp _ _ _).functor.obj p)).hom ≫ 𝟙 _ =
      (𝟙 _ ≫ (tensorFunctor Z _ _ ≫ image (linear Z) (B.monoidal.assocApp a' b' c')).functor.map
          (appIso (V.monoidal.tensorNat (tensorSquare Z h l) (idNat (image (linear Z) r))) p).hom ≫
        𝟙 _ ≫ (𝟙 _ ≫ (image (linear Z) (B.monoidal.assocApp a' b' c')).functor.map
          (appIso (tensorSquare Z (B.monoidal.tensorHom h l) r)
            ((V.monoidal.tensorHom (tensorFunctor Z a b) (𝟙 _)).functor.obj p)).hom ≫ 𝟙 _ ≫
        (square (linear Z) q (B.monoidal.assocNat h l r)).hom ≫ 𝟙 _) ≫ 𝟙 _) ≫
          (image (linear Z) (B.monoidal.tensorHom h (B.monoidal.tensorHom l r))).functor.map
            (appIso (assocCell Z a b c) p).hom := h₅
    have h₇ := congrArg (image (linear Z) (B.monoidal.assocApp a' b' c')).functor.map
      (app_extSquare Z (tensorSquare Z h l) (idNat (image (linear Z) r)) p)
    rw [Functor.map_comp] at h₇
    simp only [Category.id_comp, Category.comp_id, Category.assoc] at h₆
    refine h₆.trans (Eq.trans ?_ (congrArg (· ≫ _) h₇).symm)
    exact (Category.assoc _ _ _).symm
  have h₅ := NatTrans.naturality (assocCell Z a' b' c').hom
    ((V.box.mapPure (V.monoidal.tensorHom (image (linear Z) h) (image (linear Z) l))
      (image (linear Z) r) (V.box.pure x y) z).hom ≫ V.box.pureHom
        (V.box.mapPure (image (linear Z) h) (image (linear Z) l) x y).hom (𝟙 _))
  have h₆ := NatTrans.naturality σ'.hom (V.assocPure x y z).hom
  let i := (tensorFunctor Z (B.monoidal.tensorObj a b) c).functor.mapIso
    (V.box.mapPure (tensorFunctor Z a b) (𝟙 _) (V.box.pure x y) z)
  have h₇ := NatTrans.naturality ((linear Z).mapSquare (B.monoidal.assocNat h l r)).hom i.hom
  let i' := (tensorFunctor Z (B.monoidal.tensorObj a' b') c').functor.mapIso
    (V.box.mapPure (tensorFunctor Z a' b') (𝟙 _) (V.box.pure ((image (linear Z) h).functor.obj x)
      ((image (linear Z) l).functor.obj y)) ((image (linear Z) r).functor.obj z))
  have h₈ := map_comp_comp χR.functor h₁
  have h₉ := map_comp_comp (image (linear Z) (B.monoidal.assocApp a' b' c')).functor h₂
  have := assoc_chase
    ((image (linear Z) (B.monoidal.assocApp a' b' c')).functor.mapIso (appIso σ p))
    ((image (linear Z) (B.monoidal.assocApp a' b' c')).functor.mapIso
      ((image (linear Z) (B.monoidal.tensorHom (B.monoidal.tensorHom h l) r)).functor.mapIso i))
    _ _ ((image (linear Z) (B.monoidal.assocApp a' b' c')).functor.mapIso i')
    _ _ _ _ _ _ _ _ _ _ ((image (linear Z)
      (B.monoidal.tensorHom h (B.monoidal.tensorHom l r))).functor.mapIso
        ((image (linear Z) (B.monoidal.assocApp a b c)).functor.mapIso i)) _ _ _ _ _ _
    h₈.symm h₉ h₃ h₄ h₅ h₇ h₆.symm
  have h₁₀ := congrArg (image (linear Z)
    (B.monoidal.tensorHom h (B.monoidal.tensorHom l r))).functor.map (extAssoc_hom Z x y z)
  rw [extAssoc_hom, h₁₀]
  simp only [Functor.map_comp] at this ⊢
  exact this

/-- The braiding cell of the comparison. -/
abbrev braidCell (a b : B.carrier) :
    V.symmetric.braiding.bApp ((linear Z).obj a) ((linear Z).obj b) ≫ tensorFunctor Z b a ≅
      tensorFunctor Z a b ≫ image (linear Z) (B.symmetric.braiding.bApp a b) :=
  Z.u a b

/-- The diagram that proves the naturality of the braiding. -/
theorem braid_chase {C : Type*} [Category C] {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ : C}
    (n : O₁ ≅ O₀) (m : O₁ ⟶ O₂) (u₂ : O₃ ≅ O₂) (r : O₃ ⟶ O₄) (u₁ : O₅ ≅ O₁) (s : O₅ ⟶ O₃)
    (t : O₅ ⟶ O₆) (q : O₆ ⟶ O₁₀) (w : O₁₀ ⟶ O₄) (n' : O₆ ≅ O₇) (u₀ : O₇ ≅ O₈) (sq : O₀ ⟶ O₈)
    (q' : O₇ ⟶ O₉) (n'' : O₁₀ ≅ O₉) (h₁ : s ≫ u₂.hom = u₁.hom ≫ m) (h₂ : t ≫ q ≫ w = s ≫ r)
    (h₃ : u₁.hom ≫ n.hom ≫ sq = t ≫ n'.hom ≫ u₀.hom) (h₄ : q ≫ n''.hom = n'.hom ≫ q') :
    (n.inv ≫ m) ≫ u₂.inv ≫ r = sq ≫ (u₀.inv ≫ q') ≫ n''.inv ≫ w := by
  have h₁' : m ≫ u₂.inv = u₁.inv ≫ s := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have h₄' : q' ≫ n''.inv = n'.inv ≫ q := by
    rw [Iso.comp_inv_eq, Category.assoc, h₄, Iso.inv_hom_id_assoc]
  have h₃' : sq ≫ u₀.inv ≫ n'.inv = n.inv ≫ u₁.inv ≫ t := by
    rw [Iso.eq_inv_comp, Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, Iso.comp_inv_eq, Iso.comp_inv_eq]
    simpa using h₃
  simp only [Category.assoc]
  rw [reassoc_of% h₁', ← h₂, reassoc_of% h₄', ← reassoc_of% h₃']

/-- **The image of an exterior product under the braiding is natural in 1-cells.** -/
theorem extBraid_naturality (h : a ⟶ a') (l : b ⟶ b') (x : (linear Z).obj a)
    (y : (linear Z).obj b) :
    (image (linear Z) (B.symmetric.braiding.bApp a' b')).functor.map (extMap Z h l x y).hom ≫
        (extBraid Z ((image (linear Z) h).functor.obj x) ((image (linear Z) l).functor.obj y)).hom =
      (square (linear Z) (ext Z x y) (B.symmetric.braiding.bNat h l)).hom ≫
        (image (linear Z) (B.monoidal.tensorHom l h)).functor.map (extBraid Z x y).hom ≫
          (extMap Z l h y x).hom := by
  let p := V.box.pure x y
  let T := V.monoidal.tensorHom (image (linear Z) h) (image (linear Z) l)
  let T' := V.monoidal.tensorHom (image (linear Z) l) (image (linear Z) h)
  let N := V.symmetric.braiding.bNat (image (linear Z) h) (image (linear Z) l)
  have h₀ := Z.u_naturality (f := h) (g := l)
  have h₁ := V.braidPure_map (image (linear Z) h) (image (linear Z) l) x y
  have h₂ := NatTrans.naturality (braidCell Z a' b').hom
    (V.box.mapPure (image (linear Z) h) (image (linear Z) l) x y).hom
  have h₃ := NatTrans.naturality (tensorSquare Z l h).hom (V.braidPure x y).hom
  have h₄ : (appIso (braidCell Z a' b') (T.functor.obj p)).hom ≫
      (image (linear Z) (B.symmetric.braiding.bApp a' b')).functor.map
        (appIso (tensorSquare Z h l) p).hom ≫
          (square (linear Z) (ext Z x y) (B.symmetric.braiding.bNat h l)).hom =
      (tensorFunctor Z b' a').functor.map (appIso N p).hom ≫
        (appIso (tensorSquare Z l h) ((V.symmetric.braiding.bApp _ _).functor.obj p)).hom ≫
          (image (linear Z) (B.monoidal.tensorHom l h)).functor.map
            (appIso (braidCell Z a b) p).hom := by
    have h₅ := congrArg (fun t : T ≫ V.symmetric.braiding.bApp _ _ ≫ tensorFunctor Z b' a' ⟶
      (tensorFunctor Z a b ≫ image (linear Z) (B.symmetric.braiding.bApp a b)) ≫
        image (linear Z) (B.monoidal.tensorHom l h) => NatTrans.app t p) h₀
    have h₆ : (appIso (braidCell Z a' b') (T.functor.obj p)).hom ≫ 𝟙 _ ≫
        (image (linear Z) (B.symmetric.braiding.bApp a' b')).functor.map
          (appIso (tensorSquare Z h l) p).hom ≫ 𝟙 _ ≫
            (square (linear Z) (ext Z x y) (B.symmetric.braiding.bNat h l)).hom ≫ 𝟙 _ =
        (𝟙 _ ≫ (tensorFunctor Z b' a').functor.map (appIso N p).hom ≫ 𝟙 _ ≫
          (appIso (tensorSquare Z l h) ((V.symmetric.braiding.bApp _ _).functor.obj p)).hom ≫
            𝟙 _) ≫ (image (linear Z) (B.monoidal.tensorHom l h)).functor.map
              (appIso (braidCell Z a b) p).hom := h₅
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h₆
  have h₅ := congrArg (tensorFunctor Z b' a').functor.map h₁
  simp only [Functor.map_comp] at h₅
  have h₆ := braid_chase
    ((image (linear Z) (B.symmetric.braiding.bApp a' b')).functor.mapIso
      (appIso (tensorSquare Z h l) p)) _ (appIso (braidCell Z a' b') _)
    ((tensorFunctor Z b' a').functor.map (V.braidPure _ _).hom)
    (appIso (braidCell Z a' b') (T.functor.obj p))
    _ _ _ _ (appIso (tensorSquare Z l h) ((V.symmetric.braiding.bApp _ _).functor.obj p))
    ((image (linear Z) (B.monoidal.tensorHom l h)).functor.mapIso (appIso (braidCell Z a b) p)) _ _
    (appIso (tensorSquare Z l h) (V.box.pure y x)) h₂ h₅ h₄ h₃
  refine Eq.trans ?_ (h₆.trans ?_)
  · exact congrArg (· ≫ _) (Functor.map_comp _ _ _)
  · exact congrArg (fun t => _ ≫ t ≫ _) (Functor.map_comp _ _ _).symm

end StatementNotions.Functional
