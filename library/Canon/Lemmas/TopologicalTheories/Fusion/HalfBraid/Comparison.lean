/-
Passing an object through a module 2-functor.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCells
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftCell

/-!
# Passing an object through a module 2-functor

For a module 2-functor `F` between module 2-categories over a braided monoidal bicategory and an
object `x` the comparisons `x ▷ F m ⟶ F (x ▷ m)` form a transformation.  It commutes with the
composites `c ▷ (x ▷ -) ⟶ x ▷ (c ▷ -)` by a cell pasted from the lift cell at `(c, x)`, the
square of the braiding and the inverse of `ω` at `(x, c)`.

## Main definitions

* `FarTopology.Fusion.passTrans`: the transformation.
* `FarTopology.Fusion.passSquare`: the cell, as a square over the composite.
* `FarTopology.Fusion.passComparison`: the cell between the composites of comparisons.

## Main results

* `FarTopology.Fusion.passSquare_naturality`, `FarTopology.Fusion.passComparison_naturality`: the
  cell is natural.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

variable (A) in
/-- The naturality square of `c ▷ (x ▷ y) ⟶ x ▷ (c ▷ y)`. -/
def moduleActNat (β : Braiding MC.toTensorAssociator) (x : C) {c c' : C} {y y' : M}
    (f : c ⟶ c') (g : y ⟶ y') :
    A.actHom f (A.actHom (𝟙 x) g) ≫ moduleActApp A β x c' y' ≅
      moduleActApp A β x c y ≫ A.actHom (𝟙 x) (A.actHom f g) :=
  pasteNat (actInvNat A f (𝟙 x) g)
    (pasteNat (A.actNat (β.bNat f (𝟙 x)) (idNat g)) (A.assocNat (𝟙 x) f g))

variable (F : ModuleTwoFunctor A B)

/-- The comparisons `x ▷ F m ⟶ F (x ▷ m)` at a fixed object, as a transformation. -/
def passTrans (x : C) :
    F.toPseudofunctor.comp (B.actBy x) ⟶ (A.actBy x).comp F.toPseudofunctor where
  app m := F.χApp x m
  naturality g := F.χNat (𝟙 x) g
  naturality_naturality {m m' g g'} η :=
    F.χ.naturality_naturality (a := (x, m)) (b := (x, m')) (f := 𝟙 x ×ₘ g) (g := 𝟙 x ×ₘ g')
      (𝟙 (𝟙 x) ×ₘ η)
  naturality_id m := by
    have h := F.χ.naturality_id (x, m)
    have e₁ : ((F.toPseudofunctor.comp (B.actBy x)).mapId m).hom =
        ((((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act).mapId (x, m)).hom := by
      change B.act.map₂ (f := 𝟙 x ×ₘ F.map (𝟙 m)) (g := 𝟙 x ×ₘ 𝟙 (F.obj m))
            (𝟙 (𝟙 x) ×ₘ (F.mapId m).hom) ≫
          B.act.map₂ (f := 𝟙 x ×ₘ 𝟙 (F.obj m)) (g := 𝟙 x ×ₘ 𝟙 (F.obj m))
            (𝟙 (𝟙 x ×ₘ 𝟙 (F.obj m))) ≫ (B.act.mapId (x, F.obj m)).hom =
        B.act.map₂ (f := 𝟙 x ×ₘ F.map (𝟙 m)) (g := 𝟙 x ×ₘ 𝟙 (F.obj m))
            (𝟙 (𝟙 x) ×ₘ (F.mapId m).hom) ≫ (B.act.mapId (x, F.obj m)).hom
      erw [PrelaxFunctor.map₂_id, Category.id_comp]
    have e₂ : (((A.actBy x).comp F.toPseudofunctor).mapId m).hom =
        ((A.act.comp F.toPseudofunctor).mapId (x, m)).hom := by
      change F.map₂ (A.act.map₂ (f := 𝟙 x ×ₘ 𝟙 m) (g := 𝟙 x ×ₘ 𝟙 m) (𝟙 (𝟙 x ×ₘ 𝟙 m)) ≫
            (A.act.mapId (x, m)).hom) ≫ (F.mapId _).hom =
        F.map₂ (A.act.mapId (x, m)).hom ≫ (F.mapId _).hom
      erw [PrelaxFunctor.map₂_id, Category.id_comp]
    rw [e₁, e₂]
    exact h
  naturality_comp {p q r} g g' := by
    let u : (x, p) ⟶ (x, q) := 𝟙 x ×ₘ g
    let v : (x, q) ⟶ (x, r) := 𝟙 x ×ₘ g'
    let w : (x, p) ⟶ (x, r) := 𝟙 x ×ₘ (g ≫ g')
    let θ : w ⟶ u ≫ v := (ρ_ (𝟙 x)).inv ×ₘ 𝟙 (g ≫ g')
    let S := ((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act
    let T := A.act.comp F.toPseudofunctor
    have hn : S.map₂ θ ▷ F.χ.app (x, r) ≫ (F.χ.naturality (u ≫ v)).hom =
        (F.χ.naturality w).hom ≫ F.χ.app (x, p) ◁ T.map₂ θ := F.χ.naturality_naturality θ
    have h := F.χ.naturality_comp u v
    have e₁ : ((F.toPseudofunctor.comp (B.actBy x)).mapComp g g').hom =
        S.map₂ θ ≫ (S.mapComp u v).hom := by
      change B.act.map₂ (f := 𝟙 x ×ₘ F.map (g ≫ g')) (g := 𝟙 x ×ₘ (F.map g ≫ F.map g'))
            (𝟙 (𝟙 x) ×ₘ (F.mapComp g g').hom) ≫
          B.act.map₂ (f := 𝟙 x ×ₘ (F.map g ≫ F.map g'))
            (g := (𝟙 x ≫ 𝟙 x) ×ₘ (F.map g ≫ F.map g'))
            ((ρ_ (𝟙 x)).inv ×ₘ 𝟙 (F.map g ≫ F.map g')) ≫
          (B.act.mapComp (𝟙 x ×ₘ F.map g) (𝟙 x ×ₘ F.map g')).hom =
        B.act.map₂ (f := 𝟙 x ×ₘ F.map (g ≫ g')) (g := (𝟙 x ≫ 𝟙 x) ×ₘ F.map (g ≫ g'))
            ((ρ_ (𝟙 x)).inv ×ₘ F.map₂ (𝟙 (g ≫ g'))) ≫
          B.act.map₂ (f := (𝟙 x ≫ 𝟙 x) ×ₘ F.map (g ≫ g'))
            (g := (𝟙 x ≫ 𝟙 x) ×ₘ (F.map g ≫ F.map g'))
            (𝟙 (𝟙 x ≫ 𝟙 x) ×ₘ (F.mapComp g g').hom) ≫
          (B.act.mapComp (𝟙 x ×ₘ F.map g) (𝟙 x ×ₘ F.map g')).hom
      rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
      congr 2
      exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        (by simp)
    have e₂ : (((A.actBy x).comp F.toPseudofunctor).mapComp g g').hom =
        T.map₂ θ ≫ (T.mapComp u v).hom := by
      change F.map₂ (A.act.map₂ θ ≫ (A.act.mapComp u v).hom) ≫
          (F.mapComp (A.act.map u) (A.act.map v)).hom =
        F.map₂ (A.act.map₂ θ) ≫ F.map₂ (A.act.mapComp u v).hom ≫
          (F.mapComp (A.act.map u) (A.act.map v)).hom
      simp
    have key : (F.χ.naturality w).hom ≫ F.χ.app (x, p) ◁ (T.map₂ θ ≫ (T.mapComp u v).hom) =
        (S.map₂ θ ≫ (S.mapComp u v).hom) ▷ F.χ.app (x, r) ≫ (α_ _ _ _).hom ≫
          S.map u ◁ (F.χ.naturality v).hom ≫ (α_ _ _ _).inv ≫
          (F.χ.naturality u).hom ▷ T.map v ≫ (α_ _ _ _).hom := by
      rw [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      erw [← reassoc_of% hn, h]
    rw [e₁, e₂]
    exact key

/-- The comparisons are natural in two squares. -/
theorem chiNat_squareComm {a b c d : C} {y z u v : M} {p : a ⟶ b} {p' : b ⟶ d} {q : a ⟶ c}
    {q' : c ⟶ d} {r : y ⟶ z} {r' : z ⟶ v} {s : y ⟶ u} {s' : u ⟶ v} (σ : p ≫ p' ≅ q ≫ q')
    (τ : r ≫ r' ≅ s ≫ s') :
    SquareComm (pasteNat (B.actNat σ (F.toPseudofunctor.mapSquare τ)) (F.χNat q' s'))
      (pasteNat (F.χNat p r) (F.toPseudofunctor.mapSquare (A.actNat σ τ)))
      (F.χNat q s).hom (F.χNat p' r').hom := by
  have h := F.χ.naturality_squareComm (a := (a, y)) (a' := (b, z)) (b := (c, u)) (b' := (d, v))
    (u := p ×ₘ r) (v := q' ×ₘ s') (x := q ×ₘ s) (x' := p' ×ₘ r') (Iso.prod σ τ)
  rw [Pseudofunctor.mapSquare_comp, Pseudofunctor.mapSquare_comp, prod_mapSquare, id_mapSquare] at h
  exact h

/-- The action of a 1-morphism of the acting bicategory, through the comparison. -/
def passNat {c c' : C} (f : c ⟶ c') (m : M) :
    B.actHom f (𝟙 (F.obj m)) ≫ F.χApp c' m ≅ F.χApp c m ≫ F.map (A.actHom f (𝟙 m)) :=
  whiskerRightIso (B.actHomIso (Iso.refl f) (F.toPseudofunctor.mapId m)).symm _ ≪≫
    F.χNat f (𝟙 m)

/-- It is natural in a square and a 1-morphism. -/
theorem passNat_squareComm {a b c d : C} {p : a ⟶ b} {p' : b ⟶ d} {q : a ⟶ c} {q' : c ⟶ d}
    (σ : p ≫ p' ≅ q ≫ q') {m m' : M} (y : m ⟶ m') :
    SquareComm (pasteNat (B.actNat σ (idNat (F.map y))) (F.χNat q' y))
      (pasteNat (F.χNat p y) (F.toPseudofunctor.mapSquare (A.actNat σ (idNat y))))
      (passNat F q m).hom (passNat F p' m').hom :=
  (SquareComm.whiskerRight (B.actNat_squareComm σ (F.toPseudofunctor.mapId m).symm
    (F.toPseudofunctor.mapId m').symm
    (SquareComm.inv _ _ (SquareComm.mapId_hom F.toPseudofunctor y))) _).comp
      (chiNat_squareComm F σ (idNat y))

variable (β : Braiding MC.toTensorAssociator)

/-- The composite `c ▷ (x ▷ -) ⟶ x ▷ (c ▷ -)` lies over itself along `F`. -/
def passSquare (x c : C) (m : M) :
    moduleActApp B β x c (F.obj m) ≫ B.actHom (𝟙 x) (F.χApp c m) ≫ F.χApp x (A.actObj c m) ≅
      (B.actHom (𝟙 c) (F.χApp x m) ≫ F.χApp c (A.actObj x m)) ≫
        F.map (moduleActApp A β x c m) :=
  F.toPseudofunctor.compOver (liftCell F c x m)
    (F.toPseudofunctor.compOver (passNat F (β.bApp c x) m) (F.ω x c m).symm)

/-- Composites of natural squares over natural squares are natural. -/
theorem compOver_squareComm {X Y Z X' Y' Z' : M} {z w t z' w' t' : N} {e : z ⟶ F.obj X}
    {e₁ : w ⟶ F.obj Y} {e₂ : t ⟶ F.obj Z} {e' : z' ⟶ F.obj X'} {e₁' : w' ⟶ F.obj Y'}
    {e₂' : t' ⟶ F.obj Z'} {u : z ⟶ w} {v : w ⟶ t} {u' : z' ⟶ w'} {v' : w' ⟶ t'} {p : X ⟶ Y}
    {q : Y ⟶ Z} {p' : X' ⟶ Y'} {q' : Y' ⟶ Z'} {s : z ⟶ z'} {s₁ : w ⟶ w'} {s₂ : t ⟶ t'}
    {r : X ⟶ X'} {r₁ : Y ⟶ Y'} {r₂ : Z ⟶ Z'} {n : u ≫ e₁ ≅ e ≫ F.map p}
    {m : v ≫ e₂ ≅ e₁ ≫ F.map q} {n' : u' ≫ e₁' ≅ e' ≫ F.map p'}
    {m' : v' ≫ e₂' ≅ e₁' ≫ F.map q'} {Nu : s ≫ u' ≅ u ≫ s₁} {Nv : s₁ ≫ v' ≅ v ≫ s₂}
    {E : s ≫ e' ≅ e ≫ F.map r} {E₁ : s₁ ≫ e₁' ≅ e₁ ≫ F.map r₁}
    {E₂ : s₂ ≫ e₂' ≅ e₂ ≫ F.map r₂} {Mp : r ≫ p' ≅ p ≫ r₁} {Mq : r₁ ≫ q' ≅ q ≫ r₂}
    (hn : SquareComm (pasteNat Nu E₁) (pasteNat E (F.toPseudofunctor.mapSquare Mp)) n.hom n'.hom)
    (hm : SquareComm (pasteNat Nv E₂) (pasteNat E₁ (F.toPseudofunctor.mapSquare Mq))
      m.hom m'.hom) :
    SquareComm (pasteNat (pasteNat Nu Nv) E₂)
      (pasteNat E (F.toPseudofunctor.mapSquare (pasteNat Mp Mq)))
      (F.toPseudofunctor.compOver n m).hom (F.toPseudofunctor.compOver n' m').hom := by
  simp only [Pseudofunctor.compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  exact (SquareComm.associator_hom _ _ _).comp <| (hm.whiskerLeft _).comp <|
    (SquareComm.associator_inv _ _ _).comp <| (hn.whiskerRight _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.inv _ _ (SquareComm.mapComp_hom F.toPseudofunctor _ _)).whiskerLeft _

/-- **The square is natural** in `c` and the point. -/
theorem passSquare_naturality (x : C) {c c' : C} {m m' : M} (f : c ⟶ c') (y : m ⟶ m') :
    SquareComm
      (pasteNat (moduleActNat B β x f (F.map y))
        (pasteNat (B.actNat (idNat (𝟙 x)) (F.χNat f y)) (F.χNat (𝟙 x) (A.actHom f y))))
      (pasteNat (pasteNat (B.actNat (idNat f) (F.χNat (𝟙 x) y))
          (F.χNat f (A.actHom (𝟙 x) y)))
        (F.toPseudofunctor.mapSquare (moduleActNat A β x f y)))
      (passSquare F β x c m).hom (passSquare F β x c' m').hom :=
  compOver_squareComm F (liftCell_naturality F f (𝟙 x) y)
    (compOver_squareComm F (passNat_squareComm F (β.bNat f (𝟙 x)) y)
      (SquareComm.inv (F.ω x c m) (F.ω x c' m') (F.ω_naturality (𝟙 x) f y)))

/-- The cell between the two composites of comparisons. -/
def passComparison (x c : C) (m : M) :
    (moduleActApp B β x c (F.obj m) ≫ B.actHom (𝟙 x) (F.χApp c m)) ≫ F.χApp x (A.actObj c m) ≅
      B.actHom (𝟙 c) (F.χApp x m) ≫ F.χApp c (A.actObj x m) ≫
        F.map (moduleActApp A β x c m) :=
  α_ _ _ _ ≪≫ passSquare F β x c m ≪≫ α_ _ _ _

/-- **The cell is natural** in `c` and the point. -/
theorem passComparison_naturality (x : C) {c c' : C} {m m' : M} (f : c ⟶ c') (y : m ⟶ m') :
    SquareComm
      (pasteNat (pasteNat (moduleActNat B β x f (F.map y)) (B.actNat (idNat (𝟙 x)) (F.χNat f y)))
        (F.χNat (𝟙 x) (A.actHom f y)))
      (pasteNat (B.actNat (idNat f) (F.χNat (𝟙 x) y))
        (pasteNat (F.χNat f (A.actHom (𝟙 x) y))
          (F.toPseudofunctor.mapSquare (moduleActNat A β x f y))))
      (passComparison F β x c m).hom (passComparison F β x c' m').hom :=
  (SquareComm.associator_hom _ _ _).comp <|
    (passSquare_naturality F β x f y).comp (SquareComm.associator_hom _ _ _)

end FarTopology.Fusion

end
