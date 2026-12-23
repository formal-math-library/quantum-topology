/-
The compatibility data of an extension with a given lift.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralLift
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedTensorator
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedToGraded

/-!
# The compatibility data of an extension with a given lift

In a braided crossed extension with lift `L` the crossed braiding of an object of degree `g` with
an object of `C`, followed by the identification of the translation with `L_g`, is a compatible
family of isomorphisms `X ⊗ b ≅ L_g(b) ⊗ X`.

* `TensorCat.BraidedGCrossed.braiding_one_tensor`: the braiding of `U ⊗ X` for `U` of degree one.
* `TensorCat.LiftedExtension.liftCompat`: the compatible family.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u t

section Generic

variable {A : Type*} [Category A] [MonoidalCategory A]

private theorem crossing_natural {X X' Y P Q : A} (f : X ⟶ X') (c : X ⊗ Y ⟶ P ⊗ X)
    (c' : X' ⊗ Y ⟶ P ⊗ X') (ℓ : P ⟶ Q) (n : f ▷ Y ≫ c' = c ≫ P ◁ f) :
    f ▷ Y ≫ c' ≫ ℓ ▷ X' = (c ≫ ℓ ▷ X) ≫ Q ◁ f := by
  rw [reassoc_of% n, Category.assoc, whisker_exchange]

private theorem crossing_natural_obj {X Y Y' P P' Q Q' : A} (u : Y ⟶ Y') (c : X ⊗ Y ⟶ P ⊗ X)
    (c' : X ⊗ Y' ⟶ P' ⊗ X) (ℓ : P ⟶ Q) (ℓ' : P' ⟶ Q') (v : P ⟶ P') (w : Q ⟶ Q')
    (n : X ◁ u ≫ c' = c ≫ v ▷ X) (h : v ≫ ℓ' = ℓ ≫ w) :
    X ◁ u ≫ c' ≫ ℓ' ▷ X = (c ≫ ℓ ▷ X) ≫ w ▷ X := by
  rw [reassoc_of% n, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, h]

private theorem crossing_tensor_right {X U Y P Q : A} (c : (X ⊗ U) ⊗ Y ⟶ P ⊗ (X ⊗ U))
    (s : U ⊗ Y ⟶ Y ⊗ U) (c₁ : X ⊗ Y ⟶ P ⊗ X) (ℓ : P ⟶ Q)
    (e : (α_ X U Y).inv ≫ c ≫ (α_ P X U).inv = X ◁ s ≫ (α_ X Y U).inv ≫ c₁ ▷ U) :
    c ≫ ℓ ▷ (X ⊗ U) = (α_ X U Y).hom ≫ X ◁ s ≫ (α_ X Y U).inv ≫ (c₁ ≫ ℓ ▷ X) ▷ U ≫
      (α_ Q X U).hom := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left, ← reassoc_of% e]
  simp

private theorem crossing_tensor_left {X U Y P Q : A} (c : (U ⊗ X) ⊗ Y ⟶ P ⊗ (U ⊗ X))
    (c₁ : X ⊗ Y ⟶ P ⊗ X) (s : U ⊗ P ⟶ P ⊗ U) (s' : U ⊗ Q ⟶ Q ⊗ U) (ℓ : P ⟶ Q)
    (e : (α_ U X Y).inv ≫ c ≫ (α_ P U X).inv = U ◁ c₁ ≫ (α_ U P X).inv ≫ s ▷ X)
    (n : U ◁ ℓ ≫ s' = s ≫ ℓ ▷ U) :
    c ≫ ℓ ▷ (U ⊗ X) = (α_ U X Y).hom ≫ U ◁ (c₁ ≫ ℓ ▷ X) ≫ (α_ U Q X).inv ≫ s' ▷ X ≫
      (α_ Q U X).hom := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, n, comp_whiskerRight_assoc, associator_naturality_left,
    ← reassoc_of% e]
  simp

private theorem crossing_monoidal {X B B' B'' P P' R P'' Q Q' Q'' : A} (c : X ⊗ B ⟶ P ⊗ X)
    (c' : X ⊗ B' ⟶ P' ⊗ X) (cT : X ⊗ (B ⊗ B') ⟶ R ⊗ X) (c'' : X ⊗ B'' ⟶ P'' ⊗ X)
    (m : B ⊗ B' ⟶ B'') (d : R ⟶ P ⊗ P') (d' : P ⊗ P' ⟶ R) (v : R ⟶ P'') (ℓ : P ⟶ Q)
    (ℓ' : P' ⟶ Q') (ℓ'' : P'' ⟶ Q'') (M : Q ⊗ Q' ⟶ Q'')
    (e : (α_ X B B').hom ≫ cT ≫ d ▷ X ≫ (α_ P P' X).hom =
      c ▷ B' ≫ (α_ P X B').hom ≫ P ◁ c')
    (n : X ◁ m ≫ c'' = cT ≫ v ▷ X) (k : d' ≫ v ≫ ℓ'' = (ℓ ⊗ₘ ℓ') ≫ M) (hd : d ≫ d' = 𝟙 R) :
    ((α_ X B B').inv ≫ (c ≫ ℓ ▷ X) ▷ B' ≫ (α_ Q X B').hom ≫ Q ◁ (c' ≫ ℓ' ▷ X) ≫
        (α_ Q Q' X).inv) ≫ M ▷ X = X ◁ m ≫ c'' ≫ ℓ'' ▷ X := by
  have h : (c ≫ ℓ ▷ X) ▷ B' ≫ (α_ Q X B').hom ≫ Q ◁ (c' ≫ ℓ' ▷ X) ≫ (α_ Q Q' X).inv =
      c ▷ B' ≫ (α_ P X B').hom ≫ P ◁ c' ≫ (α_ P P' X).inv ≫ (ℓ ⊗ₘ ℓ') ▷ X := by
    rw [MonoidalCategory.tensorHom_def]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_middle,
      associator_inv_naturality_left_assoc]
  rw [reassoc_of% n, Category.assoc, h]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← k, ← reassoc_of% e, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight, reassoc_of% hd, comp_whiskerRight]

private theorem crossing_multiplicative {X Y B Ph Qh Pgh R Rg' Qg Qgh : A}
    (cgh : (X ⊗ Y) ⊗ B ⟶ Pgh ⊗ (X ⊗ Y)) (ch : Y ⊗ B ⟶ Ph ⊗ Y) (cg : X ⊗ Ph ⟶ R ⊗ X)
    (cg' : X ⊗ Qh ⟶ Rg' ⊗ X) (ℓh : Ph ⟶ Qh) (v : R ⟶ Rg') (ℓg : Rg' ⟶ Qg) (T : Qg ⟶ Qgh)
    (ℓgh : Pgh ⟶ Qgh) (γ : R ⟶ Pgh) (γ' : Pgh ⟶ R)
    (e : (α_ X Y B).inv ≫ cgh ≫ γ' ▷ (X ⊗ Y) ≫ (α_ R X Y).inv =
      X ◁ ch ≫ (α_ X Ph Y).inv ≫ cg ▷ Y)
    (n : X ◁ ℓh ≫ cg' = cg ≫ v ▷ X) (l : γ ≫ ℓgh = v ≫ ℓg ≫ T) (hγ : γ' ≫ γ = 𝟙 Pgh) :
    (α_ X Y B).hom ≫ X ◁ (ch ≫ ℓh ▷ Y) ≫ (α_ X Qh Y).inv ≫ (cg' ≫ ℓg ▷ X) ▷ Y ≫
        (α_ Qg X Y).hom ≫ T ▷ (X ⊗ Y) = cgh ≫ ℓgh ▷ (X ⊗ Y) := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, n]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, associator_naturality_left_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, ← l, ← reassoc_of% e, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight, reassoc_of% hγ]

end Generic

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The braiding of a tensor product of objects of degrees `1` and `g` is made from those of the
factors. -/
theorem braiding_one_tensor (S : BraidedGCrossed k G C) (g : G) (U X : C)
    (hU : S.grading.component 1 U) (hX : S.grading.component g X)
    (hUX : S.grading.component g (U ⊗ X)) (Y : C) :
    (α_ U X Y).inv ≫ (S.braiding g (U ⊗ X) hUX Y).hom ≫ (α_ ((S.action.F g).obj Y) U X).inv =
      U ◁ (S.braiding g X hX Y).hom ≫ (α_ U ((S.action.F g).obj Y) X).inv ≫
        (S.trivialBraiding U hU ((S.action.F g).obj Y)).hom ▷ X := by
  have hr := S.hexagon_reverse 1 g U X hU hX Y
  have hc := S.braiding_comp_eqToHom (one_mul g) (U ⊗ X) (S.grading.tensor_mem hU hX) hUX Y
  have key : eqToHom (congrArg (fun m => (S.action.F m).obj Y) (one_mul g)) =
      (S.action.γ 1 g).inv.app Y ≫ S.action.unitIso.hom.app ((S.action.F g).obj Y) := by
    rw [S.action.unitIso_hom_app_F g Y, Iso.inv_hom_id_app_assoc]
  rw [key] at hc
  dsimp only [Functor.id_obj, Functor.comp_obj] at hc hr ⊢
  rw [← hc, trivialBraiding_hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left, reassoc_of% hr]

end BraidedGCrossed

namespace LiftedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (E : LiftedExtension L)

/-- The translation of an object of `C` in an extension with lift `L` is that of `L`. -/
def liftObjIso (g : G) (b : C.carrier) :
    (E.extension.total.crossed.action.F g).obj (E.incl.obj b) ≅
      E.incl.obj ((autFunctor L g).obj b) :=
  (E.extension.total.crossed.grading.component 1).ι.mapIso ((E.liftIso g).app b)

/-- The braiding with an object of `C`, through the identification of the action with `L`. -/
def crossedLiftIso (g : G) (b : C.carrier) (X : E.extension.total.carrier)
    (hX : E.extension.total.crossed.grading.component g X) :
    X ⊗ E.incl.obj b ≅ E.incl.obj ((autFunctor L g).obj b) ⊗ X :=
  E.extension.total.crossed.braiding g X hX (E.incl.obj b) ≪≫
    whiskerRightIso (E.liftObjIso g b) X

theorem crossedLiftIso_monoidal (g : G) (b b' : C.carrier) :
    μ (E.extension.total.crossed.action.F g) (E.incl.obj b) (E.incl.obj b') ≫
        (E.extension.total.crossed.action.F g).map (μ E.incl b b') ≫
          (E.liftObjIso g (b ⊗ b')).hom =
      ((E.liftObjIso g b).hom ⊗ₘ (E.liftObjIso g b').hom) ≫
        μ E.incl ((autFunctor L g).obj b) ((autFunctor L g).obj b') ≫
          E.incl.map (μ (autFunctor L g) b b') := by
  have h := congrArg (fun f => f.hom) ((E.liftIso_monoidal g).tensor b b')
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at h
  have hμ : ∀ x y : C.carrier, μ E.incl x y = (μ E.extension.emb x y).hom := fun x y => by
    rw [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ]
    exact Category.id_comp _
  rw [hμ, hμ]
  exact (Category.assoc _ _ _).symm.trans h

/-- The braidings with the objects of `C` are compatible with the central structure and `L`. -/
def liftCompat : E.extension.centralStructure.LiftCompat L where
  iso := E.crossedLiftIso
  natural g b {_ _} hX hX' f := crossing_natural f _ _ _
    (E.extension.total.crossed.braiding_naturality_left g hX hX' f (E.incl.obj b))
  natural_obj g {_ _} f X hX := crossing_natural_obj _ _ _ _ _ _ _
    (E.extension.total.crossed.braiding_naturality_right g X hX (E.incl.map f))
    (congrArg (fun u => u.hom) ((E.liftIso g).hom.naturality f))
  tensor_right g b X U hX hU h := crossing_tensor_right _ _ _ _
    (E.extension.total.crossed.braiding_tensor_one g X U hX hU h (E.incl.obj b))
  tensor_left g b U X hU hX h := crossing_tensor_left _ _ _ _ _
    (E.extension.total.crossed.braiding_one_tensor g U X hU hX h (E.incl.obj b))
    (E.extension.total.crossed.trivialBraiding_naturality_right U hU (E.liftObjIso g b).hom)
  monoidal g b b' X hX := crossing_monoidal _ _ _ _ _ _ _ _ _ _ _ _
    (E.extension.total.crossed.hexagon_forward g X hX (E.incl.obj b) (E.incl.obj b'))
    (E.extension.total.crossed.braiding_naturality_right g X hX (μ E.incl b b'))
    (E.crossedLiftIso_monoidal g b b')
    (Functor.Monoidal.δ_μ _ _ _)
  multiplicative g h b X Y hX hY _ := crossing_multiplicative _ _ _ _ _ _ _ _ _ _ _
    (E.extension.total.crossed.hexagon_reverse g h X Y hX hY (E.incl.obj b))
    (E.extension.total.crossed.braiding_naturality_right g X hX (E.liftObjIso h b).hom)
    (E.liftIso_γ g h b) (Iso.inv_hom_id_app _ _)

end LiftedExtension

end TensorCat

end
