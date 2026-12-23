/-
Trifunctors between tricategories in algebraic form.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Tricategory.Algebraic

/-!
# Trifunctors between tricategories in algebraic form

* `StatementNotions.AlgebraicTrifunctor`: the trifunctors of Gordon, Power and Street. With one object
  they are the monoidal homomorphisms.
* `StatementNotions.AlgebraicTrifunctor.HTA1`, `StatementNotions.AlgebraicTrifunctor.HTA2`: their two
  axioms.
-/

universe w v u x w' v' u' x'

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor

section Composition

variable {Obj : Type x} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c) {a b c : Obj}

/-- The composite of two invertible 3-morphisms, each between composites of three 2-morphisms. -/
def compIso33 {f₀ f₁ f₂ f₃ f₁' f₂' : Hom a b} {g₀ g₁ g₂ g₃ g₁' g₂' : Hom b c} {x₁ : f₀ ⟶ f₁}
    {x₂ : f₁ ⟶ f₂} {x₃ : f₂ ⟶ f₃} {y₁ : f₀ ⟶ f₁'} {y₂ : f₁' ⟶ f₂'} {y₃ : f₂' ⟶ f₃} {z₁ : g₀ ⟶ g₁}
    {z₂ : g₁ ⟶ g₂} {z₃ : g₂ ⟶ g₃} {w₁ : g₀ ⟶ g₁'} {w₂ : g₁' ⟶ g₂'} {w₃ : g₂' ⟶ g₃}
    (e₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (e₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃) :
    compHom comp x₁ z₁ ≫ compHom comp x₂ z₂ ≫ compHom comp x₃ z₃ ≅
      compHom comp y₁ w₁ ≫ compHom comp y₂ w₂ ≫ compHom comp y₃ w₃ :=
  whiskerLeftIso _ (compTensorator comp x₂ x₃ z₂ z₃) ≪≫ compTensorator comp x₁ _ z₁ _ ≪≫
    compHomIso comp e₁ e₂ ≪≫ (compTensorator comp y₁ _ w₁ _).symm ≪≫
    whiskerLeftIso _ (compTensorator comp y₂ y₃ w₂ w₃).symm

/-- The composite of two invertible 3-morphisms, each from a 2-morphism to a composite of three. -/
def compIso13 {f₀ f₁ f₂ f₃ : Hom a b} {g₀ g₁ g₂ g₃ : Hom b c} {x : f₀ ⟶ f₃} {y₁ : f₀ ⟶ f₁}
    {y₂ : f₁ ⟶ f₂} {y₃ : f₂ ⟶ f₃} {z : g₀ ⟶ g₃} {w₁ : g₀ ⟶ g₁} {w₂ : g₁ ⟶ g₂} {w₃ : g₂ ⟶ g₃}
    (e₁ : x ≅ y₁ ≫ y₂ ≫ y₃) (e₂ : z ≅ w₁ ≫ w₂ ≫ w₃) :
    compHom comp x z ≅ compHom comp y₁ w₁ ≫ compHom comp y₂ w₂ ≫ compHom comp y₃ w₃ :=
  compHomIso comp e₁ e₂ ≪≫ (compTensorator comp y₁ _ w₁ _).symm ≪≫
    whiskerLeftIso _ (compTensorator comp y₂ y₃ w₂ w₃).symm

end Composition

section RightUnitor

variable (S : AlgebraicTricategory.{w, v, u, x}) {a b c : S.Obj}

/-- The right unitor in the direction `f ⟶ f ⊗ I`, a component of the adjoint inverse. -/
def rInvApp (f : S.Hom a b) : f ⟶ compObj S.comp f (idObj S.id b) :=
  (S.rightUnitor a b).inv.app f

/-- The unit of the adjoint equivalence of the right unitor, inverted. -/
def rUnitIso (f : S.Hom a b) :
    rApp S.rightUnitor f ≫ rInvApp S f ≅ 𝟙 (compObj S.comp f (idObj S.id b)) where
  hom := (S.rightUnitor a b).unit.inv.as.app f
  inv := (S.rightUnitor a b).unit.hom.as.app f
  hom_inv_id := congrArg (fun m => m.as.app f) (S.rightUnitor a b).unit.inv_hom_id
  inv_hom_id := congrArg (fun m => m.as.app f) (S.rightUnitor a b).unit.hom_inv_id

/-- The counit of the adjoint equivalence of the right unitor. -/
def rCounitIso (f : S.Hom a b) : rInvApp S f ≫ rApp S.rightUnitor f ≅ 𝟙 f where
  hom := (S.rightUnitor a b).counit.hom.as.app f
  inv := (S.rightUnitor a b).counit.inv.as.app f
  hom_inv_id := congrArg (fun m => m.as.app f) (S.rightUnitor a b).counit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app f) (S.rightUnitor a b).counit.inv_hom_id

/-- The middle unit cell, closed up to an automorphism of `f ⊗ g` by the counit of the right
unitor. -/
def μFig (f : S.Hom a b) (g : S.Hom b c) :
    compHom S.comp (rInvApp S f) (𝟙 g) ≫ assocApp S.associator f (idObj S.id b) g ≫
        compHom S.comp (𝟙 f) (lApp S.leftUnitor g) ≅ 𝟙 (compObj S.comp f g) :=
  whiskerLeftIso _ (S.middleUnit f g) ≪≫ compTensorator S.comp _ _ _ _ ≪≫
    compHomIso S.comp (rCounitIso S f) (λ_ (𝟙 g)) ≪≫ compIdIso S.comp f g

end RightUnitor

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)}

variable (F) in
/-- The comparisons of the composites, `F f ⊗ F g ⟶ F (f ⊗ g)`. -/
abbrev CompComparison :=
  ∀ a b c, (prodMap (F a b) (F b c)).comp (T.comp (obj a) (obj b) (obj c)) ⟶
    (S.comp a b c).comp (F a c)

variable (F) in
/-- The comparisons of the identities, `I ⟶ F I`. -/
abbrev UnitComparison :=
  ∀ a, T.id (obj a) ⟶ (S.id a).comp (F a a)

variable (χ : CompComparison F) (ι : UnitComparison F) {a b c d e : S.Obj}

/-- The component of `χ` at two composable 1-morphisms. -/
def χApp (f : S.Hom a b) (g : S.Hom b c) :
    compObj T.comp ((F a b).obj f) ((F b c).obj g) ⟶ (F a c).obj (compObj S.comp f g) :=
  (χ a b c).app (f, g)

/-- The naturality square of `χ`. -/
def χNat {f f' : S.Hom a b} {g g' : S.Hom b c} (y : f ⟶ f') (z : g ⟶ g') :
    compHom T.comp ((F a b).map y) ((F b c).map z) ≫ χApp χ f' g' ≅
      χApp χ f g ≫ (F a c).map (compHom S.comp y z) :=
  (χ a b c).naturality (y ×ₘ z)

/-- The component of `ι` at an object. -/
def ιApp (a : S.Obj) : idObj T.id (obj a) ⟶ (F a a).obj (idObj S.id a) :=
  (ι a).app pt

/-- The naturality square of `ι`. -/
def ιNat (a : S.Obj) :
    idHom T.id (obj a) ≫ ιApp ι a ≅ ιApp ι a ≫ (F a a).map (idHom S.id a) :=
  (ι a).naturality (𝟙 pt)

/-- The cells `ω` of a trifunctor at three composable 1-morphisms. -/
abbrev AssocCell (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d) :=
  compHom T.comp (χApp χ f g) (𝟙 ((F c d).obj h)) ≫ χApp χ (compObj S.comp f g) h ≫
      (F a d).map (assocApp S.associator f g h) ≅
    assocApp T.associator ((F a b).obj f) ((F b c).obj g) ((F c d).obj h) ≫
      compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ g h) ≫ χApp χ f (compObj S.comp g h)

/-- The cells `γ` of a trifunctor at a 1-morphism. -/
abbrev LeftCell (f : S.Hom a b) :=
  lApp T.leftUnitor ((F a b).obj f) ≅ compHom T.comp (ιApp ι a) (𝟙 ((F a b).obj f)) ≫
    χApp χ (idObj S.id a) f ≫ (F a b).map (lApp S.leftUnitor f)

/-- The cells `δ` of a trifunctor at a 1-morphism, for right unitors `f ⊗ I ⟶ f`. -/
abbrev RightCell (f : S.Hom a b) :=
  compHom T.comp (𝟙 ((F a b).obj f)) (ιApp ι b) ≫ χApp χ f (idObj S.id b) ≫
    (F a b).map (rApp S.rightUnitor f) ≅ rApp T.rightUnitor ((F a b).obj f)

section Naturality

variable {χ ι}

/-- The cells `ω` are natural. -/
def AssocNatural (ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d),
    AssocCell χ f g h) : Prop :=
  ∀ {a b c d : S.Obj} {f f' : S.Hom a b} {g g' : S.Hom b c} {h h' : S.Hom c d} (x : f ⟶ f')
    (y : g ⟶ g') (z : h ⟶ h'),
    compHom T.comp (compHom T.comp ((F a b).map x) ((F b c).map y)) ((F c d).map z) ◁
          (ω f' g' h').hom ≫
        (pasteNat (assocNat T.associator ((F a b).map x) ((F b c).map y) ((F c d).map z))
          (pasteNat (compNat T.comp (idNat ((F a b).map x)) (χNat χ y z))
            (χNat χ x (compHom S.comp y z)))).hom =
      (pasteNat (compNat T.comp (χNat χ x y) (idNat ((F c d).map z)))
          (pasteNat (χNat χ (compHom S.comp x y) z)
            ((F a d).mapSquare (assocNat S.associator x y z)))).hom ≫
        (ω f g h).hom ▷ (F a d).map (compHom S.comp x (compHom S.comp y z))

/-- The cells `γ` are natural. -/
def LeftNatural (γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f) : Prop :=
  ∀ {a b : S.Obj} {f f' : S.Hom a b} (x : f ⟶ f'),
    compHom T.comp (idHom T.id (obj a)) ((F a b).map x) ◁ (γ f').hom ≫
        (pasteNat (compNat T.comp (ιNat ι a) (idNat ((F a b).map x)))
          (pasteNat (χNat χ (idHom S.id a) x) ((F a b).mapSquare (lNat S.leftUnitor x)))).hom =
      (lNat T.leftUnitor ((F a b).map x)).hom ≫ (γ f).hom ▷ (F a b).map x

/-- The cells `δ` are natural. -/
def RightNatural (δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f) : Prop :=
  ∀ {a b : S.Obj} {f f' : S.Hom a b} (x : f ⟶ f'),
    compHom T.comp ((F a b).map x) (idHom T.id (obj b)) ◁ (δ f').hom ≫
        (rNat T.rightUnitor ((F a b).map x)).hom =
      (pasteNat (compNat T.comp (idNat ((F a b).map x)) (ιNat ι b))
          (pasteNat (χNat χ x (idHom S.id b)) ((F a b).mapSquare (rNat S.rightUnitor x)))).hom ≫
        (δ f).hom ▷ (F a b).map x

end Naturality

section Axioms

variable {χ ι} (ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d),
    AssocCell χ f g h) (γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f)
  (δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f)

/-- The right unit cell for the unitors `f ⟶ f ⊗ I`: the mate of the inverse of `δ`. -/
def δFig (f : S.Hom a b) :
    (F a b).map (rInvApp S f) ≅ rInvApp T ((F a b).obj f) ≫
      compHom T.comp (𝟙 ((F a b).obj f)) (ιApp ι b) ≫ χApp χ f (idObj S.id b) :=
  (λ_ _).symm ≪≫ whiskerRightIso (rCounitIso T ((F a b).obj f)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (δ f).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (((F a b).mapComp _ _).symm ≪≫
        (F a b).map₂Iso (rUnitIso S f) ≪≫ (F a b).mapId _) ≪≫ ρ_ _))

section HTA1

variable (χ) (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d) (k : S.Hom d e)

/-- The path `(χ ⊗ 1) ⊗ 1, χ ⊗ 1, χ, F (a ⊗ 1), F a, F (1 ⊗ a)` at which both sides of (HTA1)
start. -/
abbrev hta1Source :
    compObj T.comp (compObj T.comp (compObj T.comp ((F a b).obj f) ((F b c).obj g))
        ((F c d).obj h)) ((F d e).obj k) ⟶
      (F a e).obj (compObj S.comp f (compObj S.comp g (compObj S.comp h k))) :=
  compHom T.comp (compHom T.comp (χApp χ f g) (𝟙 ((F c d).obj h))) (𝟙 ((F d e).obj k)) ≫
    compHom T.comp (χApp χ (compObj S.comp f g) h) (𝟙 ((F d e).obj k)) ≫
    χApp χ (compObj S.comp (compObj S.comp f g) h) k ≫
    (F a e).map (compHom S.comp (assocApp S.associator f g h) (𝟙 k)) ≫
    (F a e).map (assocApp S.associator f (compObj S.comp g h) k) ≫
    (F a e).map (compHom S.comp (𝟙 f) (assocApp S.associator g h k))

/-- The path `a′, a′, 1 ⊗ (1 ⊗ χ), 1 ⊗ χ, χ` at which both sides of (HTA1) end. -/
abbrev hta1Target :
    compObj T.comp (compObj T.comp (compObj T.comp ((F a b).obj f) ((F b c).obj g))
        ((F c d).obj h)) ((F d e).obj k) ⟶
      (F a e).obj (compObj S.comp f (compObj S.comp g (compObj S.comp h k))) :=
  assocApp T.associator (compObj T.comp ((F a b).obj f) ((F b c).obj g)) ((F c d).obj h)
      ((F d e).obj k) ≫
    assocApp T.associator ((F a b).obj f) ((F b c).obj g)
      (compObj T.comp ((F c d).obj h) ((F d e).obj k)) ≫
    compHom T.comp (𝟙 ((F a b).obj f)) (compHom T.comp (𝟙 ((F b c).obj g)) (χApp χ h k)) ≫
    compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ g (compObj S.comp h k)) ≫
    χApp χ f (compObj S.comp g (compObj S.comp h k))

variable {χ}

/-- The side of (HTA1) through the pentagonator of the target and three cells `ω`, with the
naturality squares of `χ` and of the associator written out. -/
def hta1Left : hta1Source χ f g h k ⟶ hta1Target χ f g h k :=
  𝟙 _ ⊗≫
    (compHom T.comp (compHom T.comp (χApp χ f g) (𝟙 ((F c d).obj h))) (𝟙 ((F d e).obj k)) ≫
      compHom T.comp (χApp χ (compObj S.comp f g) h) (𝟙 ((F d e).obj k))) ◁
      ((χNat χ (assocApp S.associator f g h) (𝟙 k)).inv ≫
        (compHomIso T.comp (Iso.refl _) ((F d e).mapId k)).hom ▷
          χApp χ (compObj S.comp f (compObj S.comp g h)) k) ▷
      ((F a e).map (assocApp S.associator f (compObj S.comp g h) k) ≫
        (F a e).map (compHom S.comp (𝟙 f) (assocApp S.associator g h k))) ⊗≫
    (compIso33 T.comp (ω f g h) (Iso.refl (𝟙 ((F d e).obj k) ≫ 𝟙 _ ≫ 𝟙 _))).hom ▷
      (χApp χ (compObj S.comp f (compObj S.comp g h)) k ≫
        (F a e).map (assocApp S.associator f (compObj S.comp g h) k) ≫
        (F a e).map (compHom S.comp (𝟙 f) (assocApp S.associator g h k))) ⊗≫
    (compHom T.comp (assocApp T.associator ((F a b).obj f) ((F b c).obj g) ((F c d).obj h))
          (𝟙 ((F d e).obj k)) ≫
        compHom T.comp (compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ g h)) (𝟙 ((F d e).obj k))) ◁
      (ω f (compObj S.comp g h) k).hom ▷
        (F a e).map (compHom S.comp (𝟙 f) (assocApp S.associator g h k)) ⊗≫
    compHom T.comp (assocApp T.associator ((F a b).obj f) ((F b c).obj g) ((F c d).obj h))
        (𝟙 ((F d e).obj k)) ◁
      (assocNat T.associator (𝟙 ((F a b).obj f)) (χApp χ g h) (𝟙 ((F d e).obj k))).hom ▷
      (compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ (compObj S.comp g h) k) ≫
        χApp χ f (compObj S.comp (compObj S.comp g h) k) ≫
        (F a e).map (compHom S.comp (𝟙 f) (assocApp S.associator g h k))) ⊗≫
    (compHom T.comp (assocApp T.associator ((F a b).obj f) ((F b c).obj g) ((F c d).obj h))
          (𝟙 ((F d e).obj k)) ≫
        assocApp T.associator ((F a b).obj f) (compObj T.comp ((F b c).obj g) ((F c d).obj h))
          ((F d e).obj k) ≫
        compHom T.comp (𝟙 ((F a b).obj f)) (compHom T.comp (χApp χ g h) (𝟙 ((F d e).obj k))) ≫
        compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ (compObj S.comp g h) k)) ◁
      ((χNat χ (𝟙 f) (assocApp S.associator g h k)).inv ≫
        (compHomIso T.comp ((F a b).mapId f) (Iso.refl _)).hom ▷
          χApp χ f (compObj S.comp g (compObj S.comp h k))) ⊗≫
    (compHom T.comp (assocApp T.associator ((F a b).obj f) ((F b c).obj g) ((F c d).obj h))
          (𝟙 ((F d e).obj k)) ≫
        assocApp T.associator ((F a b).obj f) (compObj T.comp ((F b c).obj g) ((F c d).obj h))
          ((F d e).obj k)) ◁
      (compIso33 T.comp (Iso.refl (𝟙 ((F a b).obj f) ≫ 𝟙 _ ≫ 𝟙 _)) (ω g h k)).hom ▷
        χApp χ f (compObj S.comp g (compObj S.comp h k)) ⊗≫
    (T.pentagonator ((F a b).obj f) ((F b c).obj g) ((F c d).obj h) ((F d e).obj k)).hom ▷
      (compHom T.comp (𝟙 ((F a b).obj f)) (compHom T.comp (𝟙 ((F b c).obj g)) (χApp χ h k)) ≫
        compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ g (compObj S.comp h k)) ≫
        χApp χ f (compObj S.comp g (compObj S.comp h k))) ⊗≫ 𝟙 _

/-- The side of (HTA1) through `F` of the pentagonator of the source and two cells `ω`. -/
def hta1Right : hta1Source χ f g h k ⟶ hta1Target χ f g h k :=
  𝟙 _ ⊗≫
    (compHom T.comp (compHom T.comp (χApp χ f g) (𝟙 ((F c d).obj h))) (𝟙 ((F d e).obj k)) ≫
        compHom T.comp (χApp χ (compObj S.comp f g) h) (𝟙 ((F d e).obj k)) ≫
        χApp χ (compObj S.comp (compObj S.comp f g) h) k) ◁
      (((F a e).mapComp₃ _ _ _).inv ≫ (F a e).map₂ (S.pentagonator f g h k).hom ≫
        ((F a e).mapComp _ _).hom) ⊗≫
    compHom T.comp (compHom T.comp (χApp χ f g) (𝟙 ((F c d).obj h))) (𝟙 ((F d e).obj k)) ◁
      (ω (compObj S.comp f g) h k).hom ▷
        (F a e).map (assocApp S.associator f g (compObj S.comp h k)) ⊗≫
    ((assocNat T.associator (χApp χ f g) (𝟙 ((F c d).obj h)) (𝟙 ((F d e).obj k))).hom ≫
        assocApp T.associator (compObj T.comp ((F a b).obj f) ((F b c).obj g)) ((F c d).obj h)
            ((F d e).obj k) ◁
          (compHomIso T.comp (Iso.refl (χApp χ f g))
            (compIdIso T.comp ((F c d).obj h) ((F d e).obj k))).hom) ▷
      (compHom T.comp (𝟙 ((F a c).obj (compObj S.comp f g))) (χApp χ h k) ≫
        χApp χ (compObj S.comp f g) (compObj S.comp h k) ≫
        (F a e).map (assocApp S.associator f g (compObj S.comp h k))) ⊗≫
    assocApp T.associator (compObj T.comp ((F a b).obj f) ((F b c).obj g)) ((F c d).obj h)
        ((F d e).obj k) ◁
      (compNat T.comp (idNat (χApp χ f g)) (idNat (χApp χ h k)).symm).hom ▷
      (χApp χ (compObj S.comp f g) (compObj S.comp h k) ≫
        (F a e).map (assocApp S.associator f g (compObj S.comp h k))) ⊗≫
    (assocApp T.associator (compObj T.comp ((F a b).obj f) ((F b c).obj g)) ((F c d).obj h)
          ((F d e).obj k) ≫
        compHom T.comp (𝟙 (compObj T.comp ((F a b).obj f) ((F b c).obj g))) (χApp χ h k)) ◁
      (ω f g (compObj S.comp h k)).hom ⊗≫
    assocApp T.associator (compObj T.comp ((F a b).obj f) ((F b c).obj g)) ((F c d).obj h)
        ((F d e).obj k) ◁
      ((compHomIso T.comp (compIdIso T.comp ((F a b).obj f) ((F b c).obj g)).symm
            (Iso.refl (χApp χ h k))).hom ▷
          assocApp T.associator ((F a b).obj f) ((F b c).obj g) ((F c e).obj (compObj S.comp h k)) ≫
        (assocNat T.associator (𝟙 ((F a b).obj f)) (𝟙 ((F b c).obj g)) (χApp χ h k)).hom) ▷
      (compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ g (compObj S.comp h k)) ≫
        χApp χ f (compObj S.comp g (compObj S.comp h k))) ⊗≫ 𝟙 _

end HTA1

section HTA2

variable (f : S.Hom a b) (g : S.Hom b c)

variable (χ) in
/-- The path `χ, F (r• ⊗ 1), F a, F (1 ⊗ l)` at which both sides of (HTA2) start; both end at
`χ`. -/
abbrev hta2Source :
    compObj T.comp ((F a b).obj f) ((F b c).obj g) ⟶ (F a c).obj (compObj S.comp f g) :=
  χApp χ f g ≫ (F a c).map (compHom S.comp (rInvApp S f) (𝟙 g)) ≫
    (F a c).map (assocApp S.associator f (idObj S.id b) g) ≫
    (F a c).map (compHom S.comp (𝟙 f) (lApp S.leftUnitor g))

/-- The side of (HTA2) through `δ`, `ω`, `γ` and the middle unit cell of the target. -/
def hta2Left : hta2Source χ f g ⟶ χApp χ f g :=
  𝟙 _ ⊗≫
    ((χNat χ (rInvApp S f) (𝟙 g)).inv ≫
        (compHomIso T.comp (Iso.refl _) ((F b c).mapId g)).hom ▷
          χApp χ (compObj S.comp f (idObj S.id b)) g) ▷
      ((F a c).map (assocApp S.associator f (idObj S.id b) g) ≫
        (F a c).map (compHom S.comp (𝟙 f) (lApp S.leftUnitor g))) ⊗≫
    (compIso13 T.comp (δFig δ f)
        (λ_ (𝟙 ((F b c).obj g) ≫ 𝟙 ((F b c).obj g)) ≪≫ λ_ (𝟙 ((F b c).obj g))).symm).hom ▷
      (χApp χ (compObj S.comp f (idObj S.id b)) g ≫
        (F a c).map (assocApp S.associator f (idObj S.id b) g) ≫
        (F a c).map (compHom S.comp (𝟙 f) (lApp S.leftUnitor g))) ⊗≫
    (compHom T.comp (rInvApp T ((F a b).obj f)) (𝟙 ((F b c).obj g)) ≫
        compHom T.comp (compHom T.comp (𝟙 ((F a b).obj f)) (ιApp ι b)) (𝟙 ((F b c).obj g))) ◁
      (ω f (idObj S.id b) g).hom ▷ (F a c).map (compHom S.comp (𝟙 f) (lApp S.leftUnitor g)) ⊗≫
    compHom T.comp (rInvApp T ((F a b).obj f)) (𝟙 ((F b c).obj g)) ◁
      (assocNat T.associator (𝟙 ((F a b).obj f)) (ιApp ι b) (𝟙 ((F b c).obj g))).hom ▷
      (compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ (idObj S.id b) g) ≫
        χApp χ f (compObj S.comp (idObj S.id b) g) ≫
        (F a c).map (compHom S.comp (𝟙 f) (lApp S.leftUnitor g))) ⊗≫
    (compHom T.comp (rInvApp T ((F a b).obj f)) (𝟙 ((F b c).obj g)) ≫
        assocApp T.associator ((F a b).obj f) (idObj T.id (obj b)) ((F b c).obj g) ≫
        compHom T.comp (𝟙 ((F a b).obj f)) (compHom T.comp (ιApp ι b) (𝟙 ((F b c).obj g))) ≫
        compHom T.comp (𝟙 ((F a b).obj f)) (χApp χ (idObj S.id b) g)) ◁
      ((χNat χ (𝟙 f) (lApp S.leftUnitor g)).inv ≫
        (compHomIso T.comp ((F a b).mapId f) (Iso.refl _)).hom ▷ χApp χ f g) ⊗≫
    (compHom T.comp (rInvApp T ((F a b).obj f)) (𝟙 ((F b c).obj g)) ≫
        assocApp T.associator ((F a b).obj f) (idObj T.id (obj b)) ((F b c).obj g)) ◁
      (compIso13 T.comp
        (λ_ (𝟙 ((F a b).obj f) ≫ 𝟙 ((F a b).obj f)) ≪≫ λ_ (𝟙 ((F a b).obj f))).symm
        (γ g)).inv ▷ χApp χ f g ⊗≫
    (μFig T ((F a b).obj f) ((F b c).obj g)).hom ▷ χApp χ f g ⊗≫ 𝟙 _

variable (χ) in
/-- The side of (HTA2) through `F` of the middle unit cell of the source. -/
def hta2Right : hta2Source χ f g ⟶ χApp χ f g :=
  𝟙 _ ⊗≫
    χApp χ f g ◁ (((F a c).mapComp₃ _ _ _).inv ≫ (F a c).map₂ (μFig S f g).hom ≫
      ((F a c).mapId (compObj S.comp f g)).hom) ⊗≫ 𝟙 _

end HTA2

/-- The axiom (HTA1): at four composable 1-morphisms, the pasting of three cells `ω` with the
pentagonator of the target is equal to that of two cells `ω` with the image of the pentagonator of
the source. -/
def HTA1 : Prop :=
  ∀ {a b c d e : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d) (k : S.Hom d e),
    hta1Left ω f g h k = hta1Right ω f g h k

/-- The axiom (HTA2): at two composable 1-morphisms, the pasting of `δ`, `ω` and `γ` with the middle
unit cell of the target is equal to the image of the middle unit cell of the source. -/
def HTA2 : Prop :=
  ∀ {a b c : S.Obj} (f : S.Hom a b) (g : S.Hom b c), hta2Left ω γ δ f g = hta2Right χ f g

end Axioms

end StatementNotions.AlgebraicTrifunctor

namespace StatementNotions

open AlgebraicTrifunctor

/-- The trifunctors of Gordon, Power and Street between tricategories in algebraic form that take
the values `obj` at the objects: pseudofunctors on the bicategories of morphisms, adjoint
equivalences `χ : F f ⊗ F g ⟶ F (f ⊗ g)` and `ι : I ⟶ F I`, and invertible modifications `ω`, `γ`
and `δ` that satisfy two axioms. With one object, they are the monoidal homomorphisms. -/
structure AlgebraicTrifunctor (S : AlgebraicTricategory.{w, v, u, x})
    (T : AlgebraicTricategory.{w', v', u', x'}) (obj : S.Obj → T.Obj) where
  /-- The pseudofunctors on the bicategories of morphisms. -/
  hom (a b : S.Obj) : S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)
  /-- The comparison of the composites, an adjoint equivalence. -/
  χ (a b c : S.Obj) : Bicategory.Equivalence
    ((prodMap (hom a b) (hom b c)).comp (T.comp (obj a) (obj b) (obj c)))
    ((S.comp a b c).comp (hom a c))
  /-- The comparison of the identities, an adjoint equivalence. -/
  ι (a : S.Obj) : Bicategory.Equivalence (T.id (obj a)) ((S.id a).comp (hom a a))
  /-- The invertible modification `ω`. -/
  ω {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d) :
    AssocCell (fun a b c => (χ a b c).hom) f g h
  ω_naturality : AssocNatural ω
  /-- The invertible modification `γ`. -/
  γ {a b : S.Obj} (f : S.Hom a b) :
    LeftCell (fun a b c => (χ a b c).hom) (fun a => (ι a).hom) f
  γ_naturality : LeftNatural γ
  /-- The invertible modification `δ`. -/
  δ {a b : S.Obj} (f : S.Hom a b) :
    RightCell (fun a b c => (χ a b c).hom) (fun a => (ι a).hom) f
  δ_naturality : RightNatural δ
  hta1 : HTA1 ω
  hta2 : HTA2 ω γ δ

end StatementNotions
