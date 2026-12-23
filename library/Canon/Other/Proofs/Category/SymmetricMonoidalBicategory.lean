import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Symmetric monoidal bicategories

The laws on the data of `Canon.SymmetricMonoidalBicategoryData`: the transformations and
modifications are natural, and the equations (SM1)–(SM7) hold. Each equation compares two pastings
of 2-cells with the same boundary; `⊗≫` inserts the coherence cells of the bicategory, and the
tensorator cells are written out.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

namespace SymmetricMonoidalBicategoryData

variable (B : Type u) [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The associator, the unitors and the braiding are transformations: their squares are natural in
2-cells and respect identities and composites.


-/
structure IsTransformation : Prop where
  /-- Naturality of the associator squares in 2-cells. -/
  associatorNat_natural : ∀ {a a' b b' c c' : B} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'}
    (η : f ⟶ f₁) (θ : g ⟶ g₁) (ζ : h ⟶ h₁),
    (tensorHom₂ (tensorHom₂ η θ) ζ) ▷ (associator a' b' c').hom ≫ (associatorNat f₁ g₁ h₁).hom =
      (associatorNat f g h).hom ≫ (associator a b c).hom ◁ (tensorHom₂ η (tensorHom₂ θ ζ))
  /-- The associator squares respect identities. -/
  associatorNat_id : ∀ a b c : B,
    associatorNat (𝟙 a) (𝟙 b) (𝟙 c) ≪≫
        whiskerLeftIso _ (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)) =
      whiskerRightIso (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c) _ ≪≫
        λ_ _ ≪≫ (ρ_ _).symm
  /-- The associator squares respect composites. -/
  associatorNat_comp : ∀ {a a' a'' b b' b'' c c' c'' : B} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') (h : c ⟶ c') (h' : c' ⟶ c''),
    whiskerRightIso (tensorComp (tensorHom f g) h (tensorHom f' g') h' ≪≫
          tensorIso (tensorComp f g f' g') (Iso.refl _)) _ ≪≫
        associatorNat (f ≫ f') (g ≫ g') (h ≫ h') =
      BicatSquare.comp (associatorNat f g h) (associatorNat f' g' h') ≪≫
        whiskerLeftIso _ (tensorComp f (tensorHom g h) f' (tensorHom g' h') ≪≫
          tensorIso (Iso.refl _) (tensorComp g h g' h'))
  /-- Naturality of the left unitor squares in 2-cells. -/
  leftUnitorNat_natural : ∀ {a a' : B} {f f₁ : a ⟶ a'} (η : f ⟶ f₁),
    (tensorHom₂ (𝟙 (𝟙 unit)) η) ▷ (leftUnitor a').hom ≫ (leftUnitorNat f₁).hom =
      (leftUnitorNat f).hom ≫ (leftUnitor a).hom ◁ η
  /-- The left unitor squares respect identities. -/
  leftUnitorNat_id : ∀ a : B,
    leftUnitorNat (𝟙 a) = whiskerRightIso (tensorId unit a) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  /-- The left unitor squares respect composites. -/
  leftUnitorNat_comp : ∀ {a a' a'' : B} (f : a ⟶ a') (f' : a' ⟶ a''),
    whiskerRightIso (compTensorLeft unit f f') _ ≪≫ leftUnitorNat (f ≫ f') =
      BicatSquare.comp (leftUnitorNat f) (leftUnitorNat f')
  /-- Naturality of the right unitor squares in 2-cells. -/
  rightUnitorNat_natural : ∀ {a a' : B} {f f₁ : a ⟶ a'} (η : f ⟶ f₁),
    η ▷ (rightUnitor a').hom ≫ (rightUnitorNat f₁).hom =
      (rightUnitorNat f).hom ≫ (rightUnitor a).hom ◁ (tensorHom₂ η (𝟙 (𝟙 unit)))
  /-- The right unitor squares respect identities. -/
  rightUnitorNat_id : ∀ a : B,
    rightUnitorNat (𝟙 a) ≪≫ whiskerLeftIso _ (tensorId a unit) = λ_ _ ≪≫ (ρ_ _).symm
  /-- The right unitor squares respect composites. -/
  rightUnitorNat_comp : ∀ {a a' a'' : B} (f : a ⟶ a') (f' : a' ⟶ a''),
    rightUnitorNat (f ≫ f') =
      BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f') ≪≫
        whiskerLeftIso _ (compTensorRight f f' unit)
  /-- Naturality of the braiding squares in 2-cells. -/
  braidingNat_natural : ∀ {a a' b b' : B} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    (η : f ⟶ f₁) (θ : g ⟶ g₁),
    (tensorHom₂ η θ) ▷ braiding a' b' ≫ (braidingNat f₁ g₁).hom =
      (braidingNat f g).hom ≫ braiding a b ◁ (tensorHom₂ θ η)
  /-- The braiding squares respect identities. -/
  braidingNat_id : ∀ a b : B,
    braidingNat (𝟙 a) (𝟙 b) ≪≫ whiskerLeftIso _ (tensorId b a) =
      whiskerRightIso (tensorId a b) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  /-- The braiding squares respect composites. -/
  braidingNat_comp : ∀ {a a' a'' b b' b'' : B} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b''),
    whiskerRightIso (tensorComp f g f' g') _ ≪≫ braidingNat (f ≫ f') (g ≫ g') =
      BicatSquare.comp (braidingNat f g) (braidingNat f' g') ≪≫
        whiskerLeftIso _ (tensorComp g f g' f')

/-- The seven families of coherence cells are modifications.

-/
structure IsModification : Prop where
  /-- `π` is a modification. -/
  pentagonator_natural : ∀ {a a' b b' c c' d d' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    (k : d ⟶ d'),
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (associatorNat f g h) (BicatSquare.id k))
        (BicatSquare.paste (associatorNat f (tensorHom g h) k)
          (BicatSquare.tensor (BicatSquare.id f) (associatorNat g h k))))
      (BicatSquare.paste (associatorNat (tensorHom f g) h k) (associatorNat f g (tensorHom h k)))
      (pentagonator a b c d) (pentagonator a' b' c' d')
  /-- `μ` is a modification. -/
  middleUnit_natural : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id g))
        (BicatSquare.paste (associatorNat f (𝟙 unit) g)
          (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat g))))
      (BicatSquare.id (tensorHom f g)) (middleUnit a b) (middleUnit a' b')
  /-- `λ` is a modification. -/
  leftUnit_natural : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    BicatSquare.IsCompatible
      (BicatSquare.tensor (leftUnitorNat f) (BicatSquare.id g))
      (BicatSquare.paste (associatorNat (𝟙 unit) f g) (leftUnitorNat (tensorHom f g)))
      (leftUnit a b) (leftUnit a' b')
  /-- `ρ` is a modification. -/
  rightUnit_natural : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    BicatSquare.IsCompatible
      (BicatSquare.tensor (BicatSquare.id f) (rightUnitorNat g))
      (BicatSquare.paste (rightUnitorNat (tensorHom f g)) (associatorNat f g (𝟙 unit)))
      (rightUnit a b) (rightUnit a' b')
  /-- `R` is a modification. -/
  hexagonatorForward_natural : ∀ {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat f g h)
        (BicatSquare.paste (braidingNat f (tensorHom g h)) (associatorNat g h f)))
      (BicatSquare.paste (BicatSquare.tensor (braidingNat f g) (BicatSquare.id h))
        (BicatSquare.paste (associatorNat g f h)
          (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h))))
      (hexagonatorForward a b c) (hexagonatorForward a' b' c')
  /-- `S` is a modification. -/
  hexagonatorReverse_natural : ∀ {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorInvNat f g h)
        (BicatSquare.paste (braidingNat (tensorHom f g) h) (associatorInvNat h f g)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (braidingNat g h))
        (BicatSquare.paste (associatorInvNat f h g)
          (BicatSquare.tensor (braidingNat f h) (BicatSquare.id g))))
      (hexagonatorReverse a b c) (hexagonatorReverse a' b' c')
  /-- `σ` is a modification. -/
  syllepsis_natural : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    BicatSquare.IsCompatible (BicatSquare.id (tensorHom f g))
      (BicatSquare.paste (braidingNat f g) (braidingNat g f))
      (syllepsis a b) (syllepsis a' b')

variable {B}

/-- The equation (SM1) at five objects: the two pastings on the boundary of the associahedron. -/
def SM1 (a b c d e : B) : Prop :=
  let u₁ := (tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 e))
  let u₂ := (tensorHom (associator a (tensorObj b c) d).hom (𝟙 e))
  let u₃ := (tensorHom (tensorHom (𝟙 a) (associator b c d).hom) (𝟙 e))
  let u₄ := (associator a (tensorObj b (tensorObj c d)) e).hom
  let u₅ := (tensorHom (𝟙 a) (associator b (tensorObj c d) e).hom)
  let u₆ := (tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator c d e).hom))
  let t := (associator (tensorObj (tensorObj a b) c) d e).hom ≫ (associator (tensorObj a b) c
      (tensorObj d e)).hom ≫
    (associator a b (tensorObj c (tensorObj d e))).hom
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆) ⊗≫
      u₁ ◁ u₂ ◁ (associatorNatSecond a (associator b c d).hom e).hom ▷ (u₅ ≫ u₆) ⊗≫
      u₁ ◁ u₂ ◁ (associator a (tensorObj (tensorObj b c) d) e).hom ◁
        ((comp₃TensorLeft a (tensorHom (associator b c d).hom (𝟙 e)) (associator b (tensorObj c d)
            e).hom
            (tensorHom (𝟙 b) (associator c d e).hom)).hom ≫
          (tensorHom₂ (𝟙 (𝟙 a)) (pentagonator b c d e).hom) ≫
          (compTensorLeft a (associator (tensorObj b c) d e).hom
            (associator b c (tensorObj d e)).hom).inv) ⊗≫
      u₁ ◁ (pentagonator a (tensorObj b c) d e).hom ▷
        (tensorHom (𝟙 a) (associator b c (tensorObj d e)).hom) ⊗≫
      (associatorNatFirst (associator a b c).hom d e).hom ▷
        ((associator a (tensorObj b c) (tensorObj d e)).hom ≫ (tensorHom (𝟙 a) (associator b c
            (tensorObj d e)).hom)) ⊗≫
      (associator (tensorObj (tensorObj a b) c) d e).hom ◁ (pentagonator a b c (tensorObj d
          e)).hom ⊗≫ 𝟙 t =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆) ⊗≫
      ((comp₃TensorRight (tensorHom (associator a b c).hom (𝟙 d)) (associator a (tensorObj b c)
          d).hom
          (tensorHom (𝟙 a) (associator b c d).hom) e).hom ≫
        (tensorHom₂ (pentagonator a b c d).hom (𝟙 (𝟙 e))) ≫
        (compTensorRight (associator (tensorObj a b) c d).hom
          (associator a b (tensorObj c d)).hom e).inv) ▷ (u₄ ≫ u₅ ≫ u₆) ⊗≫
      (tensorHom (associator (tensorObj a b) c d).hom (𝟙 e)) ◁ (pentagonator a b (tensorObj c d)
          e).hom ▷ u₆ ⊗≫
      (tensorHom (associator (tensorObj a b) c d).hom (𝟙 e)) ◁ (associator (tensorObj a b)
          (tensorObj c d) e).hom ◁
        (associatorNatThird a b (associator c d e).hom).inv ⊗≫
      (pentagonator (tensorObj a b) c d e).hom ▷ (associator a b (tensorObj c (tensorObj d
          e))).hom ⊗≫ 𝟙 t

/-- The equation (SM2.i), with the unit object second among four. -/
def SM2i (a c d : B) : Prop :=
  let u₁ := (tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d))
  let u₂ := (tensorHom (associator a unit c).hom (𝟙 d))
  let u₃ := (associator a (tensorObj unit c) d).hom
  let u₄ := (tensorHom (𝟙 a) (associator unit c d).hom)
  let u₅ := (tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom)
  let t := (associator a c d).hom
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ (pentagonator a unit c d).hom ▷ u₅ ⊗≫
      (associatorNatFirst (rightUnitor a).hom c d).hom ▷
        ((associator a unit (tensorObj c d)).hom ≫ u₅) ⊗≫
      t ◁ (middleUnit a (tensorObj c d)).hom ⊗≫ 𝟙 t =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ u₂ ◁ u₃ ◁ ((compTensorLeft a (associator unit c d).hom
          (leftUnitor (tensorObj c d)).hom).hom ≫ (tensorHom₂ (𝟙 (𝟙 a)) (leftUnit c d).inv)) ⊗≫
      u₁ ◁ u₂ ◁ (associatorNatSecond a (leftUnitor c).hom d).inv ⊗≫
      ((comp₃TensorRight (tensorHom (rightUnitor a).hom (𝟙 c)) (associator a unit c).hom
          (tensorHom (𝟙 a) (leftUnitor c).hom) d).hom ≫
        (tensorHom₂ (middleUnit a c).hom (𝟙 (𝟙 d))) ≫ (tensorId (tensorObj a c) d).hom) ▷ t ⊗≫ 𝟙 t

/-- The equation (SM2.ii), with the unit object third among four. -/
def SM2ii (a b d : B) : Prop :=
  let u₁ := (tensorHom (rightUnitor (tensorObj a b)).hom (𝟙 d))
  let u₂ := (associator (tensorObj a b) unit d).hom
  let u₃ := (associator a b (tensorObj unit d)).hom
  let u₄ := (tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor d).hom))
  let t := (associator a b d).hom
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫
      u₁ ◁ u₂ ◁ (associatorNatThird a b (leftUnitor d).hom).inv ⊗≫
      (middleUnit (tensorObj a b) d).hom ▷ t ⊗≫ 𝟙 t =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫
      u₁ ◁ (pentagonator a b unit d).inv ▷ u₄ ⊗≫
      ((compTensorRight (rightUnitor (tensorObj a b)).hom (associator a b unit).hom d).hom ≫
          (tensorHom₂ (rightUnit a b).inv (𝟙 (𝟙 d)))) ▷
        ((associator a (tensorObj b unit) d).hom ≫ (tensorHom (𝟙 a) (associator b unit d).hom) ≫
            u₄) ⊗≫
      (associatorNatSecond a (rightUnitor b).hom d).hom ▷
        ((tensorHom (𝟙 a) (associator b unit d).hom) ≫ u₄) ⊗≫
      t ◁ ((comp₃TensorLeft a (tensorHom (rightUnitor b).hom (𝟙 d)) (associator b unit d).hom
          (tensorHom (𝟙 b) (leftUnitor d).hom)).hom ≫
        (tensorHom₂ (𝟙 (𝟙 a)) (middleUnit b d).hom) ≫ (tensorId a (tensorObj b d)).hom) ⊗≫ 𝟙 t

/-- The equation (SM3.i): the object `a` moves past `b`, `c` and `d`.

-/
def SM3i (a b c d : B) : Prop :=
  let u₁ := (tensorHom (associator a b c).hom (𝟙 d))
  let u₂ := (associator a (tensorObj b c) d).hom
  let u₃ := braiding a (tensorObj (tensorObj b c) d)
  let u₄ := (associator (tensorObj b c) d a).hom
  let u₅ := (associator b c (tensorObj d a)).hom
  let v₁ := (tensorHom (tensorHom (braiding a b) (𝟙 c)) (𝟙 d))
  let v₂ := (tensorHom (associator b a c).hom (𝟙 d))
  let v₃ := (associator b (tensorObj a c) d).hom
  let v₄ := (tensorHom (𝟙 b) (associator a c d).hom)
  let v₅ := (tensorHom (𝟙 b) (braiding a (tensorObj c d)))
  let v₆ := (tensorHom (𝟙 b) (associator c d a).hom)
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ u₂ ◁ u₃ ◁ (pentagonator b c d a).inv ⊗≫
      u₁ ◁ u₂ ◁ (braidingNat (𝟙 a) (associator b c d).hom).inv ▷
        ((associator b (tensorObj c d) a).hom ≫ v₆) ⊗≫
      (pentagonator a b c d).hom ▷
        (braiding a (tensorObj b (tensorObj c d)) ≫ (associator b (tensorObj c d) a).hom ≫ v₆) ⊗≫
      (associator (tensorObj a b) c d).hom ◁ (hexagonatorForward a b (tensorObj c d)).hom ▷ v₆ ⊗≫
      (associatorNatFirst (braiding a b) c d).inv ▷
        ((associator b a (tensorObj c d)).hom ≫ v₅ ≫ v₆) ⊗≫
      v₁ ◁ (pentagonator b a c d).inv ▷ (v₅ ≫ v₆) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆) =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ (hexagonatorForward a (tensorObj b c) d).hom ▷ u₅ ⊗≫
      u₁ ◁ (tensorHom (braiding a (tensorObj b c)) (𝟙 d)) ◁ (associator (tensorObj b c) a d).hom ◁
        (associatorNatThird b c (braiding a d)).hom ⊗≫
      u₁ ◁ (tensorHom (braiding a (tensorObj b c)) (𝟙 d)) ◁ (pentagonator b c a d).inv ▷
        (tensorHom (𝟙 b) (tensorHom (𝟙 c) (braiding a d))) ⊗≫
      ((comp₃TensorRight (associator a b c).hom (braiding a (tensorObj b c))
          (associator b c a).hom d).hom ≫
        (tensorHom₂ (hexagonatorForward a b c).hom (𝟙 (𝟙 d))) ≫
        (comp₃TensorRight (tensorHom (braiding a b) (𝟙 c)) (associator b a c).hom
          (tensorHom (𝟙 b) (braiding a c)) d).inv) ▷
        ((associator b (tensorObj c a) d).hom ≫ (tensorHom (𝟙 b) (associator c a d).hom) ≫
          (tensorHom (𝟙 b) (tensorHom (𝟙 c) (braiding a d)))) ⊗≫
      v₁ ◁ v₂ ◁ (associatorNatSecond b (braiding a c) d).hom ▷
        ((tensorHom (𝟙 b) (associator c a d).hom) ≫ (tensorHom (𝟙 b) (tensorHom (𝟙 c) (braiding a
            d)))) ⊗≫
      v₁ ◁ v₂ ◁ v₃ ◁
        ((comp₃TensorLeft b (tensorHom (braiding a c) (𝟙 d)) (associator c a d).hom
            (tensorHom (𝟙 c) (braiding a d))).hom ≫
          (tensorHom₂ (𝟙 (𝟙 b)) (hexagonatorForward a c d).inv) ≫
          (comp₃TensorLeft b (associator a c d).hom (braiding a (tensorObj c d))
            (associator c d a).hom).inv) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆)

/-- The equation (SM3.ii): the objects `a`, `b` and `c` move past `d`.


-/
def SM3ii (a b c d : B) : Prop :=
  let u₁ := (tensorHom (𝟙 a) (associator b c d).inv)
  let u₂ := (associator a (tensorObj b c) d).inv
  let u₃ := braiding (tensorObj a (tensorObj b c)) d
  let u₄ := (associator d a (tensorObj b c)).inv
  let u₅ := (associator (tensorObj d a) b c).inv
  let v₁ := (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding c d)))
  let v₂ := (tensorHom (𝟙 a) (associator b d c).inv)
  let v₃ := (associator a (tensorObj b d) c).inv
  let v₄ := (tensorHom (associator a b d).inv (𝟙 c))
  let v₅ := (tensorHom (braiding (tensorObj a b) d) (𝟙 c))
  let v₆ := (tensorHom (associator d a b).inv (𝟙 c))
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ u₂ ◁ u₃ ◁ (pentagonatorInv d a b c).inv ⊗≫
      u₁ ◁ u₂ ◁ (braidingNat (associator a b c).inv (𝟙 d)).inv ▷
        ((associator d (tensorObj a b) c).inv ≫ v₆) ⊗≫
      (pentagonatorInv a b c d).hom ▷
        (braiding (tensorObj (tensorObj a b) c) d ≫ (associator d (tensorObj a b) c).inv ≫ v₆) ⊗≫
      (associator a b (tensorObj c d)).inv ◁ (hexagonatorReverse (tensorObj a b) c d).hom ▷ v₆ ⊗≫
      (associatorInvNatThird a b (braiding c d)).inv ▷
        ((associator (tensorObj a b) d c).inv ≫ v₅ ≫ v₆) ⊗≫
      v₁ ◁ (pentagonatorInv a b d c).inv ▷ (v₅ ≫ v₆) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆) =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ (hexagonatorReverse a (tensorObj b c) d).hom ▷ u₅ ⊗≫
      u₁ ◁ (tensorHom (𝟙 a) (braiding (tensorObj b c) d)) ◁ (associator a d (tensorObj b c)).inv ◁
        (associatorInvNatFirst (braiding a d) b c).hom ⊗≫
      u₁ ◁ (tensorHom (𝟙 a) (braiding (tensorObj b c) d)) ◁ (pentagonatorInv a d b c).inv ▷
        (tensorHom (tensorHom (braiding a d) (𝟙 b)) (𝟙 c)) ⊗≫
      ((comp₃TensorLeft a (associator b c d).inv (braiding (tensorObj b c) d)
          (associator d b c).inv).hom ≫
        (tensorHom₂ (𝟙 (𝟙 a)) (hexagonatorReverse b c d).hom) ≫
        (comp₃TensorLeft a (tensorHom (𝟙 b) (braiding c d)) (associator b d c).inv
          (tensorHom (braiding b d) (𝟙 c))).inv) ▷
        ((associator a (tensorObj d b) c).inv ≫ (tensorHom (associator a d b).inv (𝟙 c)) ≫
          (tensorHom (tensorHom (braiding a d) (𝟙 b)) (𝟙 c))) ⊗≫
      v₁ ◁ v₂ ◁ (associatorInvNatSecond a (braiding b d) c).hom ▷
        ((tensorHom (associator a d b).inv (𝟙 c)) ≫ (tensorHom (tensorHom (braiding a d) (𝟙 b)) (𝟙
            c))) ⊗≫
      v₁ ◁ v₂ ◁ v₃ ◁
        ((comp₃TensorRight (tensorHom (𝟙 a) (braiding b d)) (associator a d b).inv
            (tensorHom (braiding a d) (𝟙 b)) c).hom ≫
          (tensorHom₂ (hexagonatorReverse a b d).inv (𝟙 (𝟙 c))) ≫
          (comp₃TensorRight (associator a b d).inv (braiding (tensorObj a b) d)
            (associator d a b).inv c).inv) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆)

/-- The equation (SM4): the objects `a`, `b` move past `c`, `d`.

-/
def SM4 (a b c d : B) : Prop :=
  let l₁ := (associator a (tensorObj b c) d).inv
  let l₂ := (tensorHom (associator a b c).inv (𝟙 d))
  let l₃ := (tensorHom (braiding (tensorObj a b) c) (𝟙 d))
  let l₄ := (associator c (tensorObj a b) d).hom
  let l₅ := (tensorHom (𝟙 c) (braiding (tensorObj a b) d))
  let m₁ := (tensorHom (𝟙 a) (associator b c d).hom)
  let m₂ := (tensorHom (𝟙 a) (braiding b (tensorObj c d)))
  let m₃ := (associator a (tensorObj c d) b).inv
  let m₄ := (tensorHom (braiding a (tensorObj c d)) (𝟙 b))
  let m₅ := (tensorHom (associator c d a).hom (𝟙 b))
  let m₆ := (associator c (tensorObj d a) b).hom
  let m₇ := (tensorHom (𝟙 c) (associator d a b).hom)
  let p₁ := (tensorHom (𝟙 a) (tensorHom (braiding b c) (𝟙 d)))
  let p₂ := (tensorHom (𝟙 a) (associator c b d).hom)
  let q₁ := (tensorHom (𝟙 c) (associator a d b).inv)
  let q₂ := (tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)))
  let r₁ := (tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d))
  let r₂ := (tensorHom (associator a c b).inv (𝟙 d))
  let r₃ := (tensorHom (tensorHom (braiding a c) (𝟙 b)) (𝟙 d))
  let r₄ := (tensorHom (associator c a b).hom (𝟙 d))
  let s₁ := (tensorHom (𝟙 c) (tensorHom (𝟙 a) (braiding b d)))
  let w₁ := (tensorHom (associator a c d).inv (𝟙 b))
  𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫
      l₁ ◁ l₂ ◁ (hexagonatorForward (tensorObj a b) c d).inv ⊗≫
      (pentagonatorMixed a b c d).hom ▷
        (braiding (tensorObj a b) (tensorObj c d) ≫ (associator c d (tensorObj a b)).hom) ⊗≫
      m₁ ◁ (associator a b (tensorObj c d)).inv ◁ braiding (tensorObj a b) (tensorObj c d) ◁
        (pentagonatorSplit c d a b).hom ⊗≫
      m₁ ◁ (hexagonatorReverse a b (tensorObj c d)).hom ▷ (m₅ ≫ m₆ ≫ m₇) ⊗≫
      𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅ ≫ m₆ ≫ m₇) =
    𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫
      l₁ ◁ ((compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d).hom ≫
        (tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d))) ≫
        (compTensorRight ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫
          (tensorHom (braiding a c) (𝟙 b))) (associator c a b).hom d).inv ≫
        (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
          (tensorHom (braiding a c) (𝟙 b)) d).inv ▷ r₄) ▷ (l₄ ≫ l₅) ⊗≫
      l₁ ◁ r₁ ◁ r₂ ◁ r₃ ◁ r₄ ◁ l₄ ◁
        ((tensorHom₂ (𝟙 (𝟙 c)) (hexagonatorSplit a b d).hom) ≫
          (compTensorLeft c (associator a b d).hom _).inv ≫
          (tensorHom (𝟙 c) (associator a b d).hom) ◁
            ((compTensorLeft c ((tensorHom (𝟙 a) (braiding b d)) ≫ (associator a d b).inv ≫
                (tensorHom (braiding a d) (𝟙 b))) (associator d a b).hom).inv ≫
              (comp₃TensorLeft c (tensorHom (𝟙 a) (braiding b d)) (associator a d b).inv
                (tensorHom (braiding a d) (𝟙 b))).inv ▷ m₇)) ⊗≫
      l₁ ◁ r₁ ◁ r₂ ◁ r₃ ◁ (pentagonator c a b d).hom ▷ (s₁ ≫ q₁ ≫ q₂ ≫ m₇) ⊗≫
      (associatorInvNatSecond a (braiding b c) d).inv ▷
        (r₂ ≫ r₃ ≫ (associator (tensorObj c a) b d).hom ≫ (associator c a (tensorObj b d)).hom ≫
          s₁ ≫ q₁ ≫ q₂ ≫ m₇) ⊗≫
      p₁ ◁ (associator a (tensorObj c b) d).inv ◁ r₂ ◁
        (associatorNatFirst (braiding a c) b d).hom ▷
          ((associator c a (tensorObj b d)).hom ≫ s₁ ≫ q₁ ≫ q₂ ≫ m₇) ⊗≫
      p₁ ◁ (pentagonatorMixed a c b d).hom ▷
        ((tensorHom (braiding a c) (𝟙 (tensorObj b d))) ≫ (associator c a (tensorObj b d)).hom ≫
            s₁ ≫ q₁ ≫ q₂ ≫
          m₇) ⊗≫
      p₁ ◁ p₂ ◁ (associator a c (tensorObj b d)).inv ◁ (tensorHom (braiding a c) (𝟙 (tensorObj b
          d))) ◁
        (associatorNatThird c a (braiding b d)).inv ▷ (q₁ ≫ q₂ ≫ m₇) ⊗≫
      p₁ ◁ p₂ ◁ (associator a c (tensorObj b d)).inv ◁ (interchange (braiding a c) (braiding b
          d)).hom ▷
        ((associator c a (tensorObj d b)).hom ≫ q₁ ≫ q₂ ≫ m₇) ⊗≫
      p₁ ◁ p₂ ◁ (associatorInvNatThird a c (braiding b d)).inv ▷
        ((tensorHom (braiding a c) (𝟙 (tensorObj d b))) ≫ (associator c a (tensorObj d b)).hom ≫
            q₁ ≫ q₂ ≫ m₇) ⊗≫
      ((comp₃TensorLeft a (tensorHom (braiding b c) (𝟙 d)) (associator c b d).hom
            (tensorHom (𝟙 c) (braiding b d))).hom ≫
          (tensorHom₂ (𝟙 (𝟙 a)) (hexagonatorForward b c d).inv) ≫
          (comp₃TensorLeft a (associator b c d).hom (braiding b (tensorObj c d))
            (associator c d b).hom).inv) ▷
        ((associator a c (tensorObj d b)).inv ≫ (tensorHom (braiding a c) (𝟙 (tensorObj d b))) ≫
          (associator c a (tensorObj d b)).hom ≫ q₁ ≫ q₂ ≫ m₇) ⊗≫
      m₁ ◁ m₂ ◁ (pentagonatorMixed a c d b).inv ▷
        ((tensorHom (braiding a c) (𝟙 (tensorObj d b))) ≫ (associator c a (tensorObj d b)).hom ≫
            q₁ ≫ q₂ ≫ m₇) ⊗≫
      m₁ ◁ m₂ ◁ m₃ ◁ w₁ ◁ (associatorNatFirst (braiding a c) d b).inv ▷
        ((associator c a (tensorObj d b)).hom ≫ q₁ ≫ q₂ ≫ m₇) ⊗≫
      m₁ ◁ m₂ ◁ m₃ ◁ w₁ ◁ (tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b)) ◁
        (associator (tensorObj c a) d b).hom ◁ (pentagonatorSplit c a d b).hom ▷ (q₁ ≫ q₂ ≫ m₇) ⊗≫
      m₁ ◁ m₂ ◁ m₃ ◁ w₁ ◁ (tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b)) ◁
        (associator (tensorObj c a) d b).unit.inv ▷
          ((tensorHom (associator c a d).hom (𝟙 b)) ≫ (associator c (tensorObj a d) b).hom ≫
            (tensorHom (𝟙 c) (associator a d b).hom) ≫ q₁ ≫ q₂ ≫ m₇) ⊗≫
      m₁ ◁ m₂ ◁ m₃ ◁ w₁ ◁ (tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b)) ◁
        (tensorHom (associator c a d).hom (𝟙 b)) ◁ (associator c (tensorObj a d) b).hom ◁
          (WeakInverse.tensorLeft c (.ofEquivalence (associator a d b))).unit.inv ▷
            (q₂ ≫ m₇) ⊗≫
      m₁ ◁ m₂ ◁ m₃ ◁ w₁ ◁ (tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b)) ◁
        (tensorHom (associator c a d).hom (𝟙 b)) ◁
          (associatorNatSecond c (braiding a d) b).inv ▷ m₇ ⊗≫
      m₁ ◁ m₂ ◁ m₃ ◁ w₁ ◁
        ((comp₃TensorRight (tensorHom (braiding a c) (𝟙 d)) (associator c a d).hom
            (tensorHom (𝟙 c) (braiding a d)) b).hom ≫
          (tensorHom₂ (hexagonatorForward a c d).inv (𝟙 (𝟙 b))) ≫
          (comp₃TensorRight (associator a c d).hom (braiding a (tensorObj c d))
            (associator c d a).hom b).inv) ▷ (m₆ ≫ m₇) ⊗≫
      m₁ ◁ m₂ ◁ m₃ ◁
        ((WeakInverse.ofEquivalence (associator a c d)).tensorRight b).counit.hom ▷
          (m₄ ≫ m₅ ≫ m₆ ≫ m₇) ⊗≫
      𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅ ≫ m₆ ≫ m₇)

/-- The equation (SM5): the two proofs of the hexagon of three braidings agree. -/
def SM5 (a b c : B) : Prop :=
  let u₁ := (tensorHom (braiding a b) (𝟙 c))
  let u₂ := (associator b a c).hom
  let u₃ := (tensorHom (𝟙 b) (braiding a c))
  let u₄ := (associator b c a).inv
  let u₅ := (tensorHom (braiding b c) (𝟙 a))
  let u₆ := (associator c b a).hom
  let v₁ := (associator a b c).hom
  let v₂ := (tensorHom (𝟙 a) (braiding b c))
  let v₃ := (associator a c b).inv
  let v₄ := (tensorHom (braiding a c) (𝟙 b))
  let v₅ := (associator c a b).hom
  let v₆ := (tensorHom (𝟙 c) (braiding a b))
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆) ⊗≫
      (hexagonatorForward a b c).inv ▷ (u₄ ≫ u₅ ≫ u₆) ⊗≫
      v₁ ◁ braiding a (tensorObj b c) ◁ (associator b c a).unit.inv ▷ (u₅ ≫ u₆) ⊗≫
      v₁ ◁ (braidingNat (𝟙 a) (braiding b c)).inv ▷ u₆ ⊗≫
      v₁ ◁ v₂ ◁ (associator a c b).counit.inv ▷ (braiding a (tensorObj c b) ≫ u₆) ⊗≫
      v₁ ◁ v₂ ◁ v₃ ◁ (hexagonatorForward a c b).hom ⊗≫
      𝟙 (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆) =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆) ⊗≫
      u₁ ◁ u₂ ◁ (hexagonatorReverse b a c).inv ▷ u₆ ⊗≫
      u₁ ◁ (associator b a c).unit.inv ▷
        (braiding (tensorObj b a) c ≫ (associator c b a).inv ≫ u₆) ⊗≫
      u₁ ◁ braiding (tensorObj b a) c ◁ (associator c b a).counit.hom ⊗≫
      (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
      (hexagonatorSplit a b c).hom ▷ v₆ ⊗≫
      𝟙 (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆)

/-- The equation (SM6.i): `R` is `S` on the inverse composites, through the syllepsis. -/
def SM6i (a b c : B) : Prop :=
  hexagonatorForward a b c =
    WeakInverse.isoInv
      ((WeakInverse.ofEquivalence (associator b c a)).symm.comp₃ (braidingInverse (tensorObj b c) a)
        (WeakInverse.ofEquivalence (associator a b c)).symm)
      ((WeakInverse.tensorLeft b (braidingInverse c a)).comp₃
        (WeakInverse.ofEquivalence (associator b a c)).symm
        ((braidingInverse b a).tensorRight c))
      (hexagonatorReverse b c a)

/-- The equation (SM6.ii): `S` is `R` on the inverse composites, through the syllepsis. -/
def SM6ii (a b c : B) : Prop :=
  hexagonatorReverse a b c =
    WeakInverse.isoInv
      ((WeakInverse.ofEquivalence (associator c a b)).comp₃ (braidingInverse c (tensorObj a b))
        (WeakInverse.ofEquivalence (associator a b c)))
      (((braidingInverse c a).tensorRight b).comp₃ (.ofEquivalence (associator a c b))
        (WeakInverse.tensorLeft a (braidingInverse c b)))
      (hexagonatorForward c a b)

/-- The equation (SM7): the two ways of inserting a double braiding into the braiding agree. -/
def SM7 (a b : B) : Prop :=
  𝟙 (braiding a b) ⊗≫ (syllepsis a b).hom ▷ braiding a b ⊗≫
      𝟙 (braiding a b ≫ braiding b a ≫ braiding a b) =
    𝟙 (braiding a b) ⊗≫ braiding a b ◁ (syllepsis b a).hom ⊗≫
      𝟙 (braiding a b ≫ braiding b a ≫ braiding a b)

end SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategoryData in
/-- A symmetric monoidal bicategory: a bicategory with unit, tensor product, associator, unitors,
braiding and their coherence cells, natural and satisfying the equations (SM1) to (SM7).


-/
class SymmetricMonoidalBicategory (B : Type u) [Bicategory.{w, v} B] extends
    SymmetricMonoidalBicategoryData B where
  /-- The associator, unitors and braiding are transformations. -/
  isTransformation : IsTransformation B
  /-- The seven coherence families are modifications. -/
  isModification : IsModification B
  /-- The equation (SM1). -/
  sm1 : ∀ a b c d e : B, SM1 a b c d e
  /-- The equation (SM2.i). -/
  sm2i : ∀ a c d : B, SM2i a c d
  /-- The equation (SM2.ii). -/
  sm2ii : ∀ a b d : B, SM2ii a b d
  /-- The equation (SM3.i). -/
  sm3i : ∀ a b c d : B, SM3i a b c d
  /-- The equation (SM3.ii). -/
  sm3ii : ∀ a b c d : B, SM3ii a b c d
  /-- The equation (SM4). -/
  sm4 : ∀ a b c d : B, SM4 a b c d
  /-- The equation (SM5). -/
  sm5 : ∀ a b c : B, SM5 a b c
  /-- The equation (SM6.i). -/
  sm6i : ∀ a b c : B, SM6i a b c
  /-- The equation (SM6.ii). -/
  sm6ii : ∀ a b c : B, SM6ii a b c
  /-- The equation (SM7). -/
  sm7 : ∀ a b : B, SM7 a b

end Canon
