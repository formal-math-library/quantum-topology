import Canon.Other.Proofs.Category.WeakInverse
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The data of a symmetric monoidal bicategory

A bicategory with a unit object, a tensor product pseudofunctor, associator, unitors and braiding
with their naturality 2-cells, and the seven families of coherence 2-cells. No laws are imposed
here; they are in `Canon.Category.SymmetricMonoidalBicategory`.

Composition is written in diagrammatic order, as in Mathlib, so the cited composite `g ∘ f` reads
`f ≫ g`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u

/-- An invertible 2-cell filling the square with sides `f`, `g` and `u`, `v`. These are the
components of transformations. -/
abbrev BicatSquare {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B} (u : a ⟶ b) (v : a' ⟶ b')
    (f : a ⟶ a') (g : b ⟶ b') :=
  f ≫ v ≅ u ≫ g

/-- The data of a symmetric monoidal bicategory: a unit, a tensor product, associator and unitor
adjoint equivalences and a braiding, each with 2-cells for naturality, and the pentagonator, the
three unit 2-cells, the two hexagonators and the syllepsis.

The right unitor goes from `a` to `a ⊗ 1`.

-/
class SymmetricMonoidalBicategoryData (B : Type u) [Bicategory.{w, v} B] where
  /-- The unit object. -/
  unit : B
  /-- The tensor product. -/
  tensor : Pseudofunctor (B × B) B
  /-- The associator, with a chosen adjoint inverse. -/
  associator (a b c : B) :
    tensor.obj (tensor.obj (a, b), c) ≌ tensor.obj (a, tensor.obj (b, c))
  /-- Naturality of the associator. -/
  associatorNat {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare (associator a b c).hom (associator a' b' c').hom
      (tensor.map ((tensor.map (f ×ₘ g)) ×ₘ h)) (tensor.map (f ×ₘ (tensor.map (g ×ₘ h))))
  /-- The left unitor, with a chosen adjoint inverse. -/
  leftUnitor (a : B) : tensor.obj (unit, a) ≌ a
  /-- Naturality of the left unitor. -/
  leftUnitorNat {a a' : B} (f : a ⟶ a') :
    BicatSquare (leftUnitor a).hom (leftUnitor a').hom (tensor.map (𝟙 unit ×ₘ f)) f
  /-- The right unitor, with a chosen adjoint inverse. -/
  rightUnitor (a : B) : a ≌ tensor.obj (a, unit)
  /-- Naturality of the right unitor. -/
  rightUnitorNat {a a' : B} (f : a ⟶ a') :
    BicatSquare (rightUnitor a).hom (rightUnitor a').hom f (tensor.map (f ×ₘ 𝟙 unit))
  /-- The braiding. -/
  braiding (a b : B) : tensor.obj (a, b) ⟶ tensor.obj (b, a)
  /-- Naturality of the braiding. -/
  braidingNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare (braiding a b) (braiding a' b') (tensor.map (f ×ₘ g)) (tensor.map (g ×ₘ f))
  /-- The pentagonator `π`. -/
  pentagonator (a b c d : B) :
    tensor.map ((associator a b c).hom ×ₘ 𝟙 d) ≫ (associator a (tensor.obj (b, c)) d).hom ≫
        tensor.map (𝟙 a ×ₘ (associator b c d).hom) ≅
      (associator (tensor.obj (a, b)) c d).hom ≫ (associator a b (tensor.obj (c, d))).hom
  /-- The middle unit 2-cell `μ`. -/
  middleUnit (a b : B) :
    tensor.map ((rightUnitor a).hom ×ₘ 𝟙 b) ≫ (associator a unit b).hom ≫
        tensor.map (𝟙 a ×ₘ (leftUnitor b).hom) ≅
      𝟙 (tensor.obj (a, b))
  /-- The left unit 2-cell `λ`. -/
  leftUnit (a b : B) :
    tensor.map ((leftUnitor a).hom ×ₘ 𝟙 b) ≅
      (associator unit a b).hom ≫ (leftUnitor (tensor.obj (a, b))).hom
  /-- The right unit 2-cell `ρ`. -/
  rightUnit (a b : B) :
    tensor.map (𝟙 a ×ₘ (rightUnitor b).hom) ≅
      (rightUnitor (tensor.obj (a, b))).hom ≫ (associator a b unit).hom
  /-- The hexagonator `R`, moving one object past two. -/
  hexagonatorForward (a b c : B) :
    (associator a b c).hom ≫ braiding a (tensor.obj (b, c)) ≫ (associator b c a).hom ≅
      tensor.map (braiding a b ×ₘ 𝟙 c) ≫ (associator b a c).hom ≫
        tensor.map (𝟙 b ×ₘ braiding a c)
  /-- The hexagonator `S`, moving two objects past one. -/
  hexagonatorReverse (a b c : B) :
    (associator a b c).inv ≫ braiding (tensor.obj (a, b)) c ≫ (associator c a b).inv ≅
      tensor.map (𝟙 a ×ₘ braiding b c) ≫ (associator a c b).inv ≫
        tensor.map (braiding a c ×ₘ 𝟙 b)
  /-- The syllepsis `σ`. -/
  syllepsis (a b : B) : 𝟙 (tensor.obj (a, b)) ≅ braiding a b ≫ braiding b a

namespace SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The tensor product of objects. -/
abbrev tensorObj (a b : B) : B := tensor.obj (a, b)

/-- The tensor product of 1-morphisms. -/
abbrev tensorHom {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') : tensorObj a b ⟶ tensorObj a' b' :=
  tensor.map (f ×ₘ g)

/-- The tensor product of 2-cells. -/
abbrev tensorHom₂ {a a' b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorHom f g) ⟶ (tensorHom f' g') :=
  tensor.map₂ (η ×ₘ θ)

/-- The tensor product of invertible 2-cells. -/
abbrev tensorIso {a a' b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ≅ f') (θ : g ≅ g') :
    (tensorHom f g) ≅ (tensorHom f' g') :=
  tensor.map₂Iso (Iso.prod η θ)

/-- The tensorator: a composite of tensor products is the tensor product of the composites. -/
abbrev tensorComp {a₁ a₂ a₃ b₁ b₂ b₃ : B} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂) (f' : a₂ ⟶ a₃)
    (g' : b₂ ⟶ b₃) : (tensorHom f g) ≫ (tensorHom f' g') ≅ (tensorHom (f ≫ f') (g ≫ g')) :=
  (tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).symm

/-- The tensor product of two identities is an identity. -/
abbrev tensorId (a b : B) : (tensorHom (𝟙 a) (𝟙 b)) ≅ 𝟙 (tensorObj a b) :=
  tensor.mapId (a, b)

/-- `(- ⊗ c)` of a composite of two. -/
abbrev compTensorRight {a₁ a₂ a₃ : B} (f : a₁ ⟶ a₂) (f' : a₂ ⟶ a₃) (c : B) :
    (tensorHom f (𝟙 c)) ≫ (tensorHom f' (𝟙 c)) ≅ (tensorHom (f ≫ f') (𝟙 c)) :=
  tensorComp f (𝟙 c) f' (𝟙 c) ≪≫ tensorIso (Iso.refl _) (λ_ (𝟙 c))

/-- `(c ⊗ -)` of a composite of two. -/
abbrev compTensorLeft (c : B) {a₁ a₂ a₃ : B} (f : a₁ ⟶ a₂) (f' : a₂ ⟶ a₃) :
    (tensorHom (𝟙 c) f) ≫ (tensorHom (𝟙 c) f') ≅ (tensorHom (𝟙 c) (f ≫ f')) :=
  tensorComp (𝟙 c) f (𝟙 c) f' ≪≫ tensorIso (λ_ (𝟙 c)) (Iso.refl _)

/-- `(- ⊗ c)` of a composite of three. -/
abbrev comp₃TensorRight {a₁ a₂ a₃ a₄ : B} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (h : a₃ ⟶ a₄) (c : B) :
    (tensorHom f (𝟙 c)) ≫ (tensorHom g (𝟙 c)) ≫ (tensorHom h (𝟙 c)) ≅ (tensorHom (f ≫ g ≫ h) (𝟙
        c)) :=
  whiskerLeftIso _ (compTensorRight g h c) ≪≫ compTensorRight f (g ≫ h) c

/-- `(c ⊗ -)` of a composite of three. -/
abbrev comp₃TensorLeft (c : B) {a₁ a₂ a₃ a₄ : B} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (h : a₃ ⟶ a₄) :
    (tensorHom (𝟙 c) f) ≫ (tensorHom (𝟙 c) g) ≫ (tensorHom (𝟙 c) h) ≅ (tensorHom (𝟙 c) (f ≫ g ≫
        h)) :=
  whiskerLeftIso _ (compTensorLeft c g h) ≪≫ compTensorLeft c f (g ≫ h)

/-- 1-morphisms in different factors commute. -/
abbrev interchange {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    (tensorHom f (𝟙 b)) ≫ (tensorHom (𝟙 a') g) ≅ (tensorHom (𝟙 a) g) ≫ (tensorHom f (𝟙 b')) :=
  tensorComp f (𝟙 b) (𝟙 a') g ≪≫ tensorIso (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm) ≪≫
    (tensorComp (𝟙 a) g f (𝟙 b')).symm

end SymmetricMonoidalBicategoryData

/-! ### Operations on squares -/

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B]

/-- The square filled by the unitors. -/
abbrev id {a b : B} (f : a ⟶ b) : BicatSquare (𝟙 a) (𝟙 b) f f :=
  ρ_ f ≪≫ (λ_ f).symm

/-- Pasting of squares along a common horizontal side. -/
abbrev paste {a a' b b' c c' : B} {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c} {v' : b' ⟶ c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (s : BicatSquare u v f g)
    (t : BicatSquare u' v' g h) : BicatSquare (u ≫ u') (v ≫ v') f h :=
  (α_ f v v').symm ≪≫ whiskerRightIso s v' ≪≫ α_ u g v' ≪≫ whiskerLeftIso u t ≪≫
    (α_ u u' h).symm

/-- Pasting of squares along a common vertical side: the square of a composite. -/
abbrev comp {a a' a'' b b' b'' : B} {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''} {f : a ⟶ a'}
    {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''} (s : BicatSquare u v f g)
    (t : BicatSquare v w f' g') : BicatSquare u w (f ≫ f') (g ≫ g') :=
  α_ f f' w ≪≫ whiskerLeftIso f t ≪≫ (α_ f v g').symm ≪≫ whiskerRightIso s g' ≪≫ α_ u g g'

/-- The square on the chosen inverses of two equivalences. -/
abbrev mate {a a' b b' : B} {e : a ≌ b} {e' : a' ≌ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare e.hom e'.hom f g) : BicatSquare e.inv e'.inv g f :=
  (λ_ (g ≫ e'.inv)).symm ≪≫ whiskerRightIso e.counit.symm (g ≫ e'.inv) ≪≫
    α_ e.inv e.hom (g ≫ e'.inv) ≪≫
    whiskerLeftIso e.inv ((α_ e.hom g e'.inv).symm ≪≫ whiskerRightIso s.symm e'.inv ≪≫
      α_ f e'.hom e'.inv ≪≫ whiskerLeftIso f e'.unit.symm ≪≫ ρ_ f)

/-- Two squares are related by 2-cells between their vertical sides. This is the equation of a
modification. -/
abbrev IsCompatible {a a' b b' : B} {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) (t : BicatSquare u' v' f g) (p : u ≅ u') (p' : v ≅ v') : Prop :=
  f ◁ p'.hom ≫ t.hom = s.hom ≫ p.hom ▷ g

section

variable [SymmetricMonoidalBicategoryData B]

open SymmetricMonoidalBicategoryData

/-- The tensor product of two squares. -/
abbrev tensor {a a' b b' c c' d d' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {u' : c ⟶ d} {v' : c' ⟶ d'} {f' : c ⟶ c'} {g' : d ⟶ d'} (s : BicatSquare u v f g)
    (t : BicatSquare u' v' f' g') :
    BicatSquare (tensorHom u u') (tensorHom v v') (tensorHom f f') (tensorHom g g') :=
  tensorComp f f' v v' ≪≫ tensorIso s t ≪≫ (tensorComp u u' g g').symm

end

end BicatSquare

/-! ### Inverse composites -/

namespace WeakInverse

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- An equivalence and its chosen inverse. -/
abbrev ofEquivalence (e : a ≌ b) : WeakInverse e.hom e.inv := ⟨e.unit, e.counit⟩

/-- The roles of a 1-morphism and its inverse exchanged. -/
abbrev symm {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) : WeakInverse g f :=
  ⟨i.counit.symm, i.unit.symm⟩

/-- The inverse of a composite. -/
abbrev comp {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b} (i : WeakInverse f f')
    (j : WeakInverse g g') : WeakInverse (f ≫ g) (g' ≫ f') where
  unit := i.unit ≪≫ whiskerLeftIso f ((λ_ f').symm ≪≫ whiskerRightIso j.unit f' ≪≫ α_ g g' f')
    ≪≫ (α_ f g (g' ≫ f')).symm
  counit := α_ g' f' (f ≫ g) ≪≫ whiskerLeftIso g' ((α_ f' f g).symm ≪≫
    whiskerRightIso i.counit g ≪≫ λ_ g) ≪≫ j.counit

/-- The inverse of a composite of three, with the composite of inverses bracketed to the right. -/
abbrev comp₃ {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b} {h : c ⟶ d} {h' : d ⟶ c}
    (i : WeakInverse f f') (j : WeakInverse g g') (k : WeakInverse h h') :
    WeakInverse (f ≫ g ≫ h) (h' ≫ g' ≫ f') where
  unit := (i.comp (j.comp k)).unit ≪≫ whiskerLeftIso _ (α_ h' g' f')
  counit := whiskerRightIso (α_ h' g' f').symm _ ≪≫ (i.comp (j.comp k)).counit

/-- An invertible 2-cell induces one between inverses. -/
abbrev isoInv {f g : a ⟶ b} {f' g' : b ⟶ a} (i : WeakInverse f f') (j : WeakInverse g g')
    (p : f ≅ g) : f' ≅ g' :=
  (ρ_ f').symm ≪≫ whiskerLeftIso f' (j.unit ≪≫ whiskerRightIso p.symm g') ≪≫
    (α_ f' f g').symm ≪≫ whiskerRightIso i.counit g' ≪≫ λ_ g'

section

variable [SymmetricMonoidalBicategoryData B]

open SymmetricMonoidalBicategoryData

/-- The inverse of `f ⊗ c`. -/
abbrev tensorRight {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) (c : B) :
    WeakInverse (tensorHom f (𝟙 c)) (tensorHom g (𝟙 c)) where
  unit := (tensorId a c).symm ≪≫ tensorIso i.unit (Iso.refl _) ≪≫ (compTensorRight f g c).symm
  counit := compTensorRight g f c ≪≫ tensorIso i.counit (Iso.refl _) ≪≫ tensorId b c

/-- The inverse of `c ⊗ f`. -/
abbrev tensorLeft (c : B) {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) :
    WeakInverse (tensorHom (𝟙 c) f) (tensorHom (𝟙 c) g) where
  unit := (tensorId c a).symm ≪≫ tensorIso (Iso.refl _) i.unit ≪≫ (compTensorLeft c f g).symm
  counit := compTensorLeft c g f ≪≫ tensorIso (Iso.refl _) i.counit ≪≫ tensorId c b

end

end WeakInverse

namespace SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- A braiding and the opposite braiding are inverse through the syllepsis. -/
abbrev braidingInverse (a b : B) : WeakInverse (braiding a b) (braiding b a) :=
  ⟨syllepsis a b, (syllepsis b a).symm⟩

/-- The pentagonator on the inverse associators. -/
abbrev pentagonatorInv (a b c d : B) :
    (tensorHom (𝟙 a) (associator b c d).inv) ≫ (associator a (tensorObj b c) d).inv ≫
        (tensorHom (associator a b c).inv (𝟙 d)) ≅
      (associator a b (tensorObj c d)).inv ≫ (associator (tensorObj a b) c d).inv :=
  WeakInverse.isoInv
    (((WeakInverse.ofEquivalence (associator a b c)).tensorRight d).comp₃
      (.ofEquivalence (associator a (tensorObj b c) d))
      (WeakInverse.tensorLeft a (.ofEquivalence (associator b c d))))
    ((WeakInverse.ofEquivalence (associator (tensorObj a b) c d)).comp
      (.ofEquivalence (associator a b (tensorObj c d))))
    (pentagonator a b c d)

/-- The associator's square on chosen inverses. -/
abbrev associatorInvNat {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare (associator a b c).inv (associator a' b' c').inv (tensorHom f (tensorHom g h))
      (tensorHom (tensorHom f g) h) :=
  (associatorNat f g h).mate

/-- The square of the associator for a 1-morphism in the first variable. -/
abbrev associatorNatFirst {a a' : B} (f : a ⟶ a') (c d : B) :
    (tensorHom (tensorHom f (𝟙 c)) (𝟙 d)) ≫ (associator a' c d).hom ≅
      (associator a c d).hom ≫ (tensorHom f (𝟙 (tensorObj c d))) :=
  associatorNat f (𝟙 c) (𝟙 d) ≪≫
    whiskerLeftIso _ (tensorIso (Iso.refl _) (tensorId c d))

/-- The square of the associator for a 1-morphism in the second variable. -/
abbrev associatorNatSecond (a : B) {b b' : B} (g : b ⟶ b') (d : B) :
    (tensorHom (tensorHom (𝟙 a) g) (𝟙 d)) ≫ (associator a b' d).hom ≅
      (associator a b d).hom ≫ (tensorHom (𝟙 a) (tensorHom g (𝟙 d))) :=
  associatorNat (𝟙 a) g (𝟙 d)

/-- The square of the associator for a 1-morphism in the third variable. -/
abbrev associatorNatThird (a b : B) {c c' : B} (h : c ⟶ c') :
    (tensorHom (𝟙 (tensorObj a b)) h) ≫ (associator a b c').hom ≅
      (associator a b c).hom ≫ (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) :=
  whiskerRightIso (tensorIso (tensorId a b).symm (Iso.refl _)) _ ≪≫
    associatorNat (𝟙 a) (𝟙 b) h

/-- The square of the inverse associator for a 1-morphism in the first variable. -/
abbrev associatorInvNatFirst {a a' : B} (f : a ⟶ a') (c d : B) :
    (tensorHom f (𝟙 (tensorObj c d))) ≫ (associator a' c d).inv ≅
      (associator a c d).inv ≫ (tensorHom (tensorHom f (𝟙 c)) (𝟙 d)) :=
  whiskerRightIso (tensorIso (Iso.refl _) (tensorId c d).symm) _ ≪≫
    associatorInvNat f (𝟙 c) (𝟙 d)

/-- The square of the inverse associator for a 1-morphism in the second variable. -/
abbrev associatorInvNatSecond (a : B) {b b' : B} (g : b ⟶ b') (d : B) :
    (tensorHom (𝟙 a) (tensorHom g (𝟙 d))) ≫ (associator a b' d).inv ≅
      (associator a b d).inv ≫ (tensorHom (tensorHom (𝟙 a) g) (𝟙 d)) :=
  associatorInvNat (𝟙 a) g (𝟙 d)

/-- The square of the inverse associator for a 1-morphism in the third variable. -/
abbrev associatorInvNatThird (a b : B) {c c' : B} (h : c ⟶ c') :
    (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) ≫ (associator a b c').inv ≅
      (associator a b c).inv ≫ (tensorHom (𝟙 (tensorObj a b)) h) :=
  associatorInvNat (𝟙 a) (𝟙 b) h ≪≫
    whiskerLeftIso _ (tensorIso (tensorId a b) (Iso.refl _))

/-- The pentagonator with three associators inverted: the first two of the three-edge side,
`α_{a,b,c} ⊗ d` and `α_{a,bc,d}`, and the last one of the two-edge side, `α_{a,b,cd}`.

-/
abbrev pentagonatorMixed (a b c d : B) :
    (associator a (tensorObj b c) d).inv ≫ (tensorHom (associator a b c).inv (𝟙 d)) ≫
        (associator (tensorObj a b) c d).hom ≅
      (tensorHom (𝟙 a) (associator b c d).hom) ≫ (associator a b (tensorObj c d)).inv :=
  (whiskerLeftIso _ (whiskerLeftIso _ ((ρ_ _).symm ≪≫
      whiskerLeftIso _ (associator a b (tensorObj c d)).unit ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (pentagonator a b c d).symm _))) ≪⊗≫
    (whiskerLeftIso (associator a (tensorObj b c) d).inv (whiskerRightIso
      ((WeakInverse.ofEquivalence (associator a b c)).tensorRight d).counit
      ((associator a (tensorObj b c) d).hom ≫ (tensorHom (𝟙 a) (associator b c d).hom) ≫
        (associator a b (tensorObj c d)).inv))) ≪⊗≫
    whiskerRightIso (associator a (tensorObj b c) d).counit
      ((tensorHom (𝟙 a) (associator b c d).hom) ≫ (associator a b (tensorObj c d)).inv) ≪≫ λ_ _

/-- The pentagonator with one edge reversed. -/
abbrev pentagonatorSplit (a b c d : B) :
    (associator a b (tensorObj c d)).hom ≅
      (associator (tensorObj a b) c d).inv ≫ (tensorHom (associator a b c).hom (𝟙 d)) ≫
        (associator a (tensorObj b c) d).hom ≫ (tensorHom (𝟙 a) (associator b c d).hom) :=
  (λ_ _).symm ≪≫ whiskerRightIso (associator (tensorObj a b) c d).counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (pentagonator a b c d).symm

/-- The hexagonator `S` with the last edge moved to the other side. -/
abbrev hexagonatorShift (a b c : B) :
    (associator a b c).inv ≫ braiding (tensorObj a b) c ≅
      ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫ (tensorHom (braiding a c) (𝟙
          b))) ≫
        (associator c a b).hom :=
  whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ (associator c a b).counit.symm) ≪⊗≫
    whiskerRightIso (hexagonatorReverse a b c) (associator c a b).hom

/-- The braiding of a product with an object, split by the hexagonator `S`. -/
abbrev hexagonatorSplit (a b c : B) :
    braiding (tensorObj a b) c ≅
      (associator a b c).hom ≫
        ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫ (tensorHom (braiding a c) (𝟙
            b))) ≫
          (associator c a b).hom :=
  (λ_ _).symm ≪≫ whiskerRightIso (associator a b c).unit _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (hexagonatorShift a b c)

end SymmetricMonoidalBicategoryData

end Canon
