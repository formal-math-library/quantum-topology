import Canon.Lemmas.CategoryTheory.Monoidal.CouniversalArrows
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ColourPairs

/-!
# Sheaves over tuples as colours

Let sheaves on some spaces `Y Q`, for all finite sets `Q` of labels, be read as colours with these
labels.  Maps of the labels correspond to pullbacks of sheaves, and the convolution of two colours
is their exterior product.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions

* `SatakeTheory.SplitsColours`: pairs of colours are given by their parts.
* `SatakeTheory.SheafColours`: sheaves as colours.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Opposite MonoidalCategory LanglandsStatement TensorPullback
  Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory

open NewLabels

variable {𝒳 : Type*} [Category* 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- Objects over a pair of colours are pairs of objects. -/
structure SplitsColours : Prop where
  exists_parts (Z : NewLabels.{w} 0 × NewLabels.{w} 0) {A B : 𝒳} (_ : P.obj A = colour.obj Z.1)
    (_ : P.obj B = colour.obj Z.2) : ∃ (T : 𝒳) (a : T ⟶ A) (b : T ⟶ B),
      P.IsStronglyCocartesian (keepLabels.app Z) a ∧ P.IsStronglyCocartesian (keepFurther.app Z) b
  existsUnique {Z : NewLabels.{w} 0 × NewLabels.{w} 0} {T A B : 𝒳} {a : T ⟶ A} {b : T ⟶ B}
    (_ : P.IsStronglyCocartesian (keepLabels.app Z) a)
    (_ : P.IsStronglyCocartesian (keepFurther.app Z) b) {X : FactorisationOperad.{w}}
    (f : X ⟶ (besideColour ⋙ LabelledOperator.colours).obj Z) {T' : 𝒳} {a' : T' ⟶ A} {b' : T' ⟶ B}
    (_ : P.IsHomLift (f ≫ keepLabels.app Z) a') (_ : P.IsHomLift (f ≫ keepFurther.app Z) b') :
    ∃! k : T' ⟶ T, P.IsHomLift f k ∧ k ≫ a = a' ∧ k ≫ b = b'

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  (Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S) (first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y)
  (second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y)

/-- Sheaves on the spaces `Y Q` as colours with the labels `Q`. -/
structure SheafColours where
  /-- The colour of a sheaf. -/
  colour (Q : NewLabels.{w} 0) : 𝒜 (Y.obj (op Q)) ⥤ 𝒳
  isHomLift_map {Q : NewLabels.{w} 0} {A B : 𝒜 (Y.obj (op Q))} (f : A ⟶ B) :
    P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) ((colour Q).map f)
  existsUnique {Q : NewLabels.{w} 0} {A B : 𝒜 (Y.obj (op Q))}
    {φ : (colour Q).obj A ⟶ (colour Q).obj B} (_ : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) φ) :
    ∃! f, (colour Q).map f = φ
  /-- The arrow to the pullback along a map of the labels. -/
  restrict {Q Q' : NewLabels.{w} 0} (s : Q ⟶ Q') : colour Q ⟶ F.map (Y.map s.op) ⋙ colour Q'
  isStronglyCocartesian_restrict {Q Q' : NewLabels.{w} 0} (s : Q ⟶ Q') (A : 𝒜 (Y.obj (op Q))) :
    P.IsStronglyCocartesian (NewLabels.colour.map s) ((restrict s).app A)
  restrict_comp {Q Q' Q'' : NewLabels.{w} 0} (s : Q ⟶ Q') (s' : Q' ⟶ Q'')
    (A : 𝒜 (Y.obj (op Q))) : (restrict s).app A ≫ (restrict s').app _ ≫
      (colour Q'').map ((F.comp (Y.map_comp s'.op s.op).symm).hom.app A) = (restrict (s ≫ s')).app A
  /-- The convolution of two colours. -/
  fuse {J Q : NewLabels.{w} 0} {T : 𝒳} {A : 𝒜 (Y.obj (op J))} {B : 𝒜 (Y.obj (op Q))}
    {a : T ⟶ (colour J).obj A} {b : T ⟶ (colour Q).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b) : T ⟶ (colour (union.obj (J, Q))).obj
      ((F.map (second.app (op (J, Q)))).obj B ⊗ (F.map (first.app (op (J, Q)))).obj A)
  isStronglyCocartesian_fuse {J Q : NewLabels.{w} 0} {T : 𝒳} {A : 𝒜 (Y.obj (op J))}
    {B : 𝒜 (Y.obj (op Q))} {a : T ⟶ (colour J).obj A} {b : T ⟶ (colour Q).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b) :
    P.IsStronglyCocartesian (convolve.app (J, Q)) (fuse ha hb)
  fuse_naturality {J Q : NewLabels.{w} 0} {T T' : 𝒳} {A A' : 𝒜 (Y.obj (op J))}
    {B B' : 𝒜 (Y.obj (op Q))} {a : T ⟶ (colour J).obj A} {b : T ⟶ (colour Q).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b)
    {a' : T' ⟶ (colour J).obj A'} {b' : T' ⟶ (colour Q).obj B'}
    (ha' : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b') {k : T ⟶ T'} {f : A ⟶ A'}
    {g : B ⟶ B'} (_ : a ≫ (colour J).map f = k ≫ a') (_ : b ≫ (colour Q).map g = k ≫ b') :
    fuse ha hb ≫ (colour _).map ((F.map (second.app (op (J, Q)))).map g ⊗ₘ
      (F.map (first.app (op (J, Q)))).map f) = k ≫ fuse ha' hb'
  fuse_restrict {J J' Q Q' : NewLabels.{w} 0} (t : J ⟶ J') (s : Q ⟶ Q') {T T' : 𝒳}
    {A : 𝒜 (Y.obj (op J))} {B : 𝒜 (Y.obj (op Q))} {a : T ⟶ (colour J).obj A}
    {b : T ⟶ (colour Q).obj B} (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b)
    {a' : T' ⟶ (colour J').obj ((F.map (Y.map t.op)).obj A)}
    {b' : T' ⟶ (colour Q').obj ((F.map (Y.map s.op)).obj B)}
    (ha' : P.IsStronglyCocartesian (keepLabels.app (J', Q')) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app (J', Q')) b') {k : T ⟶ T'}
    (_ : a ≫ (restrict t).app A = k ≫ a') (_ : b ≫ (restrict s).app B = k ≫ b') :
    fuse ha hb ≫ (restrict (union.map ((t, s) : (J, Q) ⟶ (J', Q')))).app _ =
      k ≫ fuse ha' hb' ≫ (colour _).map
        ((squareArrow (second.naturality (Quiver.Hom.op ((t, s) : (J, Q) ⟶ (J', Q')))) (𝟙 _) ⊗ₘ
          squareArrow (first.naturality (Quiver.Hom.op ((t, s) : (J, Q) ⟶ (J', Q')))) (𝟙 _)) ≫
            μ (F.map (Y.map (union.map ((t, s) : (J, Q) ⟶ (J', Q'))).op)) _ _)

end SatakeTheory

end
