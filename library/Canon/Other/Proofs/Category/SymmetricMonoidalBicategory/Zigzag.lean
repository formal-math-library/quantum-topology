import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag.Basic
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag.UnitComparison
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Coherence cells between zigzags

The coevaluation followed by either zigzag is the same composite up to canonical coherence cells,
and so is either zigzag followed by the evaluation; these are the boundaries of the swallowtail
equations. Turning the evaluation and the coevaluation by braidings exchanges the two zigzags.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

variable [SymmetricMonoidalBicategoryData B]

/-- `(c ⊗ -)` of a composite of five. -/
abbrev comp₅TensorLeft (c : B) {a₁ a₂ a₃ a₄ a₅ a₆ : B} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃)
    (h : a₃ ⟶ a₄) (i : a₄ ⟶ a₅) (j : a₅ ⟶ a₆) :
    tensorHom (𝟙 c) f ≫ tensorHom (𝟙 c) g ≫ tensorHom (𝟙 c) h ≫ tensorHom (𝟙 c) i ≫
        tensorHom (𝟙 c) j ≅
      tensorHom (𝟙 c) (f ≫ g ≫ h ≫ i ≫ j) :=
  whiskerLeftIso _ (whiskerLeftIso _ (comp₃TensorLeft c h i j) ≪≫
    compTensorLeft c g (h ≫ i ≫ j)) ≪≫ compTensorLeft c f (g ≫ h ≫ i ≫ j)

/-- `(- ⊗ c)` of a composite of five. -/
abbrev comp₅TensorRight {a₁ a₂ a₃ a₄ a₅ a₆ : B} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃)
    (h : a₃ ⟶ a₄) (i : a₄ ⟶ a₅) (j : a₅ ⟶ a₆) (c : B) :
    tensorHom f (𝟙 c) ≫ tensorHom g (𝟙 c) ≫ tensorHom h (𝟙 c) ≫ tensorHom i (𝟙 c) ≫
        tensorHom j (𝟙 c) ≅
      tensorHom (f ≫ g ≫ h ≫ i ≫ j) (𝟙 c) :=
  whiskerLeftIso _ (whiskerLeftIso _ (comp₃TensorRight h i j c) ≪≫
    compTensorRight g (h ≫ i ≫ j) c) ≪≫ compTensorRight f (g ≫ h ≫ i ≫ j) c

/-- `ℓ` inverse tensored with an object, by the left unit cell. -/
abbrev leftUnitorInvTensor (x y : B) :
    tensorHom (leftUnitor x).inv (𝟙 y) ≅
      (leftUnitor (tensorObj x y)).inv ≫ (associator unit x y).inv :=
  WeakInverse.isoInv ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight y)
    ((WeakInverse.ofEquivalence (associator unit x y)).comp
      (.ofEquivalence (leftUnitor (tensorObj x y))))
    (leftUnit x y)

/-- `r` inverse tensored with an object, by the middle unit cell. -/
abbrev rightUnitorInvTensor (x y : B) :
    tensorHom (rightUnitor x).inv (𝟙 y) ≅
      (associator x unit y).hom ≫ tensorHom (𝟙 x) (leftUnitor y).hom :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (middleUnit x y).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((WeakInverse.ofEquivalence (rightUnitor x)).tensorRight y).counit _ ≪≫ λ_ _

/-- The common value of the two sides of a swallowtail. -/
abbrev swallowtailMiddle {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    unit ⟶ tensorObj b a :=
  (leftUnitor unit).inv ≫ tensorHom c (𝟙 unit) ≫ tensorHom (𝟙 (tensorObj b a)) c ≫
    (associator b a (tensorObj b a)).hom ≫ tensorHom (𝟙 b) (associator a b a).inv ≫
      tensorHom (𝟙 b) (tensorHom e (𝟙 a)) ≫ tensorHom (𝟙 b) (leftUnitor a).hom

/-- The coherence 2-cell from the coevaluation followed by the zigzag on `a` to the coevaluation
followed by the zigzag on `b`, built from structure cells alone. With a cusp at either end it gives
a swallowtail composite. -/
abbrev zigzagCoevIso {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    c ≫ tensorHom (𝟙 b) (zigzagFst e c) ≅ c ≫ tensorHom (zigzagSnd e c) (𝟙 a) :=
  let fst : c ≫ tensorHom (𝟙 b) (zigzagFst e c) ≅
      swallowtailMiddle e c :=
    whiskerLeftIso c
        ((comp₅TensorLeft b _ _ _ _ _).symm ≪≫ whiskerRightIso (rightUnit b a) _) ≪⊗≫
      whiskerRightIso (rightUnitorNat c)
        ((associator b a unit).hom ≫ tensorHom (𝟙 b) (tensorHom (𝟙 a) c) ≫
          tensorHom (𝟙 b) (associator a b a).inv ≫ tensorHom (𝟙 b) (tensorHom e (𝟙 a)) ≫
            tensorHom (𝟙 b) (leftUnitor a).hom) ≪⊗≫
      whiskerRightIso rightUnitorUnitIso
        (tensorHom c (𝟙 unit) ≫ (associator b a unit).hom ≫
          tensorHom (𝟙 b) (tensorHom (𝟙 a) c) ≫
          tensorHom (𝟙 b) (associator a b a).inv ≫ tensorHom (𝟙 b) (tensorHom e (𝟙 a)) ≫
            tensorHom (𝟙 b) (leftUnitor a).hom) ≪⊗≫
      whiskerLeftIso (leftUnitor unit).inv (whiskerLeftIso (tensorHom c (𝟙 unit))
        (whiskerRightIso (associatorNatThird b a c).symm
          (tensorHom (𝟙 b) (associator a b a).inv ≫ tensorHom (𝟙 b) (tensorHom e (𝟙 a)) ≫
            tensorHom (𝟙 b) (leftUnitor a).hom))) ≪⊗≫
      Iso.refl (swallowtailMiddle e c)
  let snd : c ≫ tensorHom (zigzagSnd e c) (𝟙 a) ≅
      swallowtailMiddle e c :=
    let t := tensorHom (tensorHom c (𝟙 b)) (𝟙 a) ≫ tensorHom (associator b a b).hom (𝟙 a) ≫
      tensorHom (tensorHom (𝟙 b) e) (𝟙 a) ≫ tensorHom (rightUnitor b).inv (𝟙 a)
    whiskerLeftIso c
        ((comp₅TensorRight _ _ _ _ _ a).symm ≪≫ whiskerRightIso (leftUnitorInvTensor b a) t) ≪⊗≫
      whiskerRightIso (leftUnitorNat c).mate ((associator unit b a).inv ≫ t) ≪⊗≫
      whiskerLeftIso ((leftUnitor unit).inv ≫ tensorHom (𝟙 unit) c)
        (whiskerRightIso (associatorInvNatFirst c b a).symm
          (tensorHom (associator b a b).hom (𝟙 a) ≫ tensorHom (tensorHom (𝟙 b) e) (𝟙 a) ≫
            tensorHom (rightUnitor b).inv (𝟙 a))) ≪⊗≫
      whiskerLeftIso (leftUnitor unit).inv
        (whiskerRightIso (interchange c c).symm
          ((associator (tensorObj b a) b a).inv ≫ tensorHom (associator b a b).hom (𝟙 a) ≫
            tensorHom (tensorHom (𝟙 b) e) (𝟙 a) ≫ tensorHom (rightUnitor b).inv (𝟙 a))) ≪⊗≫
      whiskerLeftIso ((leftUnitor unit).inv ≫ tensorHom c (𝟙 unit) ≫
          tensorHom (𝟙 (tensorObj b a)) c)
        (whiskerLeftIso ((associator (tensorObj b a) b a).inv ≫
            tensorHom (associator b a b).hom (𝟙 a))
          (whiskerLeftIso (tensorHom (tensorHom (𝟙 b) e) (𝟙 a)) (rightUnitorInvTensor b a) ≪⊗≫
            whiskerRightIso (associatorNatSecond b e a)
              (tensorHom (𝟙 b) (leftUnitor a).hom))) ≪⊗≫
      whiskerLeftIso ((leftUnitor unit).inv ≫ tensorHom c (𝟙 unit) ≫
          tensorHom (𝟙 (tensorObj b a)) c ≫ (associator (tensorObj b a) b a).inv ≫
            tensorHom (associator b a b).hom (𝟙 a) ≫ (associator b (tensorObj a b) a).hom)
        (whiskerRightIso (WeakInverse.tensorLeft b (.ofEquivalence (associator a b a))).unit
          (tensorHom (𝟙 b) (tensorHom e (𝟙 a)) ≫ tensorHom (𝟙 b) (leftUnitor a).hom)) ≪⊗≫
      whiskerLeftIso ((leftUnitor unit).inv ≫ tensorHom c (𝟙 unit) ≫
          tensorHom (𝟙 (tensorObj b a)) c)
        (whiskerRightIso (pentagonatorSplit b a b a).symm
          (tensorHom (𝟙 b) (associator a b a).inv ≫ tensorHom (𝟙 b) (tensorHom e (𝟙 a)) ≫
            tensorHom (𝟙 b) (leftUnitor a).hom)) ≪⊗≫
      Iso.refl (swallowtailMiddle e c)
  fst ≪≫ snd.symm

/-- `a` tensored with `ℓ` inverse, by the middle unit cell. -/
abbrev tensorLeftUnitorInv (a b : B) :
    tensorHom (𝟙 a) (leftUnitor b).inv ≅
      tensorHom (rightUnitor a).hom (𝟙 b) ≫ (associator a unit b).hom :=
  (λ_ _).symm ≪≫ whiskerRightIso (middleUnit a b).symm _ ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 b) ≫ (associator a unit b).hom)
      (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor b))).unit.symm ≪⊗≫
    Iso.refl (tensorHom (rightUnitor a).hom (𝟙 b) ≫ (associator a unit b).hom)

/-- `a` tensored with `r` inverse, by the right unit cell. -/
abbrev tensorRightUnitorInv (a b : B) :
    tensorHom (𝟙 a) (rightUnitor b).inv ≅
      (associator a b unit).inv ≫ (rightUnitor (tensorObj a b)).inv :=
  WeakInverse.isoInv (WeakInverse.tensorLeft a (.ofEquivalence (rightUnitor b)))
    ((WeakInverse.ofEquivalence (rightUnitor (tensorObj a b))).comp
      (.ofEquivalence (associator a b unit)))
    (rightUnit a b)

/-- The common value of the two sides of a swallowtail of the evaluation. -/
abbrev swallowtailEvMiddle {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    tensorObj a b ⟶ unit :=
  tensorHom (rightUnitor a).hom (𝟙 b) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 b) ≫
    (associator a (tensorObj b a) b).hom ≫ tensorHom (𝟙 a) (associator b a b).hom ≫
      (associator a b (tensorObj a b)).inv ≫ tensorHom e (𝟙 (tensorObj a b)) ≫
        tensorHom (𝟙 unit) e ≫ (leftUnitor unit).hom

/-- The coherence 2-cell from the zigzag on `a` followed by the evaluation to the zigzag on `b`
followed by the evaluation, built from structure cells alone. With a cusp at either end it gives a
swallowtail composite. -/
abbrev zigzagEvIso {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    tensorHom (zigzagFst e c) (𝟙 b) ≫ e ≅ tensorHom (𝟙 a) (zigzagSnd e c) ≫ e :=
  let fst : tensorHom (zigzagFst e c) (𝟙 b) ≫ e ≅
      swallowtailEvMiddle e c :=
    whiskerRightIso (comp₅TensorRight _ _ _ _ _ b).symm e ≪⊗≫
      whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 b) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 b) ≫
          tensorHom (associator a b a).inv (𝟙 b))
        (whiskerLeftIso (tensorHom (tensorHom e (𝟙 a)) (𝟙 b))
            (whiskerRightIso (leftUnit a b) e ≪⊗≫
              whiskerLeftIso (associator unit a b).hom (leftUnitorNat e).symm) ≪⊗≫
          whiskerRightIso (associatorNatFirst e a b)
            (tensorHom (𝟙 unit) e ≫ (leftUnitor unit).hom)) ≪⊗≫
      whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 b) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 b))
        (whiskerRightIso (associator a (tensorObj b a) b).unit
          (tensorHom (associator a b a).inv (𝟙 b) ≫ (associator (tensorObj a b) a b).hom ≫
            tensorHom e (𝟙 (tensorObj a b)) ≫ tensorHom (𝟙 unit) e ≫ (leftUnitor unit).hom)) ≪⊗≫
      whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 b) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 b) ≫
          (associator a (tensorObj b a) b).hom)
        (whiskerRightIso (pentagonatorMixed a b a b)
          (tensorHom e (𝟙 (tensorObj a b)) ≫ tensorHom (𝟙 unit) e ≫ (leftUnitor unit).hom)) ≪⊗≫
      Iso.refl (swallowtailEvMiddle e c)
  let snd : tensorHom (𝟙 a) (zigzagSnd e c) ≫ e ≅
      swallowtailEvMiddle e c :=
    let p := tensorHom (rightUnitor a).hom (𝟙 b) ≫ tensorHom (tensorHom (𝟙 a) c) (𝟙 b) ≫
      (associator a (tensorObj b a) b).hom ≫ tensorHom (𝟙 a) (associator b a b).hom
    whiskerRightIso ((comp₅TensorLeft a _ _ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftUnitorInv a b) _) e ≪⊗≫
      whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 b))
        (whiskerRightIso (associatorNatSecond a c b).symm
          (tensorHom (𝟙 a) (associator b a b).hom ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) e) ≫
            tensorHom (𝟙 a) (rightUnitor b).inv ≫ e)) ≪⊗≫
      whiskerLeftIso p (whiskerLeftIso (tensorHom (𝟙 a) (tensorHom (𝟙 b) e))
        (whiskerRightIso (tensorRightUnitorInv a b) e)) ≪⊗≫
      whiskerLeftIso p (whiskerRightIso (associatorInvNatThird a b e)
        ((rightUnitor (tensorObj a b)).inv ≫ e)) ≪⊗≫
      whiskerLeftIso (p ≫ (associator a b (tensorObj a b)).inv ≫
          tensorHom (𝟙 (tensorObj a b)) e)
        ((rightUnitorNat e).mate.symm ≪≫ whiskerLeftIso _
          (WeakInverse.isoInv (.ofEquivalence (rightUnitor unit))
            (WeakInverse.ofEquivalence (leftUnitor unit)).symm rightUnitorUnitIso)) ≪⊗≫
      whiskerLeftIso (p ≫ (associator a b (tensorObj a b)).inv)
        (whiskerRightIso (interchange e e).symm (leftUnitor unit).hom) ≪⊗≫
      Iso.refl (swallowtailEvMiddle e c)
  fst ≪≫ snd.symm

/-- A 1-morphism tensored with the unit determines it up to a canonical 2-cell. -/
abbrev untensorUnit {a a' : B} {f g : a ⟶ a'}
    (p : tensorHom f (𝟙 unit) ≅ tensorHom g (𝟙 unit)) : f ≅ g :=
  cancelEquivalence (rightUnitor a')
    (rightUnitorNat f ≪≫ whiskerLeftIso _ p ≪≫ (rightUnitorNat g).symm)

/-- A braiding with the unit, between the unitors, is an identity. -/
abbrev braidingUnitIso (a : B) :
    (rightUnitor a).hom ≫ braiding a unit ≫ (leftUnitor a).hom ≅ 𝟙 a :=
  let u : B := unit
  let r := (rightUnitor a).hom
  let ℓ := (leftUnitor u).hom
  let lu := tensorHom (𝟙 a) ℓ
  let β := braiding a u
  let α := (associator a u u).hom
  let t := tensorHom β (𝟙 u)
  let l := (leftUnitor a).hom
  let e : tensorObj a u ≌ tensorObj u a :=
    { hom := β
      inv := braiding u a
      unit := syllepsis a u
      counit := adjointifyCounit (syllepsis a u) (syllepsis u a).symm
      left_triangle := adjointifyCounit_left_triangle _ _ }
  let q : α ≫ lu ≅ tensorHom (β ≫ l) (𝟙 u) :=
    cancelEquivalence e
      (α_ α lu β ≪≫ whiskerLeftIso α (braidingNat (𝟙 a) ℓ) ≪⊗≫
        whiskerLeftIso (α ≫ braiding a (tensorObj u u)) (leftUnit u a) ≪⊗≫
        whiskerRightIso (hexagonatorForward a u u) (leftUnitor (tensorObj u a)).hom ≪⊗≫
        whiskerLeftIso (t ≫ (associator u a u).hom) (leftUnitorNat β) ≪⊗≫
        whiskerLeftIso t (whiskerRightIso (leftUnit a u).symm β) ≪⊗≫
        whiskerRightIso (compTensorRight β l u) β)
  untensorUnit ((compTensorRight r (β ≫ l) u).symm ≪≫ whiskerLeftIso (tensorHom r (𝟙 u)) q.symm ≪≫
    middleUnit a u ≪≫ (tensorId a u).symm)

/-- A tensor product followed by the braiding, moved across it. -/
abbrev tensorSwap {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    tensorHom f g ≅ braiding a b ≫ tensorHom g f ≫ braiding b' a' :=
  let β := braiding b' a'
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (syllepsis a' b') ≪⊗≫
    whiskerRightIso (braidingNat f g) β ≪⊗≫ Iso.refl (braiding a b ≫ tensorHom g f ≫ β)

/-- The two zigzags on `a` agree once one of them has its evaluation and coevaluation turned by
braidings. -/
abbrev zigzagFlip {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    zigzagSnd (braiding b a ≫ e) (c ≫ braiding b a) ≅ zigzagFst e c :=
  let unitFst : (leftUnitor a).inv ≫ braiding unit a ≅ (rightUnitor a).hom :=
    (λ_ _).symm ≪≫
      whiskerRightIso (braidingUnitIso a).symm ((leftUnitor a).inv ≫ braiding unit a) ≪⊗≫
      whiskerLeftIso ((rightUnitor a).hom ≫ braiding a unit)
        (whiskerRightIso (leftUnitor a).unit.symm (braiding unit a)) ≪⊗≫
      whiskerLeftIso (rightUnitor a).hom (syllepsis a unit).symm ≪⊗≫ Iso.refl (rightUnitor a).hom
  let unitSnd : braiding unit a ≫ (rightUnitor a).inv ≅ (leftUnitor a).hom :=
    (ρ_ _).symm ≪≫
      whiskerLeftIso (braiding unit a ≫ (rightUnitor a).inv) (braidingUnitIso a).symm ≪⊗≫
      whiskerLeftIso (braiding unit a)
        (whiskerRightIso (rightUnitor a).counit (braiding a unit ≫ (leftUnitor a).hom)) ≪⊗≫
      whiskerRightIso (syllepsis unit a).symm (leftUnitor a).hom ≪⊗≫ Iso.refl (leftUnitor a).hom
  let middle : braiding a (tensorObj b a) ≫ (associator b a a).hom ≫ braiding b (tensorObj a a) ≫
      (associator a a b).hom ≫ braiding a (tensorObj a b) ≅ (associator a b a).inv :=
    let k := braiding a (tensorObj a b)
    let A := (associator b a a).hom
    let A' := (associator a a b).hom
    let h := braiding b (tensorObj a a)
    let z := (associator a b a).inv
    let p := tensorHom (braiding a b) (𝟙 a)
    let q := tensorHom (𝟙 a) (braiding b a)
    let q' := tensorHom (𝟙 a) (braiding a b)
    let t := tensorHom (braiding a a) (𝟙 b)
    let cancel (x y w : B) :=
      compTensorRight (braiding x y) (braiding y x) w ≪≫
        tensorIso (syllepsis x y).symm (Iso.refl (𝟙 w)) ≪≫ tensorId (tensorObj x y) w
    (λ_ _).symm ≪≫ whiskerRightIso (associator a b a).counit.symm
      (braiding a (tensorObj b a) ≫ A ≫ h ≫ A' ≫ k) ≪⊗≫
      whiskerLeftIso z (whiskerRightIso (hexagonatorForward a b a) (h ≫ A' ≫ k)) ≪⊗≫
      whiskerLeftIso (z ≫ p ≫ A)
        (whiskerRightIso (braidingNat (𝟙 b) (braiding a a)) (A' ≫ k)) ≪⊗≫
      whiskerLeftIso (z ≫ p ≫ A ≫ h ≫ t ≫ A' ≫ k) (associator a b a).unit ≪⊗≫
      whiskerLeftIso (z ≫ p ≫ A ≫ h ≫ t)
        (whiskerRightIso (hexagonatorForward a a b) z) ≪⊗≫
      whiskerLeftIso (z ≫ p ≫ A ≫ h)
        (whiskerRightIso (cancel a a b) (A' ≫ q' ≫ z)) ≪⊗≫
      whiskerLeftIso (z ≫ p) (whiskerRightIso (hexagonatorForward b a a) (q' ≫ z)) ≪⊗≫
      whiskerLeftIso z (whiskerRightIso (cancel a b a)
        ((associator a b a).hom ≫ q ≫ q' ≫ z)) ≪⊗≫
      whiskerLeftIso (z ≫ (associator a b a).hom)
        (whiskerRightIso (compTensorLeft a (braiding b a) (braiding a b) ≪≫
          tensorIso (Iso.refl (𝟙 a)) (syllepsis b a).symm ≪≫ tensorId a (tensorObj b a)) z) ≪⊗≫
      whiskerRightIso (associator a b a).counit z ≪⊗≫ Iso.refl z
  whiskerLeftIso (leftUnitor a).inv
      (whiskerRightIso (compTensorRight c (braiding b a) a).symm _) ≪⊗≫
    whiskerLeftIso ((leftUnitor a).inv ≫ tensorHom c (𝟙 a) ≫
        tensorHom (braiding b a) (𝟙 a) ≫ (associator a b a).hom)
      (whiskerRightIso (compTensorLeft a (braiding b a) e).symm (rightUnitor a).inv) ≪⊗≫
    whiskerLeftIso ((leftUnitor a).inv ≫ tensorHom c (𝟙 a))
      (whiskerRightIso (hexagonatorForward b a a).symm
        (tensorHom (𝟙 a) e ≫ (rightUnitor a).inv)) ≪⊗≫
    whiskerLeftIso (leftUnitor a).inv
      (whiskerRightIso (tensorSwap c (𝟙 a))
        ((associator b a a).hom ≫ braiding b (tensorObj a a) ≫ (associator a a b).hom ≫
          tensorHom (𝟙 a) e ≫ (rightUnitor a).inv)) ≪⊗≫
    whiskerRightIso unitFst
      (tensorHom (𝟙 a) c ≫ braiding a (tensorObj b a) ≫ (associator b a a).hom ≫
        braiding b (tensorObj a a) ≫ (associator a a b).hom ≫ tensorHom (𝟙 a) e ≫
          (rightUnitor a).inv) ≪⊗≫
    whiskerLeftIso ((rightUnitor a).hom ≫ tensorHom (𝟙 a) c ≫ braiding a (tensorObj b a) ≫
        (associator b a a).hom ≫ braiding b (tensorObj a a) ≫ (associator a a b).hom)
      (whiskerRightIso (tensorSwap (𝟙 a) e) (rightUnitor a).inv) ≪⊗≫
    whiskerLeftIso ((rightUnitor a).hom ≫ tensorHom (𝟙 a) c)
      (whiskerRightIso middle
        (tensorHom e (𝟙 a) ≫ braiding unit a ≫ (rightUnitor a).inv)) ≪⊗≫
    whiskerLeftIso ((rightUnitor a).hom ≫ tensorHom (𝟙 a) c ≫ (associator a b a).inv ≫
        tensorHom e (𝟙 a))
      unitSnd ≪⊗≫
    Iso.refl (zigzagFst e c)

end Canon.SymmetricMonoidalBicategoryData
