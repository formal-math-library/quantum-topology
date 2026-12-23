import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.AssociatorOfPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingPentagon

/-!
# Associativity of external products along smooth maps

The associators of external products of D-modules are an associativity of the system of external
products over smooth spaces: they take `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l`.

## Main definitions

* `LanglandsSatake.smoothAssociatorSystem`

## Main results

* `LanglandsSatake.isPairingAssociator_assocM`, `LanglandsSatake.isIso_assocM`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra smooth_hom_prod

variable {k : Type u} [Field k] [CharZero k]

/-- Products of sections are natural in the system. -/
theorem emap_externalPairing {P Q : SmoothSpace k} {A A' : P.Modules} {B B' : Q.Modules}
    (a : A ⟶ A') (b : B ⟶ B') (U : P.toOver.left.Opens) (W : Q.toOver.left.Opens)
    (x : DSections A U) (y : DSections B W) :
    ((smoothExternalSystem k).emap a b).val.app (op _)
        ((externalPairing P.toOver Q.toOver A B).app U W x y) =
      (externalPairing P.toOver Q.toOver A' B').app U W (a.val.app (op U) x)
        (b.val.app (op W) y) :=
  (congrArg (fun η : ((externalProduct P.toOver Q.toOver).obj A).obj B ⟶ _ =>
    η.val.app (op _) ((externalPairing P.toOver Q.toOver A B).app U W x y))
      (show (smoothExternalSystem k).emap a b = _ from rfl)).trans
    (externalProduct_map_externalPairing a b U W x y)

section OfProducts

variable
  (ext : ∀ X Y : Over (Spec (CommRingCat.of k)),
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
  (pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N))
  (assoc : ∀ (X Y Z : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (L : SheafOfModules.{u} (differentialOperatorSheaf Z)),
    (modulePullback (Limits.prod.associator X Y Z).hom).obj
        (((ext X (Y ⨯ Z)).obj M).obj (((ext Y Z).obj N).obj L)) ≅
      ((ext (X ⨯ Y) Z).obj (((ext X Y).obj M).obj N)).obj L)

/-- An associator of products over the field, read between smooth spaces. -/
def assocMOfProducts {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules) :
    ((smoothPullbackSystem k).pull (SmoothSpace.associator P Q R)).obj
        (((ext P.toOver
          (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R))).obj A).obj
          (((ext Q.toOver R.toOver).obj B).obj C)) ⟶
      ((ext (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q)) R.toOver).obj
        (((ext P.toOver Q.toOver).obj A).obj B)).obj C :=
  (assoc P.toOver Q.toOver R.toOver A B C).hom

/-- It carries products of pairings as the associator does. -/
theorem isPairingAssociator_assocMOfProducts
    (h : ∀ (X Y Z : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (L : SheafOfModules.{u} (differentialOperatorSheaf Z)),
    IsPairingAssociator (Limits.prod.associator X Y Z).hom (pair X Y M N) (pair (X ⨯ Y) Z _ L)
      (pair Y Z N L) (pair X (Y ⨯ Z) M _) (assoc X Y Z M N L).hom)
    {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules) :
    IsPairingAssociator (SmoothSpace.associator P Q R).map (pair P.toOver Q.toOver A B)
      (pair (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q)) R.toOver
        (((ext P.toOver Q.toOver).obj A).obj B) C)
      (pair Q.toOver R.toOver B C)
      (pair P.toOver (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) A
        (((ext Q.toOver R.toOver).obj B).obj C))
      (assocMOfProducts ext assoc A B C) :=
  h P.toOver Q.toOver R.toOver A B C

/-- It is invertible. -/
theorem isIso_assocMOfProducts {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules)
    (C : R.Modules) : IsIso (assocMOfProducts ext assoc A B C) :=
  inferInstanceAs (IsIso (assoc P.toOver Q.toOver R.toOver A B C).hom)

end OfProducts

/-- The comparison of the two bracketings in the system. -/
def smoothAssocM {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules) :
    ((smoothPullbackSystem k).pull (SmoothSpace.associator P Q R)).obj
        ((((smoothExternalSystem k).ext P
          (((smoothExternalSystem k).tensor.obj Q).obj R)).obj A).obj
            ((((smoothExternalSystem k).ext Q R).obj B).obj C)) ⟶
      (((smoothExternalSystem k).ext (((smoothExternalSystem k).tensor.obj P).obj Q) R).obj
        ((((smoothExternalSystem k).ext P Q).obj A).obj B)).obj C :=
  assocMOfProducts (fun X Y => externalProduct (k := k) X Y)
    (fun X Y Z _ _ _ M N L => externalProductAssociator X Y Z M N L) A B C

/-- It takes `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l`. -/
theorem isPairingAssociator_smoothAssocM {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules)
    (C : R.Modules) :
    IsPairingAssociator (SmoothSpace.associator P Q R).map (externalPairing P.toOver Q.toOver A B)
      (externalPairing (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q))
        R.toOver
        ((((smoothExternalSystem k).ext P Q).obj A).obj B) C)
      (externalPairing Q.toOver R.toOver B C)
      (externalPairing P.toOver
        (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) A
        ((((smoothExternalSystem k).ext Q R).obj B).obj C))
      (smoothAssocM A B C) :=
  isPairingAssociator_assocMOfProducts (fun X Y => externalProduct (k := k) X Y)
    (fun X Y => externalPairing X Y)
    (fun X Y Z _ _ _ M N L => externalProductAssociator X Y Z M N L)
    (fun X Y Z _ _ _ M N L => isPairingAssociator_externalProductAssociator X Y Z M N L) A B C

variable (k) in
/-- **The associativity of external products of D-modules on smooth spaces.** -/
def smoothAssociatorSystem : AssociatorSystem (smoothExternalSystem k) :=
  AssociatorSystem.ofPairing (E := smoothExternalSystem k) (fstV := fun _ _ => prod.fst)
    (sndV := fun _ _ => prod.snd) (fun f g => SmoothSpace.tensorMap_fst f g)
    (fun f g => SmoothSpace.tensorMap_snd f g)
    (fun P Q A B => externalPairing P.toOver Q.toOver A B) emap_externalPairing
    (fun P Q A B => isGeneratedBy_externalPairing P.toOver Q.toOver A B)
    (fun f g A B => isPairingPullback_theta f g A B) (assocV := SmoothSpace.associator)
    (fun _ _ _ => associator_fst rfl) (fun _ _ _ => associator_snd_fst rfl)
    (fun _ _ _ => associator_snd_snd rfl) (assocM := smoothAssocM)
    isPairingAssociator_smoothAssocM fun f g h => SmoothSpace.associator_naturality f g h

/-- The associativity of products of spaces is that of the products over the field. -/
theorem smoothAssociatorSystem_assocV (P Q R : SmoothSpace k) :
    ((smoothAssociatorSystem k).assocV P Q R).map =
      (Limits.prod.associator P.toOver Q.toOver R.toOver).hom :=
  rfl

/-- The comparison of the system takes `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l`. -/
theorem isPairingAssociator_assocM {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules)
    (C : R.Modules) :
    IsPairingAssociator (SmoothSpace.associator P Q R).map (externalPairing P.toOver Q.toOver A B)
      (externalPairing (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q))
        R.toOver
        ((((smoothExternalSystem k).ext P Q).obj A).obj B) C)
      (externalPairing Q.toOver R.toOver B C)
      (externalPairing P.toOver
        (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) A
        ((((smoothExternalSystem k).ext Q R).obj B).obj C))
      ((smoothAssociatorSystem k).assocM A B C) :=
  isPairingAssociator_smoothAssocM A B C

/-- The comparison of the system is invertible. -/
theorem isIso_assocM {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules) :
    IsIso ((smoothAssociatorSystem k).assocM A B C) :=
  isIso_assocMOfProducts (fun X Y => externalProduct (k := k) X Y)
    (fun X Y Z _ _ _ M N L => externalProductAssociator X Y Z M N L) A B C

end SatakePackage.LanglandsSatake

end
