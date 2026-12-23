import Canon.LanglandsSatake.ExternalProduct

/-!
# The external product as a tensor product

The values of the external product are tensor products of inverse images, and its pairing is the
one of the two units. Proofs move between the two forms along these equations.

## Main results

* `LanglandsSatake.externalProduct_obj_obj_eq`, `LanglandsSatake.externalPairing_heq`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra

/-- A curried functor on a product of functors, on two objects. -/
theorem curry_prod_comp_obj_obj {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (F : A ⥤ C) (G : B ⥤ D) (T : C × D ⥤ E) {H : A ⥤ B ⥤ E}
    (hH : H = Functor.curry.obj (F.prod G ⋙ T)) (M : A) (N : B) :
    (H.obj M).obj N = T.obj (F.obj M, G.obj N) := by
  subst hH
  rfl

/-- The value of a functor as a constant: two such values are compared by their arguments. -/
def functorValue {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (x : C) : D :=
  F.obj x

/-- An element over a value of a curried functor `H` on a product of functors, compared with an
element over the value of the outer functor. -/
theorem heq_of_eq_curry {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] {F : A ⥤ C} {G : B ⥤ D} {T : C × D ⥤ E} {H : A ⥤ B ⥤ E}
    (_ : H = Functor.curry.obj (F.prod G ⋙ T)) {M : A} {N : B} {τ : E → Type*}
    {a : τ ((H.obj M).obj N)} (b : τ (functorValue T ((F.prod G).obj (M, N)))) (hb : HEq a b)
    {c : τ (functorValue T (F.obj M, G.obj N))} (hc : HEq b c) : HEq a c :=
  hb.trans hc

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The values of the external product are tensor products of inverse images. -/
theorem externalProduct_obj_obj_eq (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).obj M).obj N = (tensorModules (X ⨯ Y)).obj
      ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.obj M,
        (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj N) :=
  curry_prod_comp_obj_obj _ _ _ externalProduct_eq M N

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- The pairing is the one of the units of the two inverse images. -/
theorem externalPairing_heq (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    HEq (externalPairing X Y M N) (pairingOfMaps (transferUnit (prod.fst : X ⨯ Y ⟶ X) M)
      (transferUnit (prod.snd : X ⨯ Y ⟶ Y) N)) := by
  let τ := DModulePairing (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) M N
  let v : τ (functorValue (tensorModules (X ⨯ Y))
      ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.obj M,
        (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj N)) :=
    pairingOfMaps (transferUnit prod.fst M) (transferUnit prod.snd N)
  exact HEq.trans (b := v) (heq_of_eq_curry (H := externalProduct X Y) rfl (τ := τ)
    (externalPairing X Y M N) HEq.rfl HEq.rfl) HEq.rfl

end SatakePackage.LanglandsSatake

end
