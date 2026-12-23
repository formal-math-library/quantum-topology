import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Trivial

/-!
# The gerbe of square roots on a product

A square root, at a point of a product, of the inverse image of a line on the first factor is one of
the line at the first component.  So the gerbe of the inverse image is the product of the gerbe with
the second factor, and a trivialisation of the line gives a section of this product.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main definitions

* `SatakeTheory.Tori.gerbeToProd` and `SatakeTheory.Tori.prodToGerbe`: the comparison.
* `SatakeTheory.Tori.prodSection`: the section.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry LanglandsStatement

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} (L : StackLine W)
  (T : ClassicalPrestack k)

/-- The inverse image of a line on the first factor of a product. -/
abbrev prodLine : StackLine (W.prod T) :=
  L.pullback (ClassicalPrestack.fiberProductFst W.toFinal T.toFinal)

/-- A square root at a point of the product, as a square root at its first component together with
the second. -/
def gerbeToProd : (squareRootGerbe (prodLine L T)).toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod T).toBasedCategory where
  obj P :=
    { fst :=
        { point := P.point.fst
          root := P.root
          invertible := P.invertible
          square := P.square
          square_surjective := P.square_surjective }
      snd := P.point.snd
      iso := P.point.iso
      isHomLift := P.point.isHomLift }
  map m :=
    { fst :=
        { point := m.point.fst
          root := m.root
          root_smul := m.root_smul
          span_range_root := m.span_range_root
          map_square := m.map_square }
      snd := m.point.snd
      w := m.point.w }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- A square root at the first component of a point of the product, as one at that point. -/
def prodToGerbe : ((squareRootGerbe L).prod T).toBasedCategory ⥤ᵇ
    (squareRootGerbe (prodLine L T)).toBasedCategory where
  obj P :=
    { point := { fst := P.fst.point, snd := P.snd, iso := P.iso, isHomLift := P.isHomLift }
      root := P.fst.root
      invertible := P.fst.invertible
      square := P.fst.square
      square_surjective := P.fst.square_surjective }
  map m :=
    { point := { fst := m.fst.point, snd := m.snd, w := m.w }
      root := m.fst.root
      root_smul := m.fst.root_smul
      span_range_root := m.fst.span_range_root
      map_square := m.fst.map_square }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

theorem gerbeToProd_comp_prodToGerbe :
    (gerbeToProd L T).comp (prodToGerbe L T) = BasedFunctor.id _ := rfl

theorem prodToGerbe_comp_gerbeToProd :
    (prodToGerbe L T).comp (gerbeToProd L T) = BasedFunctor.id _ := rfl

variable {L}

/-- A trivialisation of a line trivialises its inverse image. -/
def prodTrivialisation (e : StackLine.Iso (StackLine.trivial W) L) :
    StackLine.Iso (StackLine.trivial (W.prod T)) (prodLine L T) where
  app P := e.app P.fst
  naturality φ x := e.naturality φ.fst x

/-- The section of the product of the gerbe of a trivialised line. -/
abbrev prodSection (e : StackLine.Iso (StackLine.trivial W) L) :
    (W.prod T).toBasedCategory ⥤ᵇ ((squareRootGerbe L).prod T).toBasedCategory :=
  (sqrtSection (prodTrivialisation T e)).comp (gerbeToProd L T)

theorem prodSection_comp_fst (e : StackLine.Iso (StackLine.trivial W) L) :
    (prodSection T e).comp (ClassicalPrestack.fiberProductFst _ _) =
      (ClassicalPrestack.fiberProductFst _ _).comp (sqrtSection e) := rfl

theorem prodSection_comp_snd (e : StackLine.Iso (StackLine.trivial W) L) :
    (prodSection T e).comp (ClassicalPrestack.fiberProductSnd _ _) =
      ClassicalPrestack.fiberProductSnd _ _ := rfl

end SatakeTheory.Tori
