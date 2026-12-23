import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Interchange

/-!
# The inverse of an interchange

The inverses of the isomorphisms of an interchange of two actions form one of the actions in the
other order.

## Main definitions

* `Canon.TwoKacMoody.Action.Interchange.symm`
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B : Action k D I}

omit [Preadditive D] in
/-- Inverting the sides of an intertwining relation. -/
lemma inv_comp_of_comp_hom {X Y X' Y' : D} (e : X ≅ Y) (e' : X' ≅ Y') {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

namespace Interchange

variable (K : Interchange A B)

/-- The composite of two interchanges that moves two strands of `A` past one of `B`. -/
def pastRight (s s' t : SignedIndex I) (M : D) :
    (A.G s).obj ((A.G s').obj ((B.G t).obj M)) ≅ (B.G t).obj ((A.G s).obj ((A.G s').obj M)) :=
  (A.G s).mapIso ((K.iso s' t).app M) ≪≫ (K.iso s t).app ((A.G s').obj M)

/-- The composite of two interchanges that moves one strand of `A` past two of `B`. -/
def pastLeft (s t t' : SignedIndex I) (M : D) :
    (A.G s).obj ((B.G t).obj ((B.G t').obj M)) ≅ (B.G t).obj ((B.G t').obj ((A.G s).obj M)) :=
  (K.iso s t).app ((B.G t').obj M) ≪≫ (B.G t).mapIso ((K.iso s t').app M)

/-- The inverse interchange. -/
def symm : Interchange B A where
  iso s t := (K.iso t s).symm
  dot_left i t M := inv_comp_of_comp_hom ((K.iso t (pos i)).app M) ((K.iso t (pos i)).app M)
    (K.dot_right t i M)
  dot_right s j M := inv_comp_of_comp_hom ((K.iso (pos j) s).app M) ((K.iso (pos j) s).app M)
    (K.dot_left j s M)
  cross_left i j t M := by
    have h := inv_comp_of_comp_hom (K.pastLeft t (pos i) (pos j) M) (K.pastLeft t (pos j) (pos i) M)
      (a := (A.G t).map (B.crossApp i j M)) (b := B.crossApp i j ((A.G t).obj M))
      (by simpa [pastLeft] using K.cross_right t i j M)
    simpa [pastLeft] using h
  cross_right s i j M := by
    have h := inv_comp_of_comp_hom (K.pastRight (pos i) (pos j) s M)
      (K.pastRight (pos j) (pos i) s M)
      (a := A.crossApp i j ((B.G s).obj M)) (b := (B.G s).map (A.crossApp i j M))
      (by simpa [pastRight] using K.cross_left i j s M)
    simpa [pastRight] using h
  unit_left i t M := by
    have h : (A.G t).map (B.unitApp i M) ≫ (K.pastLeft t (neg i) (pos i) M).hom =
        B.unitApp i ((A.G t).obj M) := by simpa [pastLeft] using K.unit_right t i M
    simpa [pastLeft] using ((Iso.eq_comp_inv _).2 h).symm
  counit_left i t M := by
    have h : (K.pastLeft t (pos i) (neg i) M).hom ≫ B.counitApp i ((A.G t).obj M) =
        (A.G t).map (B.counitApp i M) := by simpa [pastLeft] using K.counit_right t i M
    simpa [pastLeft] using ((Iso.eq_inv_comp _).2 h).symm
  unit_right s i M := by
    have h : A.unitApp i ((B.G s).obj M) ≫ (K.pastRight (neg i) (pos i) s M).hom =
        (B.G s).map (A.unitApp i M) := by simpa [pastRight] using K.unit_left i s M
    simpa [pastRight] using ((Iso.eq_comp_inv _).2 h).symm
  counit_right s i M := by
    have h : (K.pastRight (pos i) (neg i) s M).hom ≫ (B.G s).map (A.counitApp i M) =
        A.counitApp i ((B.G s).obj M) := by simpa [pastRight] using K.counit_left i s M
    simpa [pastRight] using ((Iso.eq_inv_comp _).2 h).symm

end Interchange

end Canon.TwoKacMoody.Action

end
