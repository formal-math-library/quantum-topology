import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RepresentationVectors

/-!
# Sheaves of representations at a frame

At a frame of the trivial torsor the sheaf of a representation on a classifying stack is the sheaf
of its underlying vector space.  This is an isomorphism of monoidal functors.

## Main definitions

* `SatakeTheory.MainEquivalence.groundFunctor`: vector spaces as sheaves.
* `SatakeTheory.MainEquivalence.frameIso`: the sheaves of representations at a frame.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory InfinityCat.HomotopyAction DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.PerfectStacks DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  InfinityCat.SymmetricMonoidalInfinityCategory HopfAlgebra SatakeTheory.RepValue
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open Functor.LaxMonoidal (ε μ)

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

section Composites

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {X Y Z : Prestack k}
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Pullback of sheaves along a composite. -/
abbrev colourComp :
    pullbackColourMap hm g ⋙ pullbackColourMap hm f ≅ pullbackColourMap hm (f ≫ g) :=
  (colourPullbacks hm).comp (rfl : f ≫ g = f ≫ g)

instance : NatTrans.IsMonoidal (colourComp hm f g).hom :=
  (colourPullbacks hm).isMonoidal_comp (rfl : f ≫ g = f ≫ g)

end Composites

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P Z T : Prestack k}
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hl : IsSymMonFunctor (proj k H) (qcohMonoidal hm Z).proj (toSections k H ≫ G)) (p : P ⟶ Z)
  (a : T ⟶ P)

/-- Vector spaces as sheaves. -/
abbrev groundFunctor : FDComod.{u, u} k k ⥤ ColoursQCoh hm T :=
  repColours k k ⋙ groundSheaves hl p ⋙ pullbackColourMap hm a

variable {p}
  (e : forgetColours k H ⋙ groundSheaves hl p ≅ complexColours hl ⋙ pullbackColourMap hm p)
  (c : pullbackColourMap hm p ⋙ pullbackColourMap hm a ≅ pullbackColourMap hm (a ≫ p))

/-- The sheaves of complexes at a frame. -/
def frameColours : forgetColours k H ⋙ groundSheaves hl p ⋙ pullbackColourMap hm a ≅
    complexColours hl ⋙ pullbackColourMap hm (a ≫ p) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c

instance [NatTrans.IsMonoidal e.hom] [NatTrans.IsMonoidal c.hom] :
    NatTrans.IsMonoidal (frameColours hl a e c).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
    Functor.whiskerRight e.hom _ ≫ (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ c.hom))

/-- The sheaves of vector spaces as those of complexes. -/
def groundIso : restrictRep (Bialgebra.counitBialgHom k H) ⋙ groundFunctor hl p a ≅
    repColours k H ⋙ forgetColours k H ⋙ groundSheaves hl p ⋙ pullbackColourMap hm a :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictRepColours (Bialgebra.counitBialgHom k H)).symm _ ≪≫
      Functor.associator _ _ _

instance : NatTrans.IsMonoidal (groundIso hl (p := p) a).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (restrictRepColours (Bialgebra.counitBialgHom k H)).inv _ ≫
      (Functor.associator _ _ _).hom))

/-- The sheaves of representations at a frame. -/
def frameIso : restrictRep (Bialgebra.counitBialgHom k H) ⋙ groundFunctor hl p a ≅
    (repColours k H ⋙ complexColours hl) ⋙ pullbackColourMap hm (a ≫ p) :=
  groundIso hl a ≪≫ Functor.isoWhiskerLeft _ (frameColours hl a e c) ≪≫
    (Functor.associator _ _ _).symm

instance [NatTrans.IsMonoidal e.hom] [NatTrans.IsMonoidal c.hom] :
    NatTrans.IsMonoidal (frameIso hl a e c).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((groundIso hl a).hom ≫
    Functor.whiskerLeft _ (frameColours hl a e c).hom ≫ (Functor.associator _ _ _).inv))

/-- Its components. -/
theorem frameIso_app (V : FDComod.{u, u} k H) : (frameIso hl a e c).hom.app V =
    (pullbackColourMap hm a).map (e.hom.app (repColour V)) ≫
      c.hom.app ((complexColours hl).obj (repColour V)) := by
  have h₁ : (groundIso hl (p := p) a).hom.app V = 𝟙 _ :=
    (Category.id_comp _).trans ((Category.comp_id _).trans
      ((groundSheaves hl p ⋙ pullbackColourMap hm a).map_id _))
  have h₂ : (frameColours hl a e c).hom.app (repColour V) =
      (pullbackColourMap hm a).map (e.hom.app (repColour V)) ≫
        c.hom.app ((complexColours hl).obj (repColour V)) :=
    (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  refine (congrArg (· ≫ (frameColours hl a e c).hom.app (repColour V) ≫ 𝟙 _) h₁).trans ?_
  exact (Category.id_comp _).trans ((Category.comp_id _).trans h₂)

end SatakeTheory.MainEquivalence

end
