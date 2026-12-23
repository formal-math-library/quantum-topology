import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection

/-!
# Pullback along composites on monoidal homotopy categories

Pullback of sheaves along a composite is the composite of pullbacks on monoidal homotopy
categories, by a monoidal isomorphism whose components are identifications of objects.

## Main results

* `LanglandsSpectral.RankOne.pullbackColourMapComp`, with its components.
-/

universe u

open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.Operators

open SatakeTheory.RankOne _root_.InfinityCat _root_.InfinityCat.Operators

variable {C D E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hg : IsSymmetricMonoidalFunctor D E g)

/-- The components of the isomorphism of a composite are identifications of objects. -/
theorem exists_colourMapComp_app {h : C.total ⟶ E.total} (hh : IsSymmetricMonoidalFunctor C E h)
    (e : f ≫ g = h) {F G H} (hF : F = colourMap hf) (hG : G = colourMap hg) (hH : H = colourMap hh)
    (i : F ⋙ G ≅ H) (hi : HEq i (colourMapComp hf hg hh e))
    (x : Colours (isOperatorCategory_homotopyIndex C)) : ∃ p, i.hom.app x = eqToHom p := by
  subst e hF hG hH
  rw [eq_of_heq hi]
  exact ⟨rfl, colourMapComp_app hf hg hh x⟩

end SatakeTheory.RankOne.InfinityCat.Operators

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Pullback along a composite. -/
def pullbackColourMapComp :
    pullbackColourMap hm g ⋙ pullbackColourMap hm f ≅ pullbackColourMap hm (f ≫ g) :=
  colourMapComp (C := qcohMonoidal hm Z) (D := qcohMonoidal hm Y) (E := qcohMonoidal hm X)
    (isSymMonFunctor_pullback hm g) (isSymMonFunctor_pullback hm f)
    (isSymMonFunctor_pullback hm (f ≫ g)) (pullback_comp f g).symm

instance : NatTrans.IsMonoidal (pullbackColourMapComp hm f g).hom := by
  unfold pullbackColourMapComp colourMapComp
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The components are identifications of objects. -/
theorem exists_pullbackColourMapComp_app (M : Colours (isOperatorCategory_homotopyIndex
    (qcohMonoidal hm Z))) : ∃ h, (pullbackColourMapComp hm f g).hom.app M = eqToHom h :=
  InfinityCat.Operators.exists_colourMapComp_app
    (C := qcohMonoidal hm Z) (D := qcohMonoidal hm Y) (E := qcohMonoidal hm X)
    (isSymMonFunctor_pullback hm g) (isSymMonFunctor_pullback hm f)
    (isSymMonFunctor_pullback hm (f ≫ g)) (pullback_comp f g).symm rfl rfl rfl
    (pullbackColourMapComp hm f g) HEq.rfl M

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
