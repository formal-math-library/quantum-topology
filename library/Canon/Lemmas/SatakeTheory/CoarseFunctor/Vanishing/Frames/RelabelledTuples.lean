import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TuplePowers
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# Relabelling of framed tuples and of tuples of points

A bundle near the entries of a tuple gives the tuple of the images of the entries in the de Rham
space of the curve, and so does a framed bundle near a point `x` and the entries.  Here this is
shown to be compatible with relabelling.

## Main results

* `SatakeTheory.CoarseFunctor.SubsetFamily.map_relabel_spreadProj`
* `SatakeTheory.CoarseFunctor.FramedFamily.map_relabel_forgetPoint_spreadProj`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsSpectral FurtherNotions
  LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I J : Type u} [Finite I]
  [Nonempty I] [Finite J] [Nonempty J]

/-- The tuple of a relabelled tuple with a bundle is the relabelled tuple. -/
theorem SubsetFamily.map_relabel_spreadProj (W : Prestack k) (φ : J → I) :
    (spreads X W).map (relabel φ) ≫ (tuplesSpreadIso X W J).hom ≫ spreadProj X W J =
      (tuplesSpreadIso X W I).hom ≫ spreadProj X W I ≫ tuplesDiagonal X φ := by
  have h (K : Type u) [Finite K] [Nonempty K] :
      (tuplesSpreadIso X W K).hom ≫ spreadProj X W K ≫ (tuplesMarks X K).hom =
        spreadOver.toBase X W _ :=
    ((Iso.inv_comp_eq _).1 (tuplesSpreadIso_inv_toBase X W K)).symm
  have h₁ : (spreads X W).map (relabel φ) ≫ spreadOver.toBase X W _ =
      spreadOver.toBase X W _ ≫ (functorDeRham k).map (relabel φ).index :=
    spreadOver.shrink_toBase W _ (relabel φ).subset_le
  have h₂ := tuplesDiagonal_tuplesMarks X φ
  rw [← cancel_mono (tuplesMarks X J).hom]
  simp only [Category.assoc]
  rw [h, h₂]
  exact h₁.trans ((congrArg (· ≫ _) (h I).symm).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

namespace FramedFamily

variable (x : (Prestack.algebraPoints X).sections) {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- The tuple of a relabelled framed tuple is the relabelled tuple. -/
theorem map_relabel_forgetPoint_spreadProj (φ : J → I) :
    (framedSpreads x e he).map (relabel x φ) ≫ forgetPoint x e he (.tuples X J) ≫
        (tuplesSpreadIso X W J).hom ≫ spreadProj X W J =
      forgetPoint x e he (.tuples X I) ≫ (tuplesSpreadIso X W I).hom ≫ spreadProj X W I ≫
        tuplesDiagonal X φ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (map_withPointMap_forgetPoint x e he (SubsetFamily.relabel φ))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SubsetFamily.map_relabel_spreadProj W φ))))

end FramedFamily

end SatakeTheory.CoarseFunctor

end
