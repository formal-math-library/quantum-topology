import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Links
import Mathlib.CategoryTheory.Sites.Point.Conservative

/-!
# The lisse-étale site of a quotient stack has enough points

## Main results

* `WebsterWilliamson.QuotientStack.isConservativeFamilyOfPoints_toPoint`: the geometric points are
  enough points.
-/

open CategoryTheory Opposite GrothendieckTopology Point ofIsCofiltered

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F]

variable (S F) in
/-- The geometric points are enough points of the lisse-étale site. -/
theorem isConservativeFamilyOfPoints_toPoint :
    (ObjectProperty.ofObj
      (GeometricPoint.toPoint (S := S) (F := F))).IsConservativeFamilyOfPoints :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have : HasSheafify (lisseEtaleTopology S F) Type := hasSheafifyEssentiallySmallSite.{0} _ _
  .mk' fun X R hR T ↦ by
    obtain ⟨z, hz, hT⟩ := X.exists_value T
    let P : GeometricPoint S F := ⟨X, z, hz⟩
    let p := Over.forget P ⋙ GeometricPoint.forget
    obtain ⟨Y, g, hg, y, hy⟩ := hR ⟨P.toPoint, ⟨P⟩⟩ (fiberMk (p := p) (U := Over.mk (𝟙 P)) (𝟙 X))
    obtain ⟨V, f, rfl⟩ := fiberMk_jointly_surjective y
    obtain ⟨W, a, b, h⟩ := WebsterWilliamson.GrothendieckTopology.Point.fiberMk_eq_iff.1
      ((fiber_map_fiberMk p f g).symm.trans hy)
    have h' : W.hom.1 = (a.left.1 ≫ f) ≫ g :=
      (congrArg Subtype.val (Over.w b)).symm.trans (h.symm.trans (Category.assoc _ _ _).symm)
    refine ⟨W.left.scheme, W.hom.1, ?_, W.hom.2.1, ?_⟩
    · rw [h']
      exact R.downward_closed hg _
    · refine (Weil.isOpenMap_spectrumMap W.hom.2.1).isOpen_range.stableUnderGeneralization
        ((PrimeSpectrum.le_iff_specializes T P.prime).1 hT) ⟨W.left.prime, ?_⟩
      exact GeometricPoint.comap_prime W.hom

end WebsterWilliamson.QuotientStack
