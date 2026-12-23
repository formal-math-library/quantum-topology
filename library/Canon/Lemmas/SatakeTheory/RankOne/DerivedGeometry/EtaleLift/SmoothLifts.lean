import Canon.Lemmas.DerivedGeometry.EtaleLift.CellCriterion
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothHorns
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.CellModel

/-!
# Maps out of a smooth map of animated algebras

If dg algebras and animated algebras agree, a smooth map of animated algebras over a field of
characteristic zero is isomorphic to the edge of a cell extension of semifree algebras with null
tests of positive degree.  So maps of arrows out of it are given by a map of the sources and a
compatible map on `π₀` of the targets.

## Main results

* `DerivedGeometry.animatedAlgebras.exists_iso_algebraEdge_of_isSmooth`: the model.
* `DerivedGeometry.animatedAlgebras.liftsArrowMaps_of_isSmooth`: the mapping property.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat SatakeTheory.RankOne.InfinityCat CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.animatedAlgebras

open _root_.DerivedGeometry _root_.DerivedGeometry.animatedAlgebras

variable {k : Type u} [Field k] [CharZero k]

/-- **Models of smooth maps.** -/
theorem exists_iso_algebraEdge_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    (f : (animatedAlgebraMaps k) _⦋0⦌) (hf : IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    ∃ (R : (semifreeAlgebras k).Obj) (E : CellExtension R.1) (GA : FreeGenerators E.total)
      (A : (animatedAlgebraMaps k) _⦋0⦌),
      (∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j) ∧
        ihomEdge A = (toAnimated k).app _
          (algebraEdge (R := R) (S := E.semifreeTotal) E.incl).edge ∧
        Nonempty (hoObj A ≅ hoObj f) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, E, ⟨i⟩⟩ := exists_iso_cellModel hT f
  obtain ⟨p, q, hp, hq, h⟩ := exists_invertible_square_of_iso i.symm (Edge.mk' (ihomEdge f))
    ((algebraEdge (R := R) (S := E.semifreeTotal) E.incl).map (toAnimated k)) rfl
    (ihomEdge_mapModel _)
  have hmodel := IsSmooth.of_homMk_eq hp hq h
    (by rw [Edge.mk'_edge, ihomEdge_eq_yonedaEquiv_homOfVertex]; exact hf)
  obtain ⟨hflat, hsmooth⟩ := (isSmooth_toAnimated_iff _).1 hmodel
  have hmap := simplexMap_algebraEdge (R := R) (S := E.semifreeTotal) E.incl
  have hflat' : IsFlatMap E.incl := hmap ▸ hflat
  have hsmooth₀ : (homologyZeroMap E.incl).Smooth := hmap ▸ hsmooth
  have hsmooth' := (smooth_homologyZeroMap_iff E.incl).1 hsmooth₀
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (E.isSemifree_total R.2)
  exact ⟨R, E, GA, mapModel (Y := E.semifreeTotal) E.incl,
    (E.isFlatMap_and_smooth_iff_nullTests GA R.2 hsmooth'.finitePresentation).1 ⟨hflat', hsmooth'⟩,
    ihomEdge_mapModel _, ⟨i⟩⟩

/-- **Maps of arrows out of a smooth map.** -/
theorem liftsArrowMaps_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    (f : (animatedAlgebraMaps k) _⦋0⦌) (hf : IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    have := animatedAlgebras.quasicategory k
    LiftsArrowMaps (animatedAlgebras.piZero k) (hoObj f) := by
  have := animatedAlgebras.quasicategory k
  have := InfinityCat.innerFibration_of_quasicategory_nerve (D := CommAlgCat.{u} k)
    (animatedAlgebras.piZero k)
  obtain ⟨R, E, GA, A, hnull, hA, ⟨i⟩⟩ := exists_iso_algebraEdge_of_isSmooth hT f hf
  refine (liftsArrowMaps_of_liftsInitialHorn.{u + 1, u} A fun n hn => ?_).of_iso i
  rw [hA]
  exact InfinityCat.IsEquivalence.liftsInitialHorn_app.{u + 1, u} hT toAnimatedPiZeroIso
    (fun e => naturalOnEdges_toAnimatedPiZeroIso e)
    (CellExtension.liftsInitialHorn GA hnull hn)

end SatakeTheory.RankOne.DerivedGeometry.animatedAlgebras

end
