import Canon.Lemmas.MainEquivalence.StackBundles.DualPairPoints
import Canon.Lemmas.MainEquivalence.StackBundles.ElementsCharts
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.LineQuadricCone
import Canon.Lemmas.MainEquivalence.StackBundles.QuadricPairs
import Canon.Lemmas.MainEquivalence.StackBundles.SmoothElements
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitDegree
import Canon.Lemmas.MainEquivalence.UnitCones.Proofs.ElementsFibres
import Canon.Lemmas.MainEquivalence.UnitCones.Proofs.ReachedCones

/-!
# Pullback of crystals to the dual pairs of a vector bundle

The dual pairs of a vector bundle of rank `r` have the cohomology of a sphere of dimension `2 r - 1`
over the base.  So the values of pullback of crystals have universal arrows to those of fibres of
endomorphisms of degree `2 r`.

## Main results

* `LanglandsStatement.StackBundle.isUnitCone_dualPairs`: the cone of the unit.
* `LanglandsStatement.StackBundle.hasIteratedFibres_dualPairs`: the universal arrows.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (unitObject)

namespace LanglandsStatement.StackBundle

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (hX : X.HasSmoothCharts)
  {r : ℕ} (V : StackBundle X r)

include hX

/-- **The cone of the unit along the dual pairs** of a vector bundle is a shift of the unit. -/
theorem isUnitCone_dualPairs :
    IsUnitCone (pullbackCrystals (elementsProj X V.dualPairs)) (unitObject X.deRham)
      ((unitObject X.deRham)⟦(1 - 2 * r : ℤ)⟧) := by
  induction r generalizing X with
  | zero => exact isUnitCone_of_isEmpty V.isEmpty_dualPairs
  | succ r ih =>
    let T := elementsPrestack X V.dualPairs
    let π := elementsProj X V.dualPairs
    have hV := V.hasSmoothElements_dualPairs
    obtain ⟨K, hK⟩ := exists_isUnitCone_elementsProj hV (unitObject X.deRham)
    -- over the dual pairs the dual pairs are a quadric of the kernel over the affine line
    have h := V.kernel.isUnitCone_lineQuadric (ih (hX.elementsPrestack hV) V.kernel)
    have := isEquivalence_pullback_of_surjective V.bijective_pairsQuadricMap_map
      V.exists_pairsQuadricMap_obj_eq
    have e : pullbackCrystals (elementsProj T (π.toFunctor ⋙ V.dualPairs)) ⋙
        pullbackCrystals V.pairsQuadricMap = pullbackCrystals ((elementsProj _
          V.kernel.lineQuadric).comp (elementsProj T (T.p ⋙ forget (CommAlgCat.{u} k)))) :=
      pullbackCrystals_comp rfl
    rw [← e, show (1 - 2 * r : ℤ) - 2 = 1 - 2 * (r + 1 : ℕ) by push_cast; ring] at h
    obtain ⟨i⟩ := (hK.elementsTransport hV π (Iso.refl _)).nonempty_iso
      ((IsUnitCone.comp_iff (pullbackCrystals V.pairsQuadricMap) fun _ =>
        ⟨Functor.map_injective _, Functor.map_surjective _⟩).1 h)
    obtain ⟨j⟩ := hK.nonempty_iso_of_reached π
      (fun x _ p => hV.exists_smooth (fun _ => V.nonempty_dualPairs) x p) i
        (eq_zero_of_hasSmoothCharts hX (by omega))
    exact hK.of_iso j

/-- **Pullback of crystals to the dual pairs of a vector bundle** has universal arrows from its
values to those of fibres of endomorphisms of degree twice the rank. -/
theorem hasIteratedFibres_dualPairs :
    HasIteratedFibres (pullbackCrystals (elementsProj X V.dualPairs)) [2 * (r : ℤ)] := by
  have h := hasIteratedFibres_elementsProj V.hasSmoothElements_dualPairs
    (V.isUnitCone_dualPairs hX)
  rwa [sub_sub_cancel] at h

end LanglandsStatement.StackBundle
