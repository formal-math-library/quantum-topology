/-
The “to” homology of a torsion class does not depend on the data.
-/
import Canon.Lemmas.MonopoleFloer.Push.CheckComplexes
import Canon.Lemmas.MonopoleFloer.Reducible.HighDegrees

/-!
# The “to” homology of torsion classes

The “to” complexes of two data for one torsion class are equivalent in low degrees.  In high degrees
the action is bijective.  So the homology does not depend on the data, over any ring.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.nonempty_linearEquiv_of_hasFlatConnection`
-/

open scoped Manifold ContDiff Polynomial Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open LevelComplex (mapEntries)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  (h : D.IsOver o s f) (h' : D'.IsOver o s f') (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (hf' : HasFlatConnection D'.isLocalFrameOn D'.field)

include h h' hf hf'

/-- The “to” complexes of data of one torsion class have the same **homology** over every ring. -/
theorem nonempty_linearEquiv_of_hasFlatConnection
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation)
    (d : D.OrientationData) (d' : D'.OrientationData) {p : D.Slice} {p' : D'.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    (σ' : {σ // IsGenericSection D'.isLocalFrameOn D'.field D'.perturbation p' σ}) {R : Type*}
    [CommRing R] (φ : ℤ →+* R) : Nonempty
    (HeegaardFloer.polynomialHomology (mapEntries φ (D.checkAction d σ))
        (mapEntries φ (D.checkDifferential d)) ≃ₗ[R[X]]
      HeegaardFloer.polynomialHomology (mapEntries φ (D'.checkAction d' σ'))
        (mapEntries φ (D'.checkDifferential d'))) := by
  obtain ⟨c, hc⟩ := exists_isEquivalenceBelow_checkComplex h h' hf hf' φ
  obtain ⟨deg, hdeg, -, hN⟩ := hc D.isTame ha d σ
  obtain ⟨deg', hdeg', -, N₀, hN⟩ := hN D'.isTame ha' d' σ'
  obtain ⟨M, hM⟩ := exists_bijOn hf ha d σ hdeg
  obtain ⟨M', hM'⟩ := exists_bijOn hf' ha' d' σ' hdeg'
  let L := max M (M' + c)
  obtain ⟨_, h1⟩ := hN (max (L + 5) N₀) (le_max_right _ _)
  refine h1.nonempty_polynomialHomology_equiv
    ((isGradedComplex_of_hasFlatConnection hf ha d σ hdeg).map φ)
    (((isGradedComplex_of_hasFlatConnection hf' ha' d' σ' hdeg').add_const c).map φ)
    (M := L) (le_max_left _ _)
    (fun n hn => bijOn_mapEntries φ (hM n ((le_max_left _ _).trans hn))) fun n hn => ?_
  have h4 := bijOn_mapEntries φ (hM' (n - c) (by omega))
  have h5 (m : ℤ) : {x : D'.CheckClass | deg' x + c = m} =
      {x : D'.CheckClass | deg' x = m - c} := by
    ext x
    simp only [mem_ofPred_eq]
    omega
  rwa [h5, h5, add_sub_right_comm]

end FurtherProofs.MonopoleKnot.SliceDatum
