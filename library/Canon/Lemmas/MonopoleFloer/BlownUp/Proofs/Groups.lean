/-
The monopole Floer groups of all spin-c structures exist.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SmoothMember
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The monopole Floer groups exist

A closed connected oriented three-manifold has data for the monopole Floer groups of each spin-c
structure, torsion or not.

## Main results

* `MonopoleFloer.exists_isCheckHomology_isHatCohomology`: the groups exist.
-/

open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Polynomial

noncomputable section

namespace MonopoleFloer

/-- **The groups exist** for every spin-c structure. -/
theorem exists_isCheckHomology_isHatCohomology {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    (∃ V : ModuleCat.{0} ℤ[X], IsCheckHomology o s V) ∧
      ∃ W : ModuleCat.{0} ℤ, IsHatCohomology o s W := by
  borelize Y
  obtain ⟨e⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨u, hu, hus, hs⟩ := exists_contMDiff_mk_eq e.isFrame s
  obtain ⟨q, hq, hq'⟩ := exists_isAdmissiblePerturbation (he := e.isFrame) hus hu.2.1
  have h : IsFloerDatum o s e.isFrame u q := ⟨e.positive, ⟨hu, hs⟩, hus, hq, hq'⟩
  obtain ⟨d⟩ := nonempty_orientationData hus hu.2.1 hq hq'.1
  obtain ⟨σ, hσ⟩ := exists_isGenericSection hus hu.2.1 hq hq' (Classical.arbitrary Y)
  exact ⟨⟨_, inferInstance, _, e.isFrame, u, q, h, d, _, ⟨σ, hσ⟩, ⟨LinearEquiv.refl _ _⟩⟩,
    _, inferInstance, _, e.isFrame, u, q, h, d, ⟨LinearEquiv.refl _ _⟩⟩

end MonopoleFloer
