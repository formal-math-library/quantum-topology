/-
The isomorphism between plus Heegaard Floer homology and monopole Floer homology: proof.
-/
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Transfer
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CanonicalExists
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.Unique
import Canon.Lemmas.MonopoleFloer.Unique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.IntegralHomology
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SignedPlugs
import Canon.MonopoleFloer.HeegaardFloer.Statements

/-!
# Heegaard Floer homology and monopole Floer homology: proof

Both groups are determined by the manifold, so it is enough to compare them for one diagram.

## Main statement

* `MonopoleFloer.exists_linearEquiv_isPlusHomology_isCheckHomology_proved`
-/

open FloerAnalysis
open scoped Manifold ContDiff Polynomial

namespace MonopoleFloer

/-- **The theorem of Kutluhan, Lee and Taubes**, proved.

Route: the published proof (*HF = HM*, parts I to V) joins a handle to the manifold for each pair of
critical points of a Heegaard diagram. It finds the embedded contact homology of the sum from the
discs of the diagram, compares it with the monopoles for large multiples of a form on the sum, and
leads back to the manifold by a formula for connected sums (part I, Theorems 2.4, 3.4 and 4.1). It
takes for granted that the monopole groups exist
(`MonopoleFloer.exists_isCheckHomology_isHatCohomology`), that neither group depends on its data
(`MonopoleFloer.nonempty_linearEquiv_of_isCheckHomology`,
`HeegaardFloer.nonempty_linearEquiv_of_isPlusHomology`), and that there is a strongly admissible
diagram; here it has canonical signs, too
(`FloerTheory.TwistedInfinity.exists_isCanonicalOrientation_isCheckHomology`).

Departures: no handle is joined, and neither embedded contact homology nor a formula for sums is
used. The manifold is a three-sphere with the diagram in the place of a box in the flow of an
ellipsoid, which gives exact forms on it (`SeibergWitten.HeegaardPlug.exists_plugSequence`). For
large multiples of such a form one monopole belongs to each generator of the diagram and each number
of turns of a short orbit (`SeibergWitten.HeegaardPlug.exists_holds_exists_monopole`). The rigid
trajectories follow the rigid discs (`SeibergWitten.HeegaardPlug.exists_holds_exists_curveLine`) and
have their signs (`SeibergWitten.HeegaardPlug.IsGenericDiagram.hasPlugCounts_int`). So the complex
of the monopoles contains the plus complex up to a level, and longer and longer ellipsoids give all
of it (`SeibergWitten.HeegaardPlug.IsGenericDiagram.isCheckHomology`). Of the three flavours only
this one is compared, without gradings. The perturbations of the monopole equations are exact, not
balanced as in the published proof; that is the same if the first Chern class is torsion. -/
theorem exists_linearEquiv_isPlusHomology_isCheckHomology_proved
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    (∃ A : ModuleCat.{0} ℤ[X], HeegaardFloer.IsPlusHomology o s A) ∧
      (∃ B : ModuleCat.{0} ℤ[X], IsCheckHomology o s B) ∧
      ∀ A B : ModuleCat.{0} ℤ[X], HeegaardFloer.IsPlusHomology o s A → IsCheckHomology o s B →
        Nonempty (A ≃ₗ[ℤ[X]] B) := by
  obtain ⟨D, or, -, -, hD, h⟩ :=
    FloerTheory.TwistedInfinity.exists_isCanonicalOrientation_isCheckHomology
      (fun hE he _ hor _ => hE.isCheckHomology (hE.hasPlugCounts_int hor he)) o s
  obtain ⟨J, hJ⟩ := FlavourLevels.exists_path D h
  have hV : HeegaardFloer.IsPlusHomology o s (D.integralHomology or J .plus (D.spinGenerators s)) :=
    ⟨D, or, hD, FloerTheory.CorrectionTermTests.holdsForGenericPath_mono h
      fun K hK => nonempty_linearEquiv_of_isCheckHomology hK hJ⟩
  refine ⟨⟨_, hV⟩, ⟨_, hJ⟩, fun A B hA hB => ?_⟩
  obtain ⟨f⟩ := HeegaardFloer.nonempty_linearEquiv_of_isPlusHomology hA hV
  obtain ⟨g⟩ := nonempty_linearEquiv_of_isCheckHomology hJ hB
  exact ⟨f.trans g⟩

end MonopoleFloer
