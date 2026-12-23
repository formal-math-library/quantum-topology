/-
The plus homology of a generic diagram over the integers is the homology of the monopoles.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Proofs.Groups
import Canon.Lemmas.MonopoleFloer.CheckCongr
import Canon.Lemmas.MonopoleFloer.Levels.ModTwo
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlusHomology

/-!
# The homology of a generic diagram over the integers

If the plugs over a generic Heegaard diagram show the numbers of its discs with their signs, then
its plus homology is the “to” homology of the monopoles.

## Main result

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.isCheckHomology`
-/

open FloerAnalysis HeegaardFloer Filter Manifold MonopoleFloer Topology
open scoped ContDiff Manifold Polynomial

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o}

/-- **The plus homology of a generic diagram** is the “to” homology, if its plugs show the signs of
the discs. -/
theorem IsGenericDiagram.isCheckHomology (hE : IsGenericDiagram E) {or : E.Orientations}
    (h : HasPlugCounts or s ℤ) :
    IsCheckHomology o s (E.integralHomology or (complexStructurePath E.SymProduct) .plus
      (E.spinGenerators s)) := by
  have hfin := AnalyticBridge.finite_generator E
  obtain ⟨V, hV⟩ := (exists_isCheckHomology_isHatCohomology o s).1
  obtain ⟨N, K₀, D, θ, a, A, ⟨e⟩, hD, -, hA, ha, hlim, hc, h⟩ := hE.exists_isLogSequence h hV
  simp only [Int.cast_id, LevelComplex.map_castRingHom] at h
  obtain ⟨f⟩ := hD.nonempty_levelHomology_equiv hA ha hlim
    (fun k : ℕ => ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun x y n hn => if_pos hn) hc h
  exact hV.congr (f.trans e).symm

end SeibergWitten.HeegaardPlug
