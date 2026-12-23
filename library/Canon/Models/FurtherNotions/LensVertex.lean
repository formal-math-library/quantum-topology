/-
A vertex of the three-sphere with three generators and the counts of its two lenses.
-/
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.BothLenses

/-!
# A vertex with two lenses

On the torus of the three-sphere two waves cross three times and bound two lenses, one of them over
the basepoint.  Between two crossings there is at most one class of discs, whose index and whose
multiplicity at the basepoint are those of the crossings.  For a generic path each lens has an odd
number of discs.

## Main results

* `FurtherNotions.LensVertex.exists_vertex`: the vertex, with its classes and counts.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open FurtherTheory FurtherTheory.TrefoilDiagram FloerTheory.GenusOneExample

noncomputable section

namespace FurtherNotions.LensVertex

/-- **A vertex with two lenses**: for every flavour and structure a vertex of the sphere with three
generators `x 0`, `x 1`, `x 2`, at most one class of discs between any two of them, of the indices
and multiplicities of the crossings, and one disc counted in each lens. -/
theorem exists_vertex (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) :
    ∃ (n : FloerVertex basedSphere f s) (x : Fin 3 → n.diagram.spinGenerators s),
      Function.Bijective x ∧
      (∀ i j, ∀ φ ψ : WhitneyClass (torus (range ∘ n.diagram.lower))
        (torus (range ∘ n.diagram.upper)) (x i).1.1 (x j).1.1, φ = ψ) ∧
      (∀ i j, ∀ φ : WhitneyClass (torus (range ∘ n.diagram.lower))
          (torus (range ∘ n.diagram.upper)) (x i).1.1 (x j).1.1,
        (∀ μ, IsMaslovIndex (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) φ μ ↔
          μ = ![0, 1, 0] i - ![0, 1, 0] j) ∧
        ∀ k, IsClassMultiplicity (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
          n.diagram.basepoint φ k ↔ k = ![1, 0, 0] j - ![1, 0, 0] i) ∧
      ∀ i j k, levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) n.diagram.basepoint n.path (x i).1.1 (x j).1.1 k =
          if i = 1 ∧ (j = 2 ∧ k = 0 ∨ j = 0 ∧ k = 1) then 1 else 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < analyticDiagram.genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data analyticDiagram hd
  have hz := mem_offCurves_of_mem_markedPoints (q := zPoint) (Or.inr (Or.inl rfl))
  let A' : AnalyticData (diagramAt zPoint hz) :=
    { marked := analyticDiagram.marked
      nearDiagonal := analyticDiagram.nearDiagonal
      metric := analyticDiagram.metric
      isData := analyticDiagram.exists_isNearlySymmetric.elim fun _ h => h.1
      meetsEveryRegion := analyticDiagram.meetsEveryRegion
      disjoint_closure := analyticDiagram.disjoint_closure
      w_mem := fun _ => show zPoint ∈ analyticData.marked from
        analyticData_marked.symm ▸ Or.inr (Or.inl rfl) }
  have hT : A.HoldsForGenericPath (GenericPaths.IsTransverse
      SymmetricProductSpace.mk (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper)) :=
    FurtherTheory.FloerCount.holdsForGenericPath_regularDiscs A hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A))
      fun J hreg =>
        isTransverse_of_smoothDiscs (FurtherTheory.FloerCount.hasSmoothDiscs A) hp hp' J hreg
  have hb : wPoint ∈ connectedComponentIn
      (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint :=
    mem_connectedComponentIn (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hP : analyticDiagram.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk analyticDiagram.nearDiagonal
          analyticDiagram.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ analyticDiagram.lower)
          (range ∘ analyticDiagram.upper) analyticDiagram.marked analyticDiagram.nearDiagonal
          analyticDiagram.metric (J r) :=
    ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨J.2.1, fun r hr => (J.2.2 r hr).1⟩⟩
  obtain ⟨J, ⟨⟨⟨hJ, hJU⟩, hJT⟩, -, hodd⟩, hodd'⟩ :=
    AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticBridge.holdsForGenericPath_and_data hd
        (AnalyticBridge.holdsForGenericPath_and_data hd
          (AnalyticBridge.holdsForGenericPath_and_data hd hP hT)
          (holdsForGenericPath_odd_lensClass hb A))
        (holdsForGenericPath_odd_pointedClass A'))
  let n : FloerVertex basedSphere f s :=
    { diagram := analyticDiagram
      path := J
      inclusion_basepoint := rfl
      isAdmissible := isAdmissibleFor f s
      mem_generic := ⟨hJ, ⟨_, isNeighbourhoodFor, hJU⟩, hJT⟩ }
  let g : Fin 3 → n.diagram.spinGenerators s := fun i =>
    ⟨generator i, (Set.ext_iff.1 (spinGenerators_eq_univ s) (generator i)).2 trivial⟩
  refine ⟨n, g, ⟨fun _ _ h => generator_bijective.1 (congrArg Subtype.val h), fun p =>
    (generator_bijective.2 p.1).imp fun _ hi => Subtype.ext hi⟩,
    fun i j φ ψ => (subsingleton_whitneyClass i j).elim φ ψ,
    fun i j φ => ⟨fun μ => isMaslovIndex_iff φ μ, fun k => multiplicity_wPoint_iff φ k⟩,
    fun i j k => ?_⟩
  split_ifs with h
  · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact levelCount_free hodd
    · exact levelCount_pointed hodd'
  · refine levelCount_eq_zero J ?_
    by_contra hne
    push Not at hne
    revert h hne
    fin_cases i <;> fin_cases j <;> simp [TrefoilDiagram.height] <;> omega

end FurtherNotions.LensVertex

end
