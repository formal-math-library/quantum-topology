/-
The model knot of the infection is a slice knot.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Knot.MontesinosShift
import Canon.Lemmas.Knot.PretzelRibbon.Main
import Canon.Lemmas.TopologicalFour.InfiniteRank.Model.BraidModule

/-!
# The model knot `8₂₀` is slice

The closure diagram of the word of `8₂₀` is, after renaming crossings and turning their ends, the
diagram of the pretzel knot `P(3, 2, -3)`, which is ribbon as two of its parameters are opposite.

## Main results

* `FarTopology.Rank.exists_isClosedBraidFrom_isSlice`: a slice knot that is the closed braid.
-/

open scoped Manifold
open Metric

noncomputable section

namespace FarTopology.Rank

open Knot Diagram TopologicalFour.InfiniteRank.Model

/-- The permutation of the word has a single cycle. -/
theorem existsUnique_sameCycle_braidWord :
    ∀ k : Fin 3, ∃! _c : Fin 1, (Braid.strandPerm braidWord).SameCycle 0 k := by
  intro k
  refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
  show (Braid.strandPerm braidWord).SameCycle 0 k
  have h : ∀ k : Fin 3, ∃ m : Fin 3, ((Braid.strandPerm braidWord) ^ (m : ℕ)) 0 = k := by decide
  obtain ⟨m, hm⟩ := h k
  exact ⟨(m : ℤ), by simpa using hm⟩

/-- The closure diagram of the word of the model knot is that of the pretzel knot `P(3, 2, -3)`. -/
theorem closureDiagram_braidWord_iso :
    (Braid.closureDiagram braidWord).Iso (pretzel [3, 2, -3]) := by
  let e : (Braid.closureDiagram braidWord).Crossing ≃ (pretzel [3, 2, -3]).Crossing :=
    show Fin 8 ≃ Fin 8 from
      ⟨![2, 1, 0, 3, 5, 6, 7, 4], ![2, 1, 0, 3, 7, 4, 5, 6], by decide, by decide⟩
  exact ⟨by decide, e, (![2, 2, 2, 3, 0, 0, 0, 1] : Fin 8 → ZMod 4), by decide, by decide⟩

/-- **The model knot is slice.** The closed braid of the word of `8₂₀` has, in the sphere, a slice
knot as its image. -/
theorem exists_isClosedBraidFrom_isSlice :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraidFrom braidWord (fun _ => 0) L ∧ IsSlice L.toSphere := by
  set L := Braid.ClosedBraid.closedBraid braidWord (fun _ : Fin 1 => (0 : Fin 3))
    existsUnique_sameCycle_braidWord
  have hL : Braid.IsClosedBraidFrom braidWord (fun _ => 0) L :=
    Braid.ClosedBraid.isClosedBraidFrom_closedBraid _ _ _
  have hd : (Braid.closureDiagram braidWord).IsDiagramOf (Braid.closureOrientation braidWord) L :=
    Braid.IsClosedBraid.isDiagramOf ⟨_, hL⟩
  obtain ⟨o, ho⟩ :=
    (PD.IsDiagramOfSphere.exists_of_iso (K := L.toSphere) ⟨L, Link.IsotopicB.refl _, hd⟩
      closureDiagram_braidWord_iso)
  exact ⟨L, hL, isSlice_of_ribbon
    (isRibbonKnot_of_isPretzel_neg (p := 3) (r := 2) ⟨1, rfl⟩ (by decide) ⟨o, ho⟩)⟩

end FarTopology.Rank
