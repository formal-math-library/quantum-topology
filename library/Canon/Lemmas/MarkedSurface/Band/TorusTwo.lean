/-
The second bangle, the two band diagrams of two strands and the second bracelet of the loop
`Circle × {1}` of the torus, as curve diagrams.
-/
import Canon.MarkedSurface.LoopBand
import Canon.Lemmas.MarkedSurface.Band.Torus
import Canon.Lemmas.MarkedSurface.Bracelet.Diagram
import Canon.Lemmas.MarkedSurface.Bracelet.Torus
import Canon.Lemmas.MarkedSurface.StateSum.ValueBasic

/-!
# The torus loop with two strands

On the torus `Circle × Circle` without marked points let `L` be the loop `Circle × {1}`.  The
two parallel loops `torusDoubleParallel` are a second bangle of `L`, and also the band diagram
of the identity of two strands in the annulus `|y| ≤ 3`; the loop `torusDouble` that runs twice
around is the band diagram of the transposition; and the curve with the standard profile of
period `2` is a second bracelet of `L`.  All of them are curve diagrams.

## Main results

* `MarkedSurface.torusDouble_isCurveDiagram`: the loop that runs twice around is a curve
  diagram.
* `MarkedSurface.isBangle_two_torusDoubleParallel`: the two parallel loops are a second bangle.
* `MarkedSurface.exists_torus_two`: the bangle, the band diagrams and the bracelet together.
-/

open Set
open scoped Real

namespace MarkedSurface

/-- The loop that runs twice around the torus is a curve diagram of the torus without marked
points: a closed set that is a line near each of its points other than `(1, 1)`, where its two
branches cross. -/
theorem torusDouble_isCurveDiagram :
    IsCurveDiagram (∅ : Set (Circle × Circle)) torusDouble := by
  have hc : Continuous fun a => -cutAngle a := continuous_cutAngle.neg
  have hcr : IsCrossing (∅ : Set (Circle × Circle)) torusDouble (1, 1) :=
    isResolution_torusDouble.isCrossing_center
  refine ⟨?_, fun p hp _ => ?_, fun p _ hp => absurd hp (notMem_empty p), by simp⟩
  · rw [torusDouble_eq]
    exact ((isClosed_torusGraph continuous_cutAngle).union (isClosed_torusGraph hc)).isCompact
  · by_cases h : p = (1, 1)
    · exact Or.inr (h ▸ hcr.2.2)
    · refine Or.inl ?_
      rw [torusDouble_eq] at hp ⊢
      have hnot : ¬ (p ∈ torusGraph cutAngle ∧ p ∈ torusGraph fun a => -cutAngle a) := by
        intro h'
        have h1 : p ∈ torusGraph cutAngle ∩ torusGraph fun a => -cutAngle a := h'
        rw [torusGraph_cutAngle_inter] at h1
        exact h h1
      rcases hp with hp | hp
      · refine (planarAt_torusGraph continuous_cutAngle hp).of_inter_eq
          (isClosed_torusGraph hc).isOpen_compl (fun h' => hnot ⟨hp, h'⟩) ?_
        ext q
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
      · refine (planarAt_torusGraph hc hp).of_inter_eq
          (isClosed_torusGraph continuous_cutAngle).isOpen_compl (fun h' => hnot ⟨h', hp⟩) ?_
        ext q
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto

/-- The two parallel loops `|y| = max (min |x| 2) 1` of the torus form a second bangle of the
loop `Circle × {1}`: they are the graphs of two functions, disjoint, and each graph is ambient
isotopic to the loop. -/
theorem isBangle_two_torusDoubleParallel :
    IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      torusDoubleParallel := by
  have hG : Continuous clampAngle := continuous_clampAngle
  have h1 : AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      (torusGraph clampAngle) := by
    have h := ambientIsotopic_torusGraph (c := fun _ => 0) continuous_const hG
    rwa [torusGraph_zero] at h
  have h2 : AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      (torusGraph fun a => -clampAngle a) := by
    have h := ambientIsotopic_torusGraph (c := fun _ => 0) continuous_const hG.neg
    rwa [torusGraph_zero] at h
  refine ⟨simple_torus_loop, two_pos,
    ![torusGraph clampAngle, torusGraph fun a => -clampAngle a], ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨h1, h2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_torusGraph_clampAngle
    · exact disjoint_torusGraph_clampAngle.symm
    · exact absurd rfl hij
  · rw [torusDoubleParallel_eq]
    ext q
    simp [Fin.exists_fin_two]

/-- **The torus loop with two strands.**  On the torus without marked points there are curve
diagrams `K`, the two parallel loops, `T`, the loop that runs twice around, and `B`, the curve
with the standard profile of period `2`, such that `K` is a second bangle of the loop
`Circle × {1}`, the diagrams `K` and `T` are the band diagrams of the identity and of the
transposition of two strands in the annulus `|y| ≤ 3`, and `B` is a second bracelet. -/
theorem exists_torus_two :
    ∃ (K T B : Diagram (∅ : Set (Circle × Circle)))
      (D : Equiv.Perm (Fin 2) → Diagram (∅ : Set (Circle × Circle))),
      (K : Set (Circle × Circle)) = torusDoubleParallel ∧
      (T : Set (Circle × Circle)) = torusDouble ∧
      (B : Set (Circle × Circle)) =
        range (fun t : ℝ => (Circle.exp (2 * π * t), Circle.exp (braceletProfile 2 t))) ∧
      D 1 = K ∧ D (Equiv.swap 0 1) = T ∧
      IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2 K ∧
      (∀ σ, IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
        torusWideAnnulus 2 ![(-2 / 3 : ℝ), 2 / 3] σ (D σ)) ∧
      IsBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2 B := by
  have hσ : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  have hpi := Real.pi_gt_three
  have hprof : IsBraceletProfile 2 (braceletProfile 2) :=
    ⟨contDiff_braceletProfile two_pos, periodic_braceletProfile two_pos,
      braceletProfile_mem_Ioo two_pos, fun _ ht => deriv_braceletProfile_pos two_pos ht,
      fun _ ht => deriv_braceletProfile_neg two_pos ht⟩
  have hB : IsCurveDiagram (∅ : Set (Circle × Circle))
      (range fun t : ℝ => torusAnnulus (Circle.exp (2 * π * t), braceletProfile 2 t)) :=
    isCurveDiagram_range_annulus isEmbedding_torusAnnulus isOpen_image_torusAnnulus
      (disjoint_empty _) two_pos (hprof.1.of_le (mod_cast le_top)) hprof.2.1 hprof.2.2.1
      hprof.2.2.2.1 hprof.2.2.2.2
  refine ⟨⟨_, isCurveDiagram_torusDoubleParallel⟩, ⟨_, torusDouble_isCurveDiagram⟩, ⟨_, hB⟩,
    fun σ => if σ = 1 then ⟨_, isCurveDiagram_torusDoubleParallel⟩
      else ⟨_, torusDouble_isCurveDiagram⟩,
    rfl, rfl, rfl, if_pos rfl, if_neg hne, isBangle_two_torusDoubleParallel, fun σ => ?_,
    two_pos, torusAnnulus, braceletProfile 2, ⟨isEmbedding_torusAnnulus,
      isOpen_image_torusAnnulus, disjoint_empty _, image_torusAnnulus_core⟩, hprof, rfl⟩
  rcases hσ σ with rfl | rfl
  · simp only [if_true]
    exact ⟨isAnnularNeighbourhood_torusWideAnnulus, two_pos, by linarith,
      strictMono_torusHeights.1, strictMono_torusHeights.2, isCurveDiagram_torusDoubleParallel,
      exists_arcs_torusDoubleParallel⟩
  · simp only [if_neg hne]
    exact ⟨isAnnularNeighbourhood_torusWideAnnulus, two_pos, by linarith,
      strictMono_torusHeights.1, strictMono_torusHeights.2, torusDouble_isCurveDiagram,
      exists_arcs_torusDouble⟩

end MarkedSurface
