/-
The circles of a balanced diagram are essential in its surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.IsotopyHomotopic
import Canon.Lemmas.Sutured.FloerDataExists

/-!
# The circles of a balanced diagram are essential

If a circle of a balanced diagram were null-homotopic in the surface, it would bound a disc, and
a piece of the surface without the circles of its family inside that disc could not reach the
boundary of the surface.

## Main results

* `Sutured.BalancedDiagram.not_loopHomotopic_lower`,
  `Sutured.BalancedDiagram.not_loopHomotopic_upper`: no circle is null-homotopic.
-/

open scoped Manifold ContDiff
open Set Function

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- In a family of disjoint circles on the surface, off which every piece of the surface reaches
the boundary, no circle is null-homotopic. -/
theorem not_loopHomotopic_of_reaches {c : Fin D.size → Circle → D.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hreach : ∀ p ∉ Manifold3.circleSet c,
      (closure (D.inclusion '' connectedComponentIn (Manifold3.circleSet c)ᶜ p) ∩
        (𝓡∂ 3).boundary M).Nonempty)
    (i : Fin D.size) (x : D.Surface) :
    ¬ Surface.LoopHomotopic (FloerAnalysis.MOV.unitLoop (c i)) fun _ => x := by
  intro h
  obtain ⟨Δ, hΔ, hK, hdis, hcl⟩ := FloerAnalysis.MOV.exists_disc_of_loopHomotopic_const (hc i) h
  have hne : Δ.Nonempty := closure_nonempty_iff.1 ((range_nonempty (c i)).mono hcl)
  obtain ⟨p, hp, hpΔ⟩ := (FloerAnalysis.dense_compl_iUnion_range
    (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hc hd)).inter_open_nonempty Δ hΔ hne
  have hpc : p ∉ Manifold3.circleSet c := by simpa [Manifold3.circleSet] using hpΔ
  obtain ⟨q, hq, hqb⟩ := hreach p hpc
  have hoff : connectedComponentIn (Manifold3.circleSet c)ᶜ p ⊆ Δ := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hΔ
      hK.isClosed.isOpen_compl (disjoint_left.2 fun y hy hy' => hy' (Or.inl hy)) ?_
      ⟨p, mem_connectedComponentIn hpc, hp⟩
    intro y hy
    by_cases hyK : y ∈ Δ ∪ range (c i)
    · refine hyK.imp id fun hyr => absurd ?_ (connectedComponentIn_subset _ _ hy)
      obtain ⟨u, rfl⟩ := hyr
      simp [Manifold3.circleSet]
    · exact Or.inr hyK
  obtain ⟨y, -, rfl⟩ : q ∈ D.inclusion '' (Δ ∪ range (c i)) :=
    closure_minimal (image_mono (hoff.trans subset_union_left))
      (hK.image D.isEmbedding.continuous).isClosed hq
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (D.range_inclusion.subset (mem_range_self y)).1 hqb

/-- No lower circle of a balanced diagram is null-homotopic in the surface. -/
theorem not_loopHomotopic_lower (i : Fin D.size) (x : D.Surface) :
    ¬ Surface.LoopHomotopic (FloerAnalysis.MOV.unitLoop (D.lower i)) fun _ => x :=
  D.not_loopHomotopic_of_reaches D.lower_isSmoothEmbedding D.lower_pairwise_disjoint
    D.lower_reaches i x

/-- No upper circle of a balanced diagram is null-homotopic in the surface. -/
theorem not_loopHomotopic_upper (i : Fin D.size) (x : D.Surface) :
    ¬ Surface.LoopHomotopic (FloerAnalysis.MOV.unitLoop (D.upper i)) fun _ => x :=
  D.not_loopHomotopic_of_reaches D.upper_isSmoothEmbedding D.upper_pairwise_disjoint
    D.upper_reaches i x

end Sutured.BalancedDiagram
