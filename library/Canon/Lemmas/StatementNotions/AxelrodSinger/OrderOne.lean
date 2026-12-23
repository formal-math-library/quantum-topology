/-
The graphs of order one with an edge from a vertex to itself.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Canon.Lemmas.FurtherNotions.SelfLoops.BracketContraction
import Canon.Lemmas.FurtherNotions.SelfLoops.LooplessSum
import Canon.Lemmas.StatementNotions.AxelrodSinger.Dumbbell
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphIntegrals
import Canon.Lemmas.StatementNotions.AxelrodSinger.TwoVertices

/-!
# The contribution of order one

Of the trivalent graphs with two vertices only the dumbbell has an edge from a vertex to itself.  So
the contribution of order one is that of the graphs without such an edge minus an eighth of the
integral of the dumbbell, which is minus the integral of a product of forms on the manifold.

* `StatementNotions.AxelrodSinger.loopContribution_sub_looplessContribution`.
-/

open Module Jacobi Jacobi.Diagram Gauge Gauge.AxelrodSinger Filter FurtherNotions.SelfLoops
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The contribution of order one is that of the graphs without an edge from a vertex to itself minus
an eighth of the integral of the dumbbell. -/
theorem exists_loopContribution_eq_sub {a r : ℝ} (ha : IsLoopContribution Θ g o B 1 a)
    (hr : IsLooplessContribution Θ g o B 1 r) :
    ∃ L d, IsPropagatorKernel Θ g o B L ∧ Gauge.HasDiagonalValue Θ L ∧
      IsGraphIntegral I o dumbbell B L d ∧ a = r - d / 8 := by
  classical
  obtain ⟨-, -, ⟨L, hL, hs⟩, hall⟩ := ha
  obtain ⟨J, hJ, rfl⟩ := hall L hL hs
  obtain ⟨J', hJ', rfl⟩ := hr.2.2 L hL
  refine ⟨L, J dumbbell, hL, hs, hJ _ (connected_two _), ?_⟩
  have hfin : Finite (Diagram (Fin 2) Empty) := Vacuum.finite_diagram 2
  have hval : ∀ D : Diagram (Fin 2) Empty,
      J D - (if D.HasNoLoop then J' D else 0) =
        if ∀ h, (D.slotPair h).1 ≠ h.1 then 0 else J dumbbell := by
    intro D
    by_cases hD : D.HasNoLoop
    · rw [if_pos hD, if_pos ((Vacuum.isLoopFree_iff D).1 hD),
        isGraphIntegral_unique (hJ D (connected_two D)) (hJ' D (connected_two D) hD), sub_self]
    · have hD' : ¬ ∀ h, (D.slotPair h).1 ≠ h.1 := fun h => hD ((Vacuum.isLoopFree_iff D).2 h)
      obtain ⟨σ, hσ⟩ := selfLoop_pairings_two.1 D.slotPair ((slotsEquiv 2) D).2 hD'
      rw [if_neg hD, if_neg hD', sub_zero]
      exact isGraphIntegral_unique (hJ D (connected_two D)) (isGraphIntegral_rename
        (hJ _ (connected_two _)) hL.1.1.eq hL.1.2.2 hs.antisymm σ hσ)
  have h1 : ∑ᶠ D ∈ {D : Diagram (Fin (2 * 1)) Empty | D.Connected}, J D = ∑ᶠ D, J D := by
    rw [show {D : Diagram (Fin (2 * 1)) Empty | D.Connected} = Set.univ from
      Set.eq_univ_of_forall connected_two, finsum_mem_univ]
  have h2 : ∑ᶠ D ∈ {D : Diagram (Fin (2 * 1)) Empty | D.Connected ∧ D.HasNoLoop}, J' D =
      ∑ᶠ D : Diagram (Fin 2) Empty, if D.HasNoLoop then J' D else 0 := by
    refine finsum_congr fun D => ?_
    by_cases hD : D.HasNoLoop <;> simp [connected_two D, hD]
  have h3 : ∑ᶠ D : Diagram (Fin 2) Empty, (if ∀ h, (D.slotPair h).1 ≠ h.1 then 0 else J dumbbell) =
      9 * J dumbbell := by
    refine (finsum_comp_equiv (slotsEquiv 2)
      (f := fun f => if ∀ h, (f.1 h).1 ≠ h.1 then 0 else J dumbbell)).trans ?_
    rw [finsum_eq_sum_of_fintype]
    refine (Finset.sum_subtype (Finset.univ.filter fun f : Equiv.Perm (Fin 2 × Fin 3) =>
      ∀ h, f (f h) = h ∧ f h ≠ h) (by simp)
      fun f => if ∀ h, (f h).1 ≠ h.1 then 0 else J dumbbell).symm.trans ?_
    rw [Finset.sum_ite, Finset.filter_filter, Finset.filter_filter, Finset.sum_const_zero, zero_add,
      Finset.sum_const, selfLoop_pairings_two.2]
    simp
  have h4 := finsum_sub_distrib (f := J) (g := fun D => if D.HasNoLoop then J' D else 0)
    (Set.toFinite _) (Set.toFinite _)
  rw [finsum_congr hval, h3] at h4
  rw [h1, h2, show namingCount 1 = 72 by decide]
  push_cast
  linear_combination h4 / 72

/-- **The difference of the contribution of order one of all connected graphs and of the graphs
without an edge from a vertex to itself** is an eighth of the integral of `B (η ∧ j)`, for the
contraction `j` of an edge from a vertex to itself and any form `η` of derivative `j`. -/
theorem loopContribution_sub_looplessContribution {a r : ℝ} (ha : IsLoopContribution Θ g o B 1 a)
    (hr : IsLooplessContribution Θ g o B 1 r) (hL : IsPropagatorKernel Θ g o B L)
    {J : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] ℝ)}
    (hJ : IsBracketContraction Θ B L J)
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E}
    {j : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) (hj : IsTwistedDeriv Θ η j)
    (hjJ : ∀ p v w ξ, B (j p ![v, w]) ξ = J p ![v, w] ξ) :
    a - r = Manifold.integral (𝓡 3) o (adjointPairing B η j :
      (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) / 8 := by
  obtain ⟨L', d, hL', hs, hd, h⟩ := exists_loopContribution_eq_sub ha hr
  have hne : ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q := fun p q =>
    eq_of_isPropagatorKernel (fun _ _ hψ => (existsUnique_isTwistedLaplacian
      ⟨LinearMap.BilinForm.isSymm_iff.2 hL.1.1, hL.1.2⟩ ha.2.1 hψ).exists) hL hL'
  have hJ' := (isBracketContraction_iff hs).1 (isBracketContraction_congr hJ hne)
  rw [h, isGraphIntegral_dumbbell slotPair_dumbbell hL' ha.2.1 hd hη hj fun b hb p a v w =>
    (hjJ p v w (b a)).trans (hJ' b hb p a v w), neg_div, sub_neg_eq_add, add_sub_cancel_left]

end StatementNotions.AxelrodSinger

end
