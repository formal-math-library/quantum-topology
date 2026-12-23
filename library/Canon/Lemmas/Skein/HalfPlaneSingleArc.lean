/-
One arc of the half-plane is never a simple diagram, and stays one arc under deformation.
-/
import Canon.Skein.SimpleTangleDiagram
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# A single arc of the half-plane

The half-plane is convex and has one edge, so every arc of it can be moved into the edge along
straight lines: a connected set that meets the edge is not a simple tangle diagram.  A boundary
tangle with one component and with ends keeps these two properties under deformation.

## Main statements

* `Skein.not_isSimpleTangleDiagram_of_isPreconnected_halfPlane`.
* `Skein.isPreconnected_bandSystemSet_of_deformation`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- **A connected set that meets the edge of the half-plane is not a simple diagram.** -/
theorem not_isSimpleTangleDiagram_of_isPreconnected_halfPlane {C : Set (EuclideanHalfSpace 2)}
    (hC : IsPreconnected C) {x : EuclideanHalfSpace 2} (hx : x ∈ C)
    (hxb : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    ¬ IsSimpleTangleDiagram (𝓡∂ 2) C := by
  rintro ⟨n, m, c, γ, hc, hγ, hcd, hγd, hcγ, rfl⟩
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (hc i).2.1 hi hxb
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain ⟨hemb, hb, hnt⟩ := hγ j
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  let P : Fin n ⊕ Fin m → Set (EuclideanHalfSpace 2) := Sum.elim c fun k => range (γ k)
  have hPcl : ∀ o, IsClosed (P o) := by
    rintro (i | k)
    · obtain ⟨e, he, hec⟩ := (hc i).1
      have := (isCompact_range he.continuous).isClosed
      rw [hec] at this
      exact this
    · exact (isCompact_range (hγ k).1.continuous).isClosed
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    rintro (i | k) (i' | k') h
    · exact hcd fun e => h (congrArg Sum.inl e)
    · exact hcγ i k'
    · exact (hcγ i' k).symm
    · exact hγd fun e => h (congrArg Sum.inr e)
  have hsub : ((⋃ i, c i) ∪ ⋃ k, range (γ k)) ⊆ range (γ j) := by
    refine FinitePieces.subset_of_inter_nonempty hPcl hPd hC ?_ (i := Sum.inr j)
      ⟨x, Or.inr (mem_iUnion.2 ⟨j, hj⟩), hj⟩
    exact union_subset (iUnion_subset fun i => subset_iUnion P (Sum.inl i))
      (iUnion_subset fun k => subset_iUnion P (Sum.inr k))
  refine hnt ⟨fun p => HalfPlaneBand.pt ((1 - (p.1 : ℝ)) * (γ j p.2).1 0)
      ((1 - (p.1 : ℝ)) * (γ j p.2).1 1 +
        (p.1 : ℝ) * ((1 - (p.2 : ℝ)) * (γ j 0).1 1 + (p.2 : ℝ) * (γ j 1).1 1)),
    ?_, fun t => ?_, fun s => ⟨?_, ?_⟩, fun p hp => hsub hp, HalfPlaneBand.pt 0 0, fun t => ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    have := hemb.continuous
    simp only [Function.comp_def, HalfPlaneBand.pt_val]
    fun_prop
  · refine EuclideanHalfSpace.ext _ _ ?_
    ext i
    fin_cases i <;> simp [HalfPlaneBand.pt_val, (γ j t).2]
  · have h0 := (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hb 0).2 (Or.inl rfl))
    refine EuclideanHalfSpace.ext _ _ ?_
    ext i
    fin_cases i <;> simp [HalfPlaneBand.pt_val, h0]
    ring
  · have h1 := (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hb 1).2 (Or.inr rfl))
    refine EuclideanHalfSpace.ext _ _ ?_
    ext i
    fin_cases i <;> simp [HalfPlaneBand.pt_val, h1]
    ring
  · refine isPreconnected_boundary_halfPlane.subset_connectedComponentIn ?_ subset_rfl ?_
    · exact HalfPlaneBand.pt_mem_boundary_iff.2 (by norm_num)
    · exact HalfPlaneBand.pt_mem_boundary_iff.2 (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {n m : ℕ}

/-- **One component with ends stays one component with ends** in a family of boundary tangles
with the same numbers of bands. -/
theorem isPreconnected_bandSystemSet_of_deformation {c₀ c₁ : Fin n → ℝ × ℝ → S × ℝ}
    {a₀ a₁ : Fin m → ℝ × ℝ → S × ℝ} (h₀ : IsTangleParam I X c₀ a₀)
    (h₁ : IsTangleParam I X c₁ a₁) (hpre : IsPreconnected (bandSystemSet c₀ a₀)) (j : Fin m) :
    IsPreconnected (bandSystemSet c₁ a₁) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨by norm_num, by norm_num⟩
  have hall : ∀ y ∈ bandSystemSet c₀ a₀, y ∈ a₀ j '' bandRect := fun y hy =>
    h₀.mem_arc_of_joined (mem_image_of_mem _ h00) (Joined.of_isPreconnected hpre subset_rfl
      (Or.inr (mem_iUnion.2 ⟨j, _, h00, rfl⟩)) hy)
  have hn : IsEmpty (Fin n) := by
    refine ⟨fun i => ?_⟩
    have hi : c₀ i (0, 0) ∈ bandSet c₀ := by
      rw [bandSet_eq_iUnion]
      exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, by norm_num⟩, rfl⟩
    obtain ⟨p, hp, e⟩ := hall _ (Or.inl hi)
    exact disjoint_left.1 h₀.1.2.2.2.2.2 hi (mem_iUnion.2 ⟨j, p, hp, e⟩)
  have hm : ∀ k, k = j := fun k => by
    obtain ⟨p, hp, e⟩ := hall (a₀ k (0, 0)) (Or.inr (mem_iUnion.2 ⟨k, _, h00, rfl⟩))
    exact (h₀.1.2.2.2.1 j k p hp _ h00 e).1.symm
  have hB : bandSystemSet c₁ a₁ = strip a₁ j 0 1 := by
    refine subset_antisymm ?_ (strip_subset_bandSystemSet c₁ a₁ j le_rfl le_rfl)
    rintro y (hy | hy)
    · rw [bandSet_eq_iUnion] at hy
      obtain ⟨i, -⟩ := mem_iUnion.1 hy
      exact hn.elim i
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact hm k ▸ hk
  rw [hB]
  exact h₁.isPreconnected_strip j le_rfl le_rfl

end Skein
