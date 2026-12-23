/-
Locally Euclidean spaces that are not manifolds.
-/
import Canon.Lemmas.Topology.DoubledPoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-!
# Locally Euclidean spaces that are not manifolds

Two spaces in which every point has a neighbourhood homeomorphic to the real line, but which fail
one of the two global conditions in the definition of a manifold.

* The line with two origins `DoubledPoint ℝ 0` is second countable, but not Hausdorff
  (`DoubledPoint.secondCountableTopology`, `not_t2Space_lineWithTwoOrigins`).
* A disjoint union `Σ _ : ι, T` of uncountably many copies of a nonempty space is not second
  countable (`not_secondCountableTopology_sigma`); for the real line it is Hausdorff.
-/

open Set Topology

/-- Every point of the real line lies in the domain of an open partial homeomorphism to `ℝ¹`. -/
theorem Real.exists_chart_euclideanSpace (x : ℝ) :
    ∃ ψ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin 1)), x ∈ ψ.source :=
  ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ x⟩

namespace DoubledPoint

variable {T : Type*} [TopologicalSpace T] {N : T}

/-- A second countable space with a doubled point is second countable: it is covered by two open
copies of the space. -/
theorem secondCountableTopology [T1Space T] [SecondCountableTopology T] :
    SecondCountableTopology (DoubledPoint T N) := by
  have : ∀ k : Bool, SecondCountableTopology ↑(range (copy N k)) := fun k =>
    (isOpenEmbedding_copy k).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun k : Bool => range (copy N k)) (fun k => (isOpenEmbedding_copy k).isOpen_range) ?_
  refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
  obtain ⟨k, x, rfl⟩ := exists_copy_eq p
  exact ⟨k, x, rfl⟩

end DoubledPoint

/-- The line with two origins is not Hausdorff. -/
theorem not_t2Space_lineWithTwoOrigins : ¬ T2Space (DoubledPoint ℝ 0) :=
  DoubledPoint.not_t2Space fun h => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h 0 rfl
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    exact (half_pos hε).ne' (hball hmem)

/-- Every point of the line with two origins lies in the domain of an open partial homeomorphism
to `ℝ¹`. -/
theorem exists_chart_lineWithTwoOrigins (p : DoubledPoint ℝ 0) :
    ∃ ψ : OpenPartialHomeomorph (DoubledPoint ℝ 0) (EuclideanSpace ℝ (Fin 1)), p ∈ ψ.source :=
  DoubledPoint.exists_chart Real.exists_chart_euclideanSpace p

section Sigma

variable {ι T E : Type*} [TopologicalSpace T] [TopologicalSpace E]

/-- A disjoint union of copies of a space has the same local charts as the space. -/
theorem Sigma.exists_chart (h : ∀ x : T, ∃ ψ : OpenPartialHomeomorph T E, x ∈ ψ.source)
    (p : Σ _ : ι, T) : ∃ ψ : OpenPartialHomeomorph (Σ _ : ι, T) E, p ∈ ψ.source := by
  obtain ⟨i, x⟩ := p
  obtain ⟨ψ, hψ⟩ := h x
  have : Nonempty T := ⟨x⟩
  have hi : IsOpenEmbedding (Sigma.mk (β := fun _ : ι => T) i) :=
    IsOpenEmbedding.sigmaMk (σ := fun _ : ι => T)
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans ψ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by simp, ?_⟩
  rw [mem_preimage, hi.toOpenPartialHomeomorph_left_inv]
  exact hψ

/-- A disjoint union of uncountably many copies of a nonempty space is not second countable. -/
theorem not_secondCountableTopology_sigma [Uncountable ι] [Nonempty T] :
    ¬ SecondCountableTopology (Σ _ : ι, T) := by
  intro h
  have hc : (univ : Set ι).Countable :=
    Set.PairwiseDisjoint.countable_of_isOpen
      (s := fun i : ι => range (Sigma.mk (β := fun _ : ι => T) i))
      (fun i _ j _ hij => by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        exact hij (congrArg Sigma.fst hy).symm)
      (fun i _ => isOpen_range_sigmaMk)
      (fun i _ => range_nonempty _)
  exact not_countable (α := ι) (countable_univ_iff.1 hc)

end Sigma
