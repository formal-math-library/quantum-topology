/-
Removing points from a compact surface destroys compactness.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Connected.Clopen

/-!
# Punctures and compactness

In a Hausdorff space without isolated points, what is left after removing finitely many open
discs and a non-empty finite set of further points off the closed discs is not compact.  This is
the reason why a surface with punctures is never compact.  The unit sphere of `ℝ³` has no isolated
points.

The statements are about general topological spaces and about the unit sphere; they use no
definition of this library.
-/

open Set Metric

namespace Surface

variable {M : Type*} [TopologicalSpace M]

/-- In a `T₁` space without isolated points, a finite open set is empty. -/
theorem eq_empty_of_isOpen_of_finite [T1Space M] (hM : ∀ x : M, ¬ IsOpen ({x} : Set M))
    {P : Set M} (hP : P.Finite) (hopen : IsOpen P) : P = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  refine hM x ?_
  have h : ({x} : Set M) = P ∩ (P \ {x})ᶜ := by
    ext y
    simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_sdiff, not_and, not_not]
    constructor
    · rintro rfl
      exact ⟨hx, fun _ => rfl⟩
    · rintro ⟨hy, h⟩
      exact h hy
  rw [h]
  exact hopen.inter (hP.subset sdiff_subset).isClosed.isOpen_compl

/-- In a Hausdorff space without isolated points, remove the images of the open unit disc under
finitely many continuous maps of the plane, and a non-empty finite set of points which lie off the
images of the closed unit disc.  What is left is not compact. -/
theorem not_isCompact_compl_discs_union [T2Space M] (hM : ∀ x : M, ¬ IsOpen ({x} : Set M))
    {n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (hD : ∀ j, Continuous (D j)) {P : Set M}
    (hP : P.Finite) (hne : P.Nonempty) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) :
    ¬ IsCompact ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ := by
  intro hK
  have hU : IsOpen ((⋃ j, D j '' ball 0 1) ∪ P) := by
    have h := hK.isClosed.isOpen_compl
    rwa [compl_compl] at h
  have hC : IsClosed (⋃ j, D j '' closedBall 0 1) :=
    isClosed_iUnion_of_finite fun j => ((isCompact_closedBall 0 1).image (hD j)).isClosed
  have hPeq : P = ((⋃ j, D j '' ball 0 1) ∪ P) ∩ (⋃ j, D j '' closedBall 0 1)ᶜ := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_iUnion, mem_compl_iff, not_exists]
    constructor
    · intro hx
      exact ⟨Or.inr hx, fun j hj => (disjoint_left.1 (hDP j) hj) hx⟩
    · rintro ⟨⟨j, hj⟩ | hx, h⟩
      · exact absurd (image_mono ball_subset_closedBall hj) (h j)
      · exact hx
  have hPopen : IsOpen P := by
    rw [hPeq]
    exact hU.inter hC.isOpen_compl
  exact hne.ne_empty (eq_empty_of_isOpen_of_finite hM hP hPopen)

/-- The unit sphere of `ℝ³` has no isolated points. -/
theorem not_isOpen_singleton_sphere (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsOpen ({x} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  intro h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  have hclopen : IsClopen ({x} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨isClosed_singleton, h⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact singleton_ne_empty x h0
  · have hneg : (-x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
        ({x} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := h1 ▸ mem_univ _
    have hx : (-x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = x := hneg
    have hval : -(x : EuclideanSpace ℝ (Fin 3)) = x := congrArg Subtype.val hx
    have hzero : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← hval]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have hnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- Having no isolated points is invariant under homeomorphism. -/
theorem not_isOpen_singleton_of_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (hM : ∀ x : M, ¬ IsOpen ({x} : Set M)) (y : N) : ¬ IsOpen ({y} : Set N) := by
  intro h
  refine hM (e.symm y) ?_
  have : ({e.symm y} : Set M) = e ⁻¹' {y} := by
    ext x
    simp [Homeomorph.eq_symm_apply]
  rw [this]
  exact h.preimage e.continuous

end Surface
