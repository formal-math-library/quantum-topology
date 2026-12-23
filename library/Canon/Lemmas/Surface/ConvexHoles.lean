/-
The complement of convex holes in a disc chart of the standard surface.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Convex holes in a disc chart

This file contains one lemma.

* `Surface.isOfType_compl_convex_holes`: in a system of disc charts of the standard surface,
  replacing the first open disc by finitely many open convex subsets of the closed unit disc of
  its chart, with pairwise disjoint closures, gives a surface of the same genus with one boundary
  circle for each convex hole; its non-planar points are the other boundary circles and the
  frontiers of the holes.  (A bounded open convex set is the image of the open unit disc under a
  homeomorphism of the plane: `exists_homeomorph_image_eq`, the gauge rescaling.)
-/

open Set Metric Topology

namespace Surface

/-- A non-empty open convex subset of the plane with closure in the closed unit disc is the image
of the open unit disc under a homeomorphism of the plane that carries the closed unit disc onto
its closure and the unit circle onto its frontier. -/
private theorem exists_homeomorph_image_ball_eq {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hUn : U.Nonempty) (hUs : closure U ⊆ closedBall 0 1) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ψ '' ball 0 1 = U ∧ ψ '' closedBall 0 1 = closure U ∧ ψ '' sphere 0 1 = frontier U := by
  obtain ⟨h, h1, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hUc
    (by rwa [hUo.interior_eq]) ((isBounded_closedBall.subset hUs).subset subset_closure)
  rw [hUo.interior_eq] at h1
  refine ⟨h.symm, ?_, ?_, ?_⟩
  · rw [← h1]
    exact h.toEquiv.symm_image_image U
  · rw [← h2]
    exact h.toEquiv.symm_image_image (closure U)
  · rw [← h3]
    exact h.toEquiv.symm_image_image (frontier U)

/-- **Convex holes in a disc chart.**  Let `D` be `n + 1` disc charts of the standard surface of
genus `g` with pairwise disjoint closed discs, and let `U i`, `i < r`, be non-empty open convex
subsets of the plane whose closures lie in the closed unit disc and are pairwise disjoint.  Then
the complement of the open discs of the charts `D 1, ..., D n` and of the images of the `U i`
under the chart `D 0` has type `(g, n + r, 0)`, and its non-planar points are the points of the
boundary circles of `D 1, ..., D n` and of the images of the frontiers of the `U i`. -/
theorem isOfType_compl_convex_holes {g n r : ℕ}
    (D : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) → standard g) (hD : ∀ j, IsOpenEmbedding (D j))
    (hDd : Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (U : Fin r → Set (EuclideanSpace ℝ (Fin 2))) (hUo : ∀ i, IsOpen (U i))
    (hUc : ∀ i, Convex ℝ (U i)) (hUn : ∀ i, (U i).Nonempty)
    (hUs : ∀ i, closure (U i) ⊆ closedBall 0 1)
    (hUd : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j)))) :
    IsOfType ↥((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ g (n + r) 0 ∧
      ∀ x : ↥((⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i)ᶜ,
        ¬ IsPlanarAt x ↔ (x : standard g) ∈
          (⋃ j : Fin n, D j.succ '' sphere 0 1) ∪ D 0 '' ⋃ i, frontier (U i) := by
  -- every hole is the image of the unit disc under a homeomorphism of the plane
  choose ψ hψb hψc hψs using fun i =>
    exists_homeomorph_image_ball_eq (hUo i) (hUc i) (hUn i) (hUs i)
  -- the charts of the other discs and of the holes, indexed by a sum
  let E : Fin n ⊕ Fin r → EuclideanSpace ℝ (Fin 2) → standard g :=
    Sum.elim (fun j => D j.succ) (fun i => D 0 ∘ ψ i)
  have hEo : ∀ s, IsOpenEmbedding (E s) := by
    rintro (j | i)
    · exact hD j.succ
    · exact (hD 0).comp (ψ i).isOpenEmbedding
  have hEc : ∀ i : Fin r, E (Sum.inr i) '' closedBall 0 1 = D 0 '' closure (U i) := fun i => by
    rw [← hψc i, ← image_comp]
    rfl
  have hEd : Pairwise fun s t => Disjoint (E s '' closedBall 0 1) (E t '' closedBall 0 1) := by
    rintro (j | i) (j' | i') hne
    · exact hDd fun h => hne (congrArg Sum.inl (Fin.succ_injective _ h))
    · rw [hEc]
      exact (hDd (Fin.succ_ne_zero j)).mono_right (image_mono (hUs i'))
    · rw [hEc]
      exact (hDd (Fin.succ_ne_zero j').symm).mono_left (image_mono (hUs i))
    · rw [hEc, hEc]
      exact disjoint_image_of_injective (hD 0).injective (hUd fun h => hne (congrArg Sum.inr h))
  -- the same charts, indexed by `Fin (n + r)`
  let F : Fin (n + r) → EuclideanSpace ℝ (Fin 2) → standard g := fun k =>
    E (finSumFinEquiv.symm k)
  have hunion : ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
      (⋃ k, F k '' A) = (⋃ j : Fin n, D j.succ '' A) ∪ D 0 '' ⋃ i : Fin r, ψ i '' A := by
    intro A
    rw [finSumFinEquiv.symm.surjective.iUnion_comp fun s => E s '' A, iUnion_sum, image_iUnion]
    exact congrArg _ (iUnion_congr fun i => image_comp (D 0) (ψ i) A)
  have hball : (⋃ k, F k '' ball 0 1) ∪ (∅ : Set (standard g)) =
      (⋃ j : Fin n, D j.succ '' ball 0 1) ∪ D 0 '' ⋃ i, U i := by
    rw [union_empty, hunion]
    simp only [hψb]
  have hsphere : (⋃ k, F k '' sphere 0 1) =
      (⋃ j : Fin n, D j.succ '' sphere 0 1) ∪ D 0 '' ⋃ i, frontier (U i) := by
    rw [hunion]
    simp only [hψs]
  refine ⟨⟨F, ∅, fun k => hEo _, hEd.comp_of_injective finSumFinEquiv.symm.injective,
    fun k => by simp, rfl, ⟨Homeomorph.setCongr ?_⟩⟩, fun x => ?_⟩
  · rw [Finset.coe_empty, hball]
  · rw [← hsphere, ← isPlanarAt_homeomorph_iff (Homeomorph.setCongr (congrArg compl hball.symm))]
    have key : ∀ y : ↥((⋃ k, F k '' ball 0 1) ∪ (∅ : Set (standard g)))ᶜ,
        ¬ IsPlanarAt y ↔ (y : standard g) ∈ ⋃ k, F k '' sphere 0 1 :=
      not_isPlanarAt_compl_discs_iff F ∅ (fun y => StandardModel.exists_chart g y)
        (fun k => (hEo _).continuous) finite_empty
    exact key _

end Surface
