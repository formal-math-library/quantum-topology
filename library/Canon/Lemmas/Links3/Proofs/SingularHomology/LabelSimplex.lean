import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.SignChain
import Canon.Published3.SingularHomology.LinearSimplex

/-!
# Straight simplices on listed labels

The points of a triangulated space are weights on the labels of its vertices, and the labels are
points with one weight.  The straight singular simplex on a list of labels is the official linear
singular simplex, as a chain; it is set to zero when it leaves the space.

## Main results

* `Published3.Links.LabelSimplex.labelSimplex_eq_single`: the simplex in the space.
* `Published3.Links.LabelSimplex.labelSimplex_eq_zero_iff`: when it is zero.
-/

open Set LowDimensionalTopology.BoundarySign NormalSurfaces.Conjugacy

namespace Published3.Links.LabelSimplex

variable {n m : ℕ} {S : Set (Fin (n + 1) → ℝ)} {w : List ℕ}

/-- The points of the straight simplex fill the convex hull of the labels. -/
theorem forall_simplexPoint_mem_iff : (∀ t : stdSimplex ℝ (Fin (m + 1)), simplexPoint n w t ∈ S) ↔
    convexHull ℝ (range fun i : Fin (m + 1) => labelPoint n (w.getD i 0)) ⊆ S := by
  have h : convexHull ℝ (range fun i : Fin (m + 1) => labelPoint n (w.getD i 0)) =
      range fun t : stdSimplex ℝ (Fin (m + 1)) => simplexPoint n w t := by
    have hr := LinearMap.image_convexHull
      (Fintype.linearCombination ℝ fun i : Fin (m + 1) => labelPoint n (w.getD i 0))
      (range fun i => Pi.single i 1)
    rw [convexHull_rangle_single_eq_stdSimplex, ← range_comp, image_eq_range] at hr
    refine Eq.trans (congrArg _ (congrArg range (funext fun i => ?_))) hr.symm
    simp [Fintype.linearCombination_apply_single]
  rw [h, range_subset_iff]

/-- **The straight simplex** on a list of labels whose convex hull lies in the set `S`. -/
theorem labelSimplex_eq_single
    (h : convexHull ℝ (range fun i : Fin (m + 1) => labelPoint n (w.getD i 0)) ⊆ S) :
    labelSimplex m S w = Finsupp.single (SingularSimplex.ofMap (linearSimplex _ h)) 1 :=
  dif_pos (forall_simplexPoint_mem_iff.2 h)

/-- Otherwise it is zero. -/
theorem labelSimplex_eq_zero_iff : labelSimplex m S w = 0 ↔
    ¬convexHull ℝ (range fun i : Fin (m + 1) => labelPoint n (w.getD i 0)) ⊆ S := by
  refine ⟨fun h₀ h => ?_, fun h => dif_neg (mt forall_simplexPoint_mem_iff.1 h)⟩
  rw [labelSimplex_eq_single h, Finsupp.single_eq_zero] at h₀
  exact one_ne_zero h₀

end Published3.Links.LabelSimplex
