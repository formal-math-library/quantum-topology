import Canon.Skein.TwicePuncturedDisc.StandardArcs
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Connected.Basic

/-!
# The centre of the twice-punctured disc on its middle arc; rectangles in the plane

The centre of the twice-punctured disc lies on the standard arc `α₀`, and every neighbourhood of
it in the plane leaves the arc: as a subset of the plane the arc has no interior.  The frontier
of a rectangle `[a, b] × [c, d]` in `ℝ × ℝ` consists of its four sides and is connected.
-/

open Set Metric

namespace Skein.TwicePuncturedDisc

/-- The centre of the twice-punctured disc is a point of the disc. -/
theorem zero_mem_twicePuncturedDisc : (0 : EuclideanSpace ℝ (Fin 2)) ∈ twicePuncturedDisc := by
  have h : ∀ c : ℝ, 1 ≤ c ^ 2 → 1 ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[c, 0] := by
    intro c hc
    rw [EuclideanSpace.dist_eq, Real.one_le_sqrt]
    simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using hc
  exact ⟨by simp, h (-2) (by norm_num), h 2 (by norm_num)⟩

/-- The centre of the twice-punctured disc lies on the standard arc `α₀`. -/
theorem zero_mem_standardArc_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 0 :=
  ⟨zero_mem_twicePuncturedDisc, rfl, by simp, by simp⟩

/-- The standard arc `α₀` has no interior in the plane around the centre of the disc: arbitrarily
close to the centre there are points off the horizontal axis. -/
theorem zero_notMem_interior_standardArc_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ interior (standardArc 0) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  have hq : (ε / 2) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 ε := by
    rw [mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 : ((ε / 2) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) 1 = 0 :=
    (hball hq).2.1
  simp at h1
  exact hε.ne' h1

/-- The centre of the disc lies on the frontier, in the plane, of the standard arc `α₀`. -/
theorem zero_mem_frontier_standardArc_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (standardArc 0) :=
  ⟨subset_closure zero_mem_standardArc_zero, zero_notMem_interior_standardArc_zero⟩

/-- The frontier of a rectangle `[a, b] × [c, d]` consists of its four sides. -/
theorem frontier_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    frontier (Icc a b ×ˢ Icc c d) = Icc a b ×ˢ {c, d} ∪ {a, b} ×ˢ Icc c d := by
  rw [frontier_prod_eq, closure_Icc, closure_Icc, frontier_Icc hab, frontier_Icc hcd]

/-- The frontier of a rectangle `[a, b] × [c, d]` is connected. -/
theorem isConnected_frontier_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsConnected (frontier (Icc a b ×ˢ Icc c d)) := by
  have hI : IsConnected (Icc a b) := isConnected_Icc hab
  have hJ : IsConnected (Icc c d) := isConnected_Icc hcd
  have hpt : ∀ x : ℝ, IsConnected ({x} : Set ℝ) := fun x => isConnected_singleton
  have e : frontier (Icc a b ×ˢ Icc c d) =
      (Icc a b ×ˢ {c} ∪ {a} ×ˢ Icc c d) ∪ (Icc a b ×ˢ {d} ∪ {b} ×ˢ Icc c d) := by
    rw [frontier_rectangle hab hcd]
    ext ⟨x, y⟩
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  rw [e]
  have h1 : IsConnected (Icc a b ×ˢ {c} ∪ {a} ×ˢ Icc c d) :=
    (hI.prod (hpt c)).union ⟨(a, c), ⟨left_mem_Icc.2 hab, rfl⟩, rfl, left_mem_Icc.2 hcd⟩
      ((hpt a).prod hJ)
  have h2 : IsConnected (Icc a b ×ˢ {d} ∪ {b} ×ˢ Icc c d) :=
    (hI.prod (hpt d)).union ⟨(b, d), ⟨right_mem_Icc.2 hab, rfl⟩, rfl, right_mem_Icc.2 hcd⟩
      ((hpt b).prod hJ)
  exact h1.union ⟨(a, d), Or.inr ⟨rfl, right_mem_Icc.2 hcd⟩,
    Or.inl ⟨left_mem_Icc.2 hab, rfl⟩⟩ h2

/-- The frontier of a rectangle `[a, b] × [c, d]` is compact. -/
theorem isCompact_frontier_rectangle (a b c d : ℝ) :
    IsCompact (frontier (Icc a b ×ˢ Icc c d)) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_frontier
    (isClosed_Icc.prod isClosed_Icc).frontier_subset

end Skein.TwicePuncturedDisc
