/-
A simple loop all of whose neighbours are marked has no annular neighbourhood without marked
points.
-/
import Canon.MarkedSurface.LoopBangle
import Canon.MarkedSurface.LoopBracelet
import Canon.Lemmas.MarkedSurface.SimpleLoops

/-!
# A simple loop without a free annular neighbourhood

Marking points off a simple loop of a surface without marked points keeps the loop simple.  If
every point of the torus off the loop `Circle × {1}` is marked, the loop is a simple loop, but
every annulus around it contains marked points.

* `MarkedSurface.IsSimpleLoop.of_empty`: a simple loop of `(S, ∅)` is a simple loop of `(S, M)`
  for every set `M` that does not meet it.
* `MarkedSurface.isSimpleLoop_torus_loop_compl`,
  `MarkedSurface.not_isAnnularNeighbourhood_torus_loop_compl`: the loop `Circle × {1}` of the
  torus with all other points marked.
-/

open Set Topology

namespace MarkedSurface

/-- A simple loop of a surface without marked points is a simple loop for every set of marked
points that does not meet it. -/
theorem IsSimpleLoop.of_empty {S : Type*} [TopologicalSpace S] {M L : Set S}
    (h : IsSimpleLoop (∅ : Set S) L) (hM : L ∩ M = ∅) : IsSimpleLoop M L := by
  obtain ⟨hL, hconn, -, hcr, hdisc⟩ := h
  refine ⟨⟨hL.isCompact, fun p hp _ => hL.unmarked p hp (notMem_empty p), fun p hp hpM => ?_, ?_⟩,
    hconn, hM, fun p hp => hcr p ⟨hp.1, notMem_empty p, hp.2.2⟩, ?_⟩
  · exact absurd (show p ∈ L ∩ M from ⟨hp, hpM⟩) (by rw [hM]; exact notMem_empty p)
  · rw [hM]
    exact finite_empty
  · rintro ⟨B, hB, -⟩
    exact hdisc ⟨B, hB, inter_empty B⟩

/-- The loop `Circle × {1}` of the torus is a simple loop when all the points off it are
marked. -/
theorem isSimpleLoop_torus_loop_compl :
    IsSimpleLoop ({q : Circle × Circle | q.2 = 1}ᶜ) {q : Circle × Circle | q.2 = 1} :=
  IsSimpleLoop.of_empty simple_torus_loop (inter_compl_self _)

/-- When all the points of the torus off the loop `Circle × {1}` are marked, the loop has no
annular neighbourhood without marked points: the open annulus would be an open subset of the
torus inside the loop. -/
theorem not_isAnnularNeighbourhood_torus_loop_compl (φ : Circle × ℝ → Circle × Circle) :
    ¬ IsAnnularNeighbourhood ({q : Circle × Circle | q.2 = 1}ᶜ)
      {q : Circle × Circle | q.2 = 1} φ := by
  rintro ⟨-, hopen, hdisj, -⟩
  have hsub : ∀ p ∈ φ '' univ ×ˢ Ioo (-1 : ℝ) 1, p.2 = 1 := fun p hp => by
    by_contra h
    exact disjoint_left.1 hdisj (image_mono (prod_mono_right Ioo_subset_Icc_self) hp) h
  have hp₀ : φ (1, 0) ∈ φ '' univ ×ˢ Ioo (-1 : ℝ) 1 :=
    ⟨(1, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
  have hcont : Continuous fun ε : ℝ => ((φ (1, 0)).1, (φ (1, 0)).2 * Circle.exp ε) := by
    fun_prop
  have h0 : (0 : ℝ) ∈ (fun ε : ℝ => ((φ (1, 0)).1, (φ (1, 0)).2 * Circle.exp ε)) ⁻¹'
      (φ '' univ ×ˢ Ioo (-1 : ℝ) 1) := by
    change ((φ (1, 0)).1, (φ (1, 0)).2 * Circle.exp 0) ∈ φ '' univ ×ˢ Ioo (-1 : ℝ) 1
    rw [Circle.exp_zero, mul_one]
    exact hp₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hcont) 0 h0
  have hε : 0 < min δ 1 / 2 := by positivity
  have hε1 : min δ 1 / 2 < δ := by linarith [min_le_left δ 1]
  have hε2 : min δ 1 / 2 ≤ 1 := by linarith [min_le_right δ 1]
  have hmem : min δ 1 / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact hε1
  have h1 : (φ (1, 0)).2 * Circle.exp (min δ 1 / 2) = 1 := hsub _ (hball hmem)
  rw [hsub _ hp₀, one_mul] at h1
  have h2 : ((Circle.exp (min δ 1 / 2) : Circle) : ℂ).arg = min δ 1 / 2 :=
    Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  rw [h1, Circle.coe_one, Complex.arg_one] at h2
  linarith

end MarkedSurface
