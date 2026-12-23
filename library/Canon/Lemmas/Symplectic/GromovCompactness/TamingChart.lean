/-
One bound on the forms that tame a family of structures near a point of a chart.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.ChartEquation
import Canon.Lemmas.FloerAnalysis.REG.Removal.TamingForm
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform taming forms

For a bounded set of complex structures on a finite dimensional space, with one constant of total
reality for a subspace, finitely many constant forms tame all of them, so the constants of the
forms are uniform.  In a chart this holds for a whole family of structures near each point.

## Main results

* `Symplectic.GromovCompactness.exists_bounded_tamingForms`: the linear statement.
* `Symplectic.GromovCompactness.exists_tamingForms_chart`: the statement in a chart.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology
open FloerAnalysis

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a bounded family of endomorphisms with square `-1` for which `L` is totally real with one
constant there are alternating forms that vanish on `L`, of bounded norm, which tame the members
and all endomorphisms within a fixed distance of them, with one constant. -/
theorem exists_bounded_tamingForms [FiniteDimensional ℝ E] {ι : Type*} (A : ι → E →L[ℝ] E)
    (hA : ∀ i v, A i (A i v) = -v) {M : ℝ} (hM : ∀ i, ‖A i‖ ≤ M) {L : Submodule ℝ E} {C : ℝ}
    (hL : ∀ i, ∀ v ∈ L, ∀ w ∈ L, ‖v‖ ≤ C * ‖A i v - w‖) :
    ∃ c > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ i, ∃ Ω : E →L[ℝ] E →L[ℝ] ℝ, ‖Ω‖ ≤ N ∧
      (∀ v, Ω v v = 0) ∧ (∀ v ∈ L, ∀ w ∈ L, Ω v w = 0) ∧
      ∀ S : E →L[ℝ] E, ‖S - A i‖ ≤ δ → ∀ v, c * ‖v‖ ^ 2 ≤ Ω v (S v) := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  set K := closure (range A) with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : E →L[ℝ] E) M).closure_of_subset
    (range_subset_iff.2 fun i => mem_closedBall_zero_iff.2 (hM i))
  have happ : ∀ v : E, Continuous fun T : E →L[ℝ] E => T v := fun v => by fun_prop
  set P : Set (E →L[ℝ] E) → Prop := fun s => ∃ c > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ T ∈ s, ∃ Ω : E →L[ℝ] E →L[ℝ] ℝ, ‖Ω‖ ≤ N ∧ (∀ v, Ω v v = 0) ∧
      (∀ v ∈ L, ∀ w ∈ L, Ω v w = 0) ∧
      ∀ S : E →L[ℝ] E, ‖S - T‖ ≤ δ → ∀ v, c * ‖v‖ ^ 2 ≤ Ω v (S v) with hP
  obtain ⟨c, hc, N, hN, δ, hδ, h⟩ : P K := by
    refine hKc.induction_on ⟨1, one_pos, 0, le_rfl, 1, one_pos, fun T hT => hT.elim⟩
      (fun s t hst ⟨c, hc, N, hN, δ, hδ, h⟩ => ⟨c, hc, N, hN, δ, hδ, fun T hT => h T (hst hT)⟩)
      ?_ fun T hT => ?_
    · rintro s t ⟨c, hc, N, hN, δ, hδ, h⟩ ⟨c', hc', N', hN', δ', hδ', h'⟩
      refine ⟨min c c', lt_min hc hc', max N N', hN.trans (le_max_left _ _), min δ δ',
        lt_min hδ hδ', fun T hT => ?_⟩
      rcases hT with hT | hT
      · obtain ⟨Ω, h1, h2, h3, h4⟩ := h T hT
        exact ⟨Ω, h1.trans (le_max_left _ _), h2, h3, fun S hS v =>
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
            (h4 S (hS.trans (min_le_left _ _)) v)⟩
      · obtain ⟨Ω, h1, h2, h3, h4⟩ := h' T hT
        exact ⟨Ω, h1.trans (le_max_right _ _), h2, h3, fun S hS v =>
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
            (h4 S (hS.trans (min_le_right _ _)) v)⟩
    · have hsq : ∀ v, T (T v) = -v := fun v => by
        have hcl : IsClosed {S : E →L[ℝ] E | S (S v) = -v} :=
          isClosed_eq (by fun_prop) continuous_const
        exact closure_minimal (range_subset_iff.2 fun i => hA i v) hcl hT
      have htr : ∀ v ∈ L, T v ∈ L → v = 0 := fun v hv hTv => by
        have hcl : IsClosed {S : E →L[ℝ] E | ‖v‖ ≤ C * ‖S v - T v‖} :=
          isClosed_le continuous_const (continuous_const.mul ((happ v).sub continuous_const).norm)
        have hsub : range A ⊆ {S : E →L[ℝ] E | ‖v‖ ≤ C * ‖S v - T v‖} :=
          range_subset_iff.2 fun i => hL i v hv _ hTv
        simpa using closure_minimal hsub hcl hT
      obtain ⟨Ω, hΩ, hΩL, c, hc, δ, hδ, h⟩ := exists_totallyReal_tamingForm hsq htr
      refine ⟨ball T (δ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds T (half_pos hδ)),
        c, hc, ‖Ω‖, Ω.opNorm_nonneg, δ / 2, half_pos hδ,
        fun T' hT' => ⟨Ω, le_rfl, hΩ, hΩL, fun S hS v => h S ?_ v⟩⟩
      rw [mem_ball, dist_eq_norm] at hT'
      linarith [norm_sub_le_norm_sub_add_norm_sub S T' T]
  exact ⟨c, hc, N, hN, δ, hδ, fun i => h _ (subset_closure (mem_range_self i))⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {T₀ T₁ : Set X} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Near a point of a chart the structures of a family that do not depend on the point of the
strip are bounded and tamed by constant forms of bounded norm, with one constant, which vanish on
a subspace that is totally real for all of them at the point. -/
theorem exists_tamingForms_chart [FiniteDimensional ℝ E] (hJ : IsStructureFamily T₀ T₁ J)
    (hJz : ∀ i z, J i z = J i 0) {φ : OpenPartialHomeomorph X E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {y₀ : E} (hy₀ : y₀ ∈ φ.target)
    {L : Submodule ℝ E} {C : ℝ}
    (hL : ∀ i, ∀ v ∈ L, ∀ w ∈ L, ‖v‖ ≤ C * ‖chartCoeff φ (J i) (0, y₀) v - w‖) :
    ∃ c > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∃ M : ℝ, ∃ r > (0 : ℝ), closedBall y₀ r ⊆ φ.target ∧
      ∀ i, ∃ Ω : E →L[ℝ] E →L[ℝ] ℝ, ‖Ω‖ ≤ N ∧ (∀ v, Ω v v = 0) ∧
        (∀ v ∈ L, ∀ w ∈ L, Ω v w = 0) ∧
        ∀ (z : ℝ × ℝ), ∀ y ∈ closedBall y₀ r, ‖chartCoeff φ (J i) (z, y)‖ ≤ M ∧
          ∀ v, c * ‖v‖ ^ 2 ≤ Ω v (chartCoeff φ (J i) (z, y) v) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have h0 : (0 : ℝ × ℝ) ∈ S := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have hconst : ∀ i z y, chartCoeff φ (J i) (z, y) = chartCoeff φ (J i) (0, y) := fun i z y => by
    simp only [chartCoeff]
    rw [hJz i z]
  obtain ⟨r₁, hr₁, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds hy₀)
  have hB := hJ.bounded φ hφ y₀ r₁ hr₁ hsub
  obtain ⟨M, hM⟩ := hB.2 0 le_top
  have hnorm : ∀ i, ∀ y ∈ closedBall y₀ r₁, ‖chartCoeff φ (J i) (0, y)‖ ≤ M := fun i y hy =>
    (norm_iteratedFDerivWithin_zero.symm.trans_le (hM i (0, y) ⟨h0, hy⟩))
  obtain ⟨Λ, hΛ, hlip⟩ := hB.exists_lipschitz
    (UniqueDiffOn.prod (UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ)
      (uniqueDiffOn_convex (convex_closedBall _ _) (by
        rw [interior_closedBall _ hr₁.ne']
        exact ⟨y₀, mem_ball_self hr₁⟩)))
    (((convex_Icc _ _).prod convex_univ).prod (convex_closedBall _ _))
  obtain ⟨c, hc, N, hN, δ, hδ, h⟩ := exists_bounded_tamingForms
    (fun i => chartCoeff φ (J i) (0, y₀))
    (fun i v => chartCoeff_sq hφ hy₀ (hJ.sq_apply i 0 h0 _) v)
    (fun i => hnorm i y₀ (mem_closedBall_self hr₁.le)) hL
  refine ⟨c, hc, N, hN, M, min r₁ (δ / (Λ + 1)), lt_min hr₁ (by positivity),
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub, fun i => ?_⟩
  obtain ⟨Ω, h1, h2, h3, h4⟩ := h i
  refine ⟨Ω, h1, h2, h3, fun z y hy => ?_⟩
  have hy' := closedBall_subset_closedBall (min_le_left _ _) hy
  rw [hconst]
  refine ⟨hnorm i y hy', h4 _ ?_⟩
  refine (hlip i (0, y) ⟨h0, hy'⟩ (0, y₀) ⟨h0, mem_closedBall_self hr₁.le⟩).trans ?_
  rw [Prod.mk_sub_mk, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have hyr : ‖y - y₀‖ ≤ δ / (Λ + 1) := by
    rw [← dist_eq_norm]
    exact (mem_closedBall.1 hy).trans (min_le_right _ _)
  calc Λ * ‖y - y₀‖ ≤ (Λ + 1) * (δ / (Λ + 1)) :=
        mul_le_mul (by linarith) hyr (norm_nonneg _) (by linarith)
    _ = δ := by field_simp

end Symplectic.GromovCompactness
