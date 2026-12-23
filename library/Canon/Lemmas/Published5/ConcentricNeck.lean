/-
The shells of a metric on three-space that is the cylinder far out.
-/
import Canon.Lemmas.Published5.ExactNeck
import Canon.Lemmas.Published5.InjectiveChart
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Concentric necks

* `Published5.exists_isNeck_of_eq_cylinder`: if a metric on three-space is the cylinder outside the
  unit ball, then all shells of the right thickness far out are necks.
* `Published5.exists_isNeck_around`: there is a neck that begins at the boundary of the unit ball.
-/

open scoped Manifold ContDiff InnerProductSpace Pointwise Topology
open Filter Metric Set

namespace Published5

open RicciSurgery

/-- An open neighbourhood of a closed set, without this set, touches it in its frontier. -/
theorem inter_closure_sdiff {X : Type*} [TopologicalSpace X] {C U : Set X} (hC : IsClosed C)
    (hU : IsOpen U) (h : C ⊆ U) : C ∩ closure (U \ C) = frontier C := by
  rw [frontier_eq_closure_inter_closure, hC.closure_eq]
  exact Subset.antisymm (inter_subset_inter_right _ (closure_mono fun x hx => hx.2)) fun x hx =>
    ⟨hx.1, hU.inter_closure ⟨h hx.1, hx.2⟩⟩

/-- If a metric on three-space is the cylinder outside the unit ball, then all shells of the right
thickness far out are necks; their centres are the points of the middle sphere. -/
theorem exists_isNeck_of_eq_cylinder {G : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}
    (hG : ∀ y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖y‖ → G.inner y = cylinder y) {ε a : ℝ} (hε : 0 < ε)
    (ha : neckRadius ε ≤ a) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      e.source = ball 0 (a * neckRadius ε) \ closedBall 0 (a * (neckRadius ε)⁻¹) ∧
        ∀ x, ‖x‖ = a → IsNeck ε G x e := by
  have h1 : 1 < neckRadius ε :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hε) (Real.sqrt_pos.2 two_pos))
  have h0 : 0 < neckRadius ε := one_pos.trans h1
  have ha0 : 0 < a := h0.trans_le ha
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 a ha0.ne')
  have hA (y : EuclideanSpace ℝ (Fin 3)) : A y = a • y := rfl
  have hW : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 3)) (neckRadius ε) \
      closedBall 0 (neckRadius ε)⁻¹) := isOpen_ball.sdiff isClosed_closedBall
  obtain ⟨e, he, ht, hs, hj, hej⟩ := exists_chart_of_injOn (j := A) hW
    (A.toDiffeomorph.isLocalDiffeomorph.isLocalDiffeomorphOn _) A.injective.injOn
  have hse : e.source = ball 0 (a * neckRadius ε) \ closedBall 0 (a * (neckRadius ε)⁻¹) := by
    rw [hs, show A '' _ = a • _ from rfl, smul_set_sdiff₀ ha0.ne', _root_.smul_ball ha0.ne',
      smul_closedBall' ha0.ne', smul_zero, Real.norm_of_nonneg ha0.le]
  have hin (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = a) : x ∈ e.source := by
    rw [hse, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hx, not_le]
    exact ⟨lt_mul_of_one_lt_right ha0 h1, mul_lt_of_lt_one_right ha0 (inv_lt_one_of_one_lt₀ h1)⟩
  refine ⟨e, hse, fun x hx => (isNeck_iff_of_eq_smul_cylinder hε one_pos he ht fun y hy => ?_).2
    ⟨hin x hx, ?_⟩⟩
  · have hy1 : 1 ≤ ‖A y‖ := by
      rw [ht, Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hy
      rw [hA, norm_smul, Real.norm_of_nonneg ha0.le]
      calc 1 = neckRadius ε * (neckRadius ε)⁻¹ := (mul_inv_cancel₀ h0.ne').symm
        _ ≤ _ := by gcongr; exact hy.2.le
    have hd : mfderiv (𝓡 3) (𝓡 3) A y =
        (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [mfderiv_eq_fderiv]
      exact A.fderiv
    ext u v
    rw [one_smul]
    change G.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y u) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = _
    rw [hj, hd]
    refine (congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      B (A u) (A v)) (hG _ hy1)).trans ?_
    change 2 / ‖A y‖ ^ 2 * ⟪A u, A v⟫_ℝ = 2 / ‖y‖ ^ 2 * ⟪u, v⟫_ℝ
    rw [hA, hA, hA, norm_smul, Real.norm_of_nonneg ha0.le, real_inner_smul_left,
      real_inner_smul_right]
    field_simp
  · obtain ⟨y, hy, rfl⟩ := hs.subset (hin x hx)
    rw [hA, norm_smul, Real.norm_of_nonneg ha0.le] at hx
    rw [hej y hy]
    exact mul_left_cancel₀ ha0.ne' (hx.trans (mul_one a).symm)

/-- If a metric on three-space is the cylinder outside the unit ball, then there is a neck that
begins at the boundary of the unit ball. -/
theorem exists_isNeck_around {G : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}
    (hG : ∀ y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖y‖ → G.inner y = cylinder y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z e, IsNeck ε G z e ∧
      closedBall 0 1 ∩ closure e.source = frontier (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        IsOpen (closedBall 0 1 ∪ e.source) := by
  have h1 : 1 < neckRadius ε :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hε) (Real.sqrt_pos.2 two_pos))
  have h2 : 1 < neckRadius ε * neckRadius ε := one_lt_mul_of_lt_of_le h1 h1.le
  obtain ⟨e, he, hn⟩ := exists_isNeck_of_eq_cylinder hG hε le_rfl
  rw [mul_inv_cancel₀ (one_pos.trans h1).ne'] at he
  obtain ⟨z, hz⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (one_pos.trans h1).le
  have hb := closedBall_subset_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) h2
  refine ⟨z, e, hn z hz, ?_, ?_⟩
  · rw [he, inter_closure_sdiff isClosed_closedBall isOpen_ball hb]
  · rw [he, union_sdiff_cancel hb]
    exact isOpen_ball

end Published5
