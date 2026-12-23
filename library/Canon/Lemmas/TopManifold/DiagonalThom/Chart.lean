/-
Charts of the fibres of the product of a manifold with itself, along the diagonal.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Charts along the diagonal

Over a small open subset `U` of a manifold `M` the fibres of the first projection of `M × M` are
charted by the model space, by an open embedding of `U × F` in `U × M` over `U` that maps one point
of the model space to the diagonal.  It takes the off-diagonal pair to the pair of the model space
and the complement of a point.

## Main results

* `TopManifold.DiagonalThom.exists_diagonal_chart`: such a chart near a point.
* `TopManifold.DiagonalThom.exists_diagonal_charts`: a countable cover by such charts in dimension
  four, with `ℂ × ℂ` as the model space.
-/

open Set Topology Metric Module

namespace TopManifold.DiagonalThom

variable {M E F : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace F]

/-- Near each point of a manifold the fibres of the product over the first factor are charted by the
model space, with the point of the diagonal in the middle. -/
theorem exists_diagonal_chart {e : OpenPartialHomeomorph M E} {x₀ : M} (hx₀ : x₀ ∈ e.source)
    {b : F → E} (hb : IsOpenEmbedding b) (hb₁ : ∀ z, ‖b z‖ < 1) {z₀ : F} (hz₀ : b z₀ = 0) :
    ∃ U ∈ 𝓝 x₀, IsOpen U ∧ ∃ j : U × F → M,
      IsOpenEmbedding (fun p => (p.1, j p) : U × F → U × M) ∧ ∀ x, j (x, z₀) = x := by
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 e.open_target (e x₀) (e.map_source hx₀)
  have hr₂ : 0 < r / 2 := half_pos hr
  let U : Set M := e.source ∩ e ⁻¹' ball (e x₀) (r / 2)
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hmem (p : U × F) : e p.1 + (r / 2) • b p.2 ∈ e.target := hball (by
    have h₁ := p.1.2.2
    have h₂ : ‖(r / 2) • b p.2‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr₂.le]
      exact mul_lt_of_lt_one_right hr₂ (hb₁ _)
    rw [mem_preimage, mem_ball, dist_eq_norm] at h₁
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith))
  have he : Continuous fun x : U => e x :=
    e.continuousOn.comp_continuous continuous_subtype_val fun x => x.2.1
  refine ⟨U, hU.mem_nhds ⟨hx₀, mem_ball_self hr₂⟩, hU, fun p => e.symm (e p.1 + (r / 2) • b p.2),
    ?_, fun x => ?_⟩
  · -- the map to the product with the target of the chart
    let k : U × F → U × e.target := fun p => (p.1, ⟨_, hmem p⟩)
    let shear : U × E ≃ₜ U × E :=
      { toFun p := (p.1, e p.1 + p.2)
        invFun p := (p.1, p.2 - e p.1)
        left_inv p := by simp
        right_inv p := by simp
        continuous_toFun := continuous_fst.prodMk ((he.comp continuous_fst).add continuous_snd)
        continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (he.comp continuous_fst)) }
    have hk : IsOpenEmbedding k := by
      refine .of_comp k (.prodMap .id e.open_target.isOpenEmbedding_subtypeVal) ?_
      exact shear.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
        ((Homeomorph.smulOfNeZero (r / 2) hr₂.ne').isOpenEmbedding.comp hb))
    exact (IsOpenEmbedding.id.prodMap e.symm.isOpenEmbedding_restrict).comp hk
  · simp [hz₀, e.left_inv x.2.1]

/-- A manifold of dimension four is covered by a sequence of open sets over which the fibres of the
product with itself are charted by `ℂ × ℂ`, with the points of the diagonal at the origin. -/
theorem exists_diagonal_charts (M : Type*) [TopologicalSpace M] [SecondCountableTopology M]
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)), x ∈ e.source) :
    ∃ U : ℕ → Set M, (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ ∧ ∀ i, ∃ j : U i × (ℂ × ℂ) → M,
      IsOpenEmbedding (fun p => (p.1, j p) : U i × (ℂ × ℂ) → U i × M) ∧ ∀ x, j (x, 0) = x := by
  have L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin])
  have hb : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall ∘ L) :=
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).comp L.toHomeomorph.isOpenEmbedding
  have hb₁ (z) : ‖(OpenPartialHomeomorph.univUnitBall ∘ L) z‖ < 1 :=
    mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ (L z)))
  have hb₀ : (OpenPartialHomeomorph.univUnitBall ∘ L) 0 = 0 := by simp
  choose U hU hUo hj using fun x => exists_diagonal_chart (h x).choose_spec hb hb₁ hb₀
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds hU
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty M := univ_eq_empty_iff.1 (by simpa using hsU.symm)
    exact ⟨fun _ => univ, fun _ => isOpen_univ, iUnion_const _, fun _ => ⟨fun p => p.1,
      .of_isEmpty _, fun x => rfl⟩⟩
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    exact ⟨fun i => U (f i), fun i => hUo _, by rw [← hsU, biUnion_range], fun i => hj _⟩

end TopManifold.DiagonalThom
