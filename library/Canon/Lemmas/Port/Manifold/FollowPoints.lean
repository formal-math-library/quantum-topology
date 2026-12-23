import Canon.Lemmas.Port.Analysis.SmallDisplacement
import Canon.Lemmas.Port.Manifold.Supported.Diffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Finitely many points followed along short curves

Finitely many points of a manifold without boundary, each with a smooth curve leaving it, are
followed for a short time by one smooth family of diffeomorphisms that starts at the identity: in
a ball around each point a bump times a short vector carries it along.

## Main results

* `Port.exists_family_follow_points`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Port

/-- A smooth map into the ball of radius `κ` around the origin that fixes the short vectors. -/
lemma exists_clip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ) : ∃ c : E → E, ContDiff ℝ ∞ c ∧
      (∀ v, ‖c v‖ ≤ κ) ∧ c 0 = 0 ∧ ∀ v, ‖v‖ ≤ κ / 2 → c v = v := by
  let b : ContDiffBump (0 : E) := ⟨κ / 2, κ, half_pos hκ, half_lt_self hκ⟩
  refine ⟨fun v ↦ b v • v, b.contDiff.smul contDiff_id, fun v ↦ ?_, smul_zero _, fun v hv ↦ ?_⟩
    <;> dsimp only
  · rcases lt_or_ge ‖v‖ κ with h | h
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h.le
    · rw [b.zero_of_le_dist (x := v) (by rwa [dist_zero_right]), zero_smul, norm_zero]
      exact hκ.le
  · rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv), one_smul]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A family of diffeomorphisms of the space, indexed by a vector and supported in one ball, that
carries the origin to each short vector. -/
lemma exists_push_origin : ∃ (κ : ℝ) (g : E → E → E), 0 < κ ∧
    ContDiff ℝ ∞ (uncurry g) ∧ (∀ v, Bijective (g v)) ∧
    (∀ v q, Bijective (fderiv ℝ (g v) q)) ∧ (∀ q, g 0 q = q) ∧
    (∀ v, ‖v‖ ≤ κ → g v 0 = v) ∧ ∀ v q, q ∉ Metric.closedBall (0 : E) 2 → g v q = q := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((b.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  let κ : ℝ := 1 / (2 * (|C| + 1))
  have hκ : 0 < κ := by positivity
  obtain ⟨c, hc, hcn, hc0, hcid⟩ := exists_clip (E := E) hκ
  let g : E → E → E := fun v q ↦ q + b q • c v
  have hg : ContDiff ℝ ∞ (uncurry g) :=
    contDiff_snd.add ((b.contDiff.comp contDiff_snd).smul (hc.comp contDiff_fst))
  have hinv : ∀ v, ∃ u : E → E, ContDiff ℝ ∞ u ∧ (∀ q, u (g v q) = q) ∧ ∀ q, g v (u q) = q := by
    intro v
    have hX : ContDiff ℝ ∞ fun q ↦ b q • c v := b.contDiff.smul contDiff_const
    obtain ⟨T, U, -, hU, hUT, hTU, -, hT1, -⟩ := exists_displacement_isotopy hX fun q ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const
        (b.contDiffAt (n := ⊤) |>.differentiableAt (by simp)),
        ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ b q‖ * ‖c v‖ ≤ (|C| + 1) * κ :=
            mul_le_mul ((hC q).trans (by linarith [le_abs_self C])) (hcn v) (norm_nonneg _)
              (by positivity)
        _ = ((1 / 2 : NNReal) : ℝ) := by simp only [κ]; push_cast; field_simp
    exact ⟨U 1, hU.comp (contDiff_const.prodMk contDiff_id),
      fun q ↦ (congrArg (U 1) (hT1 q).symm).trans (hUT 1 q),
      fun q ↦ ((hT1 (U 1 q)).symm.trans (hTU 1 q) :)⟩
  refine ⟨κ / 2, g, half_pos hκ, hg, fun v ↦ ?_, fun v q ↦ ?_, fun q ↦ by simp [g, hc0],
    fun v hv ↦ ?_, fun v q hq ↦ ?_⟩
  · obtain ⟨u, -, hl, hr⟩ := hinv v
    exact ⟨LeftInverse.injective hl, RightInverse.surjective hr⟩
  · obtain ⟨u, hu, hl, -⟩ := hinv v
    have hgv : ContDiff ℝ ∞ (g v) := hg.comp (contDiff_const.prodMk contDiff_id)
    have h := fderiv_comp q (hu.differentiable (by simp) (g v q)) (hgv.differentiable (by simp) q)
    rw [show u ∘ g v = id from funext hl, fderiv_id] at h
    have hi : Injective (fderiv ℝ (g v) q) := fun a a' e ↦
      (DFunLike.congr_fun h a).trans ((congrArg _ e).trans (DFunLike.congr_fun h a').symm)
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (g v) q).toLinearMap)).1 hi⟩
  · simp only [g, zero_add, hcid v hv]
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul]
  · simp [g, b.zero_of_le_dist (x := q) (le_of_lt (not_le.1 hq))]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A copy of the space around a point inside a given open set. -/
lemma exists_ball_embedding {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ e : E → M, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e ∧
      (∀ q, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q)) ∧ e 0 = x ∧ range e ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((chartAt E x).symm.isOpen_inter_preimage hU) (chartAt E x x)
    ⟨mem_chart_target E x, by
      show (chartAt E x).symm (chartAt E x x) ∈ U
      rwa [(chartAt E x).left_inv (mem_chart_source E x)]⟩
  let e := (OpenPartialHomeomorph.univBall (chartAt E x x) r).trans (chartAt E x).symm
  have hbs : ∀ q, OpenPartialHomeomorph.univBall (chartAt E x x) r q ∈
      (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' U := fun q => hball (by
    rw [← OpenPartialHomeomorph.univBall_target (chartAt E x x) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp))
  have hes : e.source = univ := eq_univ_of_forall fun q => ⟨by simp, (hbs q).1⟩
  have hdiff : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) := by
    refine OpenPartialHomeomorph.MDifferentiable.trans ⟨?_, ?_⟩
      (mdifferentiable_chart x).symm
    · exact (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.mdifferentiable
        (by simp) |>.mdifferentiableOn
    · rw [OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn
        |>.mdifferentiableOn (by simp)
  refine ⟨e, e.isOpenEmbedding hes, contMDiffOn_chart_symm.comp_contMDiff
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff fun q => (hbs q).1,
    fun q => hdiff.mfderiv_bijective (by simp [hes]), by simp [e], ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (hbs q).2

end

end Port

end
