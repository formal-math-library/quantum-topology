/-
Balls in oriented manifolds, in given local coordinates.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Oriented balls in local coordinates

* `Manifold.exists_ball_coordinates`: near a point with local coordinates there is an embedded
  ball of Euclidean space that preserves the orientation and is linear in the coordinates.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Near a point with local coordinates `g` there is an embedded ball of `ℝ^(n + 1)`, of any radius
`R`, that preserves the orientation and is linear in the coordinates. -/
theorem exists_ball_coordinates (hE : Module.finrank ℝ E = n + 1) (o : Manifold.Orientation I M)
    {g : M → E} {x : M} (hg : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ g x) {O : Set M} (hO : O ∈ 𝓝 x)
    {R : ℝ} (hR : 0 < R) :
    ∃ (L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E) (i : EuclideanSpace ℝ (Fin (n + 1)) → M),
      i 0 = x ∧ InjOn i (ball 0 R) ∧ ∀ z ∈ ball 0 R, i z ∈ O ∧ g (i z) = g x + L z ∧
        IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ i z ∧
          (Manifold.Orientation.euclidean (n + 1)).PreservesAt o i z := by
  let Φ := hg.localInverse
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E := .ofFinrankEq (by simp [hE])
  have hx : Φ (g x) = x := hg.localInverse_left_inv hg.localInverse_mem_target
  have hO' : ∀ᶠ z in 𝓝 0, g x + e z ∈ Φ.source ∩ Φ ⁻¹' O := by
    have hc : Tendsto (fun z => g x + e z) (𝓝 0) (𝓝 (g x)) :=
      (e.continuous.const_add (g x)).tendsto' 0 _ (by simp)
    refine hc.eventually (inter_mem (Φ.open_source.mem_nhds hg.localInverse_mem_source) ?_)
    exact hg.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hx.symm ▸ hO)
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 hO'
  let A := (ContinuousLinearEquiv.smulLeft (Units.mk0 (r / R) (by positivity))).trans e
  let j : EuclideanSpace ℝ (Fin (n + 1)) → M := fun z => Φ (g x + A z)
  have hA : IsLocalDiffeomorph (𝓡 (n + 1)) 𝓘(ℝ, E) ∞ fun z => g x + A z :=
    (A.toDiffeomorph.trans ⟨Equiv.addLeft (g x), (contDiff_const.add contDiff_id).contMDiff,
      (contDiff_const.add contDiff_id).contMDiff⟩).isLocalDiffeomorph
  have hj : ∀ z ∈ ball 0 R, j z ∈ O ∧ g (j z) = g x + A z ∧
      IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ j z := fun z hz => by
    have hz' : g x + A z ∈ Φ.source ∩ Φ ⁻¹' O := h ((r / R) • z) (by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hR]
      exact mul_lt_mul_of_pos_left hz hr)
    exact ⟨hz'.2, hg.localInverse_right_inv hz'.1,
      (hA z).comp _ _ (Φ.isLocalDiffeomorphAt _ _ _ hz'.1)⟩
  obtain ⟨S, hS⟩ : ∃ S : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (Orientation.euclidean (n + 1)).PreservesAt o (j ∘ S) 0 := by
    have h0 := (hj 0 (mem_ball_self hR)).2.2
    rcases Orientation.preservesAt_or_neg (Orientation.euclidean (n + 1)) o
      (h0.mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
    · exact ⟨.refl ℝ _, h1⟩
    · let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
      let S := (Submodule.span ℝ {v})ᗮ.reflection
      have hS := Orientation.euclidean_reverses_reflection v (by simp [v]) 0
      have hS0 : S 0 = 0 := map_zero S
      refine ⟨S, Orientation.PreservesAt.comp (hS0.symm ▸ h1.of_neg_right) hS
        (hS0.symm ▸ h0.mdifferentiableAt (by simp))
        (S.toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiable (by simp) 0)⟩
  have hi : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, S z ∈ ball 0 R := fun z hz => by
    simpa using hz
  have hd : ∀ z ∈ ball 0 R, IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ (j ∘ S) z := fun z hz =>
    (S.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hj _ (hi z hz)).2.2
  refine ⟨S.toContinuousLinearEquiv.trans A, j ∘ S, by simp [j, hx], fun z hz w hw hzw => ?_,
    fun z hz => ⟨(hj _ (hi z hz)).1, (hj _ (hi z hz)).2.1, hd z hz, hS.of_isPreconnected
      (convex_ball 0 R).isPreconnected (fun w hw => (hd w hw).contMDiffAt.of_le (by simp))
      (fun w hw => ((hd w hw).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (mem_ball_self hR) hz⟩⟩
  have h1 := (hj _ (hi z hz)).2.1
  have h2 := (hj _ (hi w hw)).2.1
  exact S.injective (A.injective (add_left_cancel (h1.symm.trans ((congrArg g hzw).trans h2))))

end Manifold

end
