/-
Compact parts of a tube about a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatCurvature

/-!
# Compact parts of flat tubes

Flat coordinates of a tube are periodic, up to a rotation. So their bounds on compact parts hold at
all times.

## Main results

* `SeibergWitten.VortexLine.LinearTube.isCompact_setOf_flatBox`: rings in the fibres of a tube.
* `SeibergWitten.VortexLine.LinearTube.exists_forall_dist_flatBox_le`: distances in the fibres.
-/

open Complex Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The points of a tube, up to whole periods. -/
theorem exists_mem_Icc_forall_apply_eq (t : ℝ) :
    ∃ s ∈ Icc 0 T.period, ∀ z : ℂ, ‖z‖ < T.radius → T (s, z) = T (t, z) := by
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico T.period_pos t 0
  exact ⟨t - n • T.period, ⟨hn.1, by simpa using hn.2.le⟩, fun z hz =>
    (T.eq_iff (t - n • T.period, z) (t, z) hz hz).2 ⟨rfl, n, by simp⟩⟩

/-- Parts of a tube are compact. -/
theorem isCompact_setOf_flatBox (ν S₁ S₂ d₁ : ℝ) {d : ℝ} (hd : d < T.radius) :
    IsCompact {p | ∃ b x : ℂ, b.re ∈ Icc S₁ S₂ ∧ ‖x‖ ∈ Icc d₁ d ∧ T.flatBox ν (b, x) = p} := by
  have h1 : IsCompact {z : ℂ | ‖z‖ ∈ Icc d₁ d} := by
    refine (isCompact_closedBall (0 : ℂ) d).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have h2 : ContinuousOn T (Icc 0 T.period ×ˢ {z : ℂ | ‖z‖ ∈ Icc d₁ d}) :=
    T.contMDiffOn.continuousOn.mono fun p hp => hp.2.2.trans_lt hd
  convert (isCompact_Icc (a := S₁) (b := S₂)).prod
    ((isCompact_Icc.prod h1).image_of_continuousOn h2) using 1
  ext p
  refine ⟨?_, fun ⟨h3, ⟨t, z⟩, h4, h5⟩ => ?_⟩
  · rintro ⟨b, x, hb, hx, rfl⟩
    obtain ⟨s, hs, h3⟩ := T.exists_mem_Icc_forall_apply_eq b.im
    have h4 := norm_exp_mul_snd ν (b, x)
    exact ⟨hb, (s, _), ⟨hs, (h4.symm ▸ hx : ‖exp (ν * b.im * I) * x‖ ∈ Icc d₁ d)⟩,
      h3 _ (h4.trans_lt (hx.2.trans_lt hd))⟩
  · have h6 : exp (ν * t * I) * (exp (-(ν * t * I)) * z) = z := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    refine ⟨⟨p.1, t⟩, exp (-(ν * t * I)) * z, h3, ?_, Prod.ext rfl ?_⟩
    · exact ((norm_exp_mul_snd ν (⟨0, t⟩, exp (-(ν * t * I)) * z)).symm.trans (congrArg norm h6)) ▸
        h4.2
    · exact (congrArg (fun w => T (t, w)) h6).trans h5

variable {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}

/-- **Flat coordinates** are Lipschitz in the fibres of a tube. -/
theorem exists_forall_dist_flatBox_le (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ)
    (ν : ℝ) {d : ℝ} (hd : d < T.radius) : ∃ C, ∀ b x x' : ℂ, ‖x‖ ≤ d → ‖x'‖ ≤ d →
      dist ((T.flatBox ν (b, x)).1, κ (T.flatBox ν (b, x)).2)
        ((T.flatBox ν (b, x')).1, κ (T.flatBox ν (b, x')).2) ≤ C * ‖x - x'‖ := by
  have h1 : ContDiffOn ℝ ∞ (fun p => κ (T p)) (Icc 0 T.period ×ˢ closedBall 0 d) :=
    contMDiffOn_iff_contDiffOn.1 (hκ.comp_contMDiffOn (T.contMDiffOn.mono fun p hp =>
      (mem_closedBall_zero_iff.1 hp.2).trans_lt hd))
  obtain ⟨C, hC⟩ := h1.exists_lipschitzOnWith (by simp) ((convex_Icc _ _).prod
    (convex_closedBall _ _)) (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨C, fun b x x' hx hx' => ?_⟩
  obtain ⟨s, hs, h2⟩ := T.exists_mem_Icc_forall_apply_eq b.im
  have h3 {x : ℂ} (hx : ‖x‖ ≤ d) : ‖exp (ν * b.im * I) * x‖ ≤ d :=
    (norm_exp_mul_snd ν (b, x)).trans_le hx
  have h4 := hC.dist_le_mul (s, exp (ν * b.im * I) * x) ⟨hs, mem_closedBall_zero_iff.2 (h3 hx)⟩
    (s, exp (ν * b.im * I) * x') ⟨hs, mem_closedBall_zero_iff.2 (h3 hx')⟩
  rw [h2 _ ((h3 hx).trans_lt hd), h2 _ ((h3 hx').trans_lt hd), Prod.dist_eq (x := (s, _)),
    dist_self, max_eq_right dist_nonneg, dist_eq_norm (E := ℂ), ← mul_sub] at h4
  refine (max_le ((dist_self _).trans_le dist_nonneg) le_rfl).trans (h4.trans_eq ?_)
  rw [norm_exp_mul_snd ν (b, x - x')]

end SeibergWitten.VortexLine.LinearTube
