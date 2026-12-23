/-
The tip of a turn of the box: its velocity, and the turning point of the diagram.
-/
import Canon.Lemmas.Skein.BigonWallPicture.Turn
import Canon.Lemmas.Tangle.NodeOfCurves

/-!
# The tip of a turn

The turn `Skein.Bigon.turnPt e₀ e₁ z₀ m` from the leg over `e₀` to the leg over `e₁` has its tip
at the parameter `0`, at the level `z₀`.  Away from the faces of the box the first coordinate of
its velocity there is `deriv boxSigmoid ((e₀.1 + e₁.1) / 2) * (e₁.1 - e₀.1)`
(`Skein.Bigon.deriv_turnPt_zero_fst`), which is not zero when the two legs are different
(`Skein.Bigon.deriv_turnPt_zero_fst_ne_zero`).  Hence a tangle which is the turn near the tip
has a turning point of its diagram there (`Skein.Bigon.exists_isTurn_of_turn`): a cup for
`0 < m`, a cap for `m < 0`.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Bigon

variable {a c : ℕ} {e₀ e₁ : ℝ × ℝ} {z₀ m : ℝ}

/-- The first coordinate of the velocity of a turn at its tip, away from the faces of the
box. -/
theorem deriv_turnPt_zero_fst (e₀ e₁ : ℝ × ℝ) (m : ℝ) (hc : boxCut z₀ = 0) :
    (deriv (turnPt e₀ e₁ z₀ m) 0).1 =
      deriv boxSigmoid ((e₀.1 + e₁.1) / 2) * (e₁.1 - e₀.1) := by
  have hz : HasDerivAt (fun τ : ℝ => z₀ + m * τ ^ 2) 0 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul m).const_add z₀
    simpa using h
  have hcut : HasDerivAt (fun τ : ℝ => boxCut (z₀ + m * τ ^ 2)) 0 0 := by
    have h1 : HasDerivAt boxCut (deriv boxCut z₀) (z₀ + m * (0 : ℝ) ^ 2) := by
      have h2 : z₀ + m * (0 : ℝ) ^ 2 = z₀ := by ring
      rw [h2]
      exact (contDiff_boxCut.differentiable (by simp) z₀).hasDerivAt
    have h3 := h1.comp 0 hz
    rwa [mul_zero] at h3
  have hθ : HasDerivAt (fun τ : ℝ => Real.smoothTransition ((τ + 1) / 2)) 1 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => (τ + 1) / 2) (1 / 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2
    have h2 : HasDerivAt Real.smoothTransition 2 (((0 : ℝ) + 1) / 2) := by
      have h3 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
      rw [h3]
      exact Real.smoothTransition_hasDerivAt_half
    have h4 := h2.comp 0 h1
    have h5 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rwa [h5] at h4
  have hθ0 : Real.smoothTransition (((0 : ℝ) + 1) / 2) = 1 / 2 := by
    have h3 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
    rw [h3, Real.smoothTransition_half]
  have hA : HasDerivAt
      (fun τ : ℝ => boxSigmoid (e₀.1 + Real.smoothTransition ((τ + 1) / 2) * (e₁.1 - e₀.1)))
      (deriv boxSigmoid ((e₀.1 + e₁.1) / 2) * (e₁.1 - e₀.1)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => e₀.1 + Real.smoothTransition ((τ + 1) / 2) * (e₁.1 - e₀.1))
        (1 * (e₁.1 - e₀.1)) 0 := (hθ.mul_const _).const_add _
    have h2 : e₀.1 + Real.smoothTransition (((0 : ℝ) + 1) / 2) * (e₁.1 - e₀.1) =
        (e₀.1 + e₁.1) / 2 := by
      rw [hθ0]
      ring
    have h3 : HasDerivAt boxSigmoid (deriv boxSigmoid ((e₀.1 + e₁.1) / 2))
        (e₀.1 + Real.smoothTransition (((0 : ℝ) + 1) / 2) * (e₁.1 - e₀.1)) := by
      rw [h2]
      exact (contDiff_boxSigmoid.differentiable (by simp) _).hasDerivAt
    have h4 := h3.comp 0 h1
    rwa [one_mul] at h4
  have hB : DifferentiableAt ℝ
      (fun τ : ℝ => boxSigmoid (e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2))) 0 :=
    ((contDiff_boxSigmoid.differentiable (by simp) _).comp 0
      ((hθ.mul_const _).const_add _).differentiableAt)
  have hx : HasDerivAt (fun τ : ℝ => (turnPt e₀ e₁ z₀ m τ).1)
      (deriv boxSigmoid ((e₀.1 + e₁.1) / 2) * (e₁.1 - e₀.1)) 0 := by
    have h2 : boxCut (z₀ + m * (0 : ℝ) ^ 2) = 0 := by
      have h3 : z₀ + m * (0 : ℝ) ^ 2 = z₀ := by ring
      rw [h3, hc]
    have h1 : HasDerivAt (fun τ : ℝ => (1 - boxCut (z₀ + m * τ ^ 2)) *
          boxSigmoid (e₀.1 + Real.smoothTransition ((τ + 1) / 2) * (e₁.1 - e₀.1)) +
        boxCut (z₀ + m * τ ^ 2) *
          boxSigmoid (e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2)))
        ((0 - 0) * boxSigmoid (e₀.1 + Real.smoothTransition (((0 : ℝ) + 1) / 2) * (e₁.1 - e₀.1)) +
          (1 - boxCut (z₀ + m * (0 : ℝ) ^ 2)) *
            (deriv boxSigmoid ((e₀.1 + e₁.1) / 2) * (e₁.1 - e₀.1)) +
          (0 * boxSigmoid (e₀.2 + Real.smoothTransition (((0 : ℝ) + 1) / 2) * (e₁.2 - e₀.2)) +
            boxCut (z₀ + m * (0 : ℝ) ^ 2) * deriv (fun τ : ℝ =>
              boxSigmoid (e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2))) 0)) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcut).mul hA).add (hcut.mul hB.hasDerivAt)
    rw [h2] at h1
    have e2 : (0 - 0) * boxSigmoid (e₀.1 + Real.smoothTransition (((0 : ℝ) + 1) / 2) *
          (e₁.1 - e₀.1)) + (1 - 0) * (deriv boxSigmoid ((e₀.1 + e₁.1) / 2) * (e₁.1 - e₀.1)) +
        (0 * boxSigmoid (e₀.2 + Real.smoothTransition (((0 : ℝ) + 1) / 2) * (e₁.2 - e₀.2)) +
          0 * deriv (fun τ : ℝ =>
            boxSigmoid (e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2))) 0) =
        deriv boxSigmoid ((e₀.1 + e₁.1) / 2) * (e₁.1 - e₀.1) := by ring
    rw [e2] at h1
    exact h1
  have hd : HasDerivAt (fun τ : ℝ => (turnPt e₀ e₁ z₀ m τ).1) (deriv (turnPt e₀ e₁ z₀ m) 0).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0
      ((contDiff_turnPt e₀ e₁ z₀ m).differentiable (by simp) 0).hasDerivAt
  exact hd.unique hx

/-- Away from the faces of the box a turn between two different legs is not vertical at its
tip. -/
theorem deriv_turnPt_zero_fst_ne_zero (m : ℝ) (he : e₀.1 ≠ e₁.1) (hc : boxCut z₀ = 0) :
    (deriv (turnPt e₀ e₁ z₀ m) 0).1 ≠ 0 := by
  rw [deriv_turnPt_zero_fst e₀ e₁ m hc]
  exact mul_ne_zero (deriv_boxSigmoid_pos _).ne' (sub_ne_zero.2 (Ne.symm he))

/-- **The tip of a turn is a turning point of the diagram.**  A tangle which contains the turn
near its tip and is, near the tip, contained in the turn, with no other point over the point of
the plane under the tip, has there a turning point of its diagram: a minimum of the height (a
cup) for `0 < m`, a maximum (a cap) for `m < 0`. -/
theorem exists_isTurn_of_turn {T : TangleB a c} (hm : m ≠ 0) (he : e₀.1 ≠ e₁.1)
    (hz₀ : z₀ ∈ Icc (1 / 9 : ℝ) (8 / 9)) (hT : z₀ < T.height)
    (hmem : ∀ᶠ τ in 𝓝 0, turnPt e₀ e₁ z₀ m τ ∈ T.carrier)
    (hloc : ∃ U ∈ 𝓝 (turnPt e₀ e₁ z₀ m 0), T.carrier ∩ U ⊆ turn e₀ e₁ z₀ m)
    (huniq : ∀ q ∈ T.carrier, q.1 = (turnPt e₀ e₁ z₀ m 0).1 → q.2.2 = z₀ →
      q = turnPt e₀ e₁ z₀ m 0) :
    ∃ s, T.IsTurn ((turnPt e₀ e₁ z₀ m 0).1, z₀) (decide (m < 0)) s := by
  have hz0 : (turnPt e₀ e₁ z₀ m 0).2.2 = z₀ := by
    rw [turnPt_height]
    ring
  have hproj : TangleB.proj (turnPt e₀ e₁ z₀ m 0) = ((turnPt e₀ e₁ z₀ m 0).1, z₀) := by
    rw [TangleB.proj, hz0]
  rw [← hproj]
  refine TangleB.exists_isTurn_of_parabola (contDiff_turnPt e₀ e₁ z₀ m) (fun τ => rfl) hm
    (deriv_turnPt_zero_fst_ne_zero m he (boxCut_of_mem hz₀)) (by linarith [hz₀.1]) hT ?_ ?_
  · obtain ⟨U, hU, hUs⟩ := hloc
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hmem
    have hpos : 0 < |m| * δ ^ 2 := mul_pos (abs_pos.2 hm) (pow_pos hδ 2)
    have hlev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (turnPt e₀ e₁ z₀ m 0), |p.2.2 - z₀| < |m| * δ ^ 2 := by
      have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) (turnPt e₀ e₁ z₀ m 0) :=
        (continuous_snd.comp continuous_snd).continuousAt
      have h1 := hcont.eventually (Metric.ball_mem_nhds _ hpos)
      filter_upwards [h1] with p hp
      rwa [Real.dist_eq, hz0] at hp
    filter_upwards [hU, hlev] with p hpU hp
    refine ⟨fun hpc => hUs ⟨hpc, hpU⟩, ?_⟩
    rintro ⟨τ, rfl⟩
    refine hδs ?_
    rw [turnPt_height, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg τ)] at hp
    have h3 : τ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left hp (abs_nonneg m)
    rw [Real.dist_eq, sub_zero]
    exact abs_lt_of_sq_lt_sq h3 hδ.le
  · intro p hp hpp
    have h1 := Prod.ext_iff.1 hpp
    exact huniq p hp h1.1 (h1.2.trans hz0)

end Skein.Bigon
