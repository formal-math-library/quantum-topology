/-
The scale of a cap near a point against the curvature at the point.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCap
import Canon.Lemmas.Riemannian.Surgery.Existence.CapTrajectory
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapRescaling
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Setting
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapBalls

/-!
# The scale of a cap

A cap that made a point with `R ≤ K V` since then has scale at most a multiple of `K V`.
Conversely, while the cap persists it contains the points at distance `A / √V` from that point, so
`R` there is at most a multiple of its scale.

* `Riemannian.Surgery.History.exists_capScale_le`: the upper bound of the scale.
* `Riemannian.Surgery.History.exists_pullback_bounds`: a persistent cap is bi-Lipschitz to the
  standard cap at its scale.
* `Riemannian.Surgery.History.exists_preimage_of_persist`: it contains the balls about its points.
* `Riemannian.Surgery.BlowUpSequence.CapsPersistAlong`: persistence of given caps along a
  blow-up sequence.
* `Riemannian.Surgery.BlowUpSequence.exists_scale_le_capScale`: the caps near the base points have
  their scale.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery.History

open Coord (Space Form)
open StandardCap (capCoord)

universe u

/-- The scale of the cap that made a point is at most a multiple of any bound of `R` along it. -/
theorem exists_capScale_le :
    ∃ δ₀ > 0, ∃ c' : ℝ, 0 < c' ∧ ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ →
      ∀ {S : Stage.{u}} {H : History S} {w : S.space.carrier} {s Q V : ℝ}, H.IsBubblingOff P →
        0 < Q → H.IsMadeByCap P s Q w → H.ScalLEBack s (fun _ => V) w → Q ≤ c' * V := by
  obtain ⟨δ₀, hδ₀, c, hc, hcap⟩ := exists_le_scal_surgeryCap 1
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), c⁻¹, inv_pos.2 hc,
    fun {P} hδ hle {S H w s Q V} hH hQ hw hV => ?_⟩
  rw [le_min_iff] at hle
  obtain ⟨A, HA, Φ, ψ, hΦ, hwΦ, hA, hψ, z, hz, hzw⟩ :=
    hw.exists_isCapChart hδ (by linarith) hH
  have hV' := hΦ.scalLEBack hH (hA ▸ A.start_lt_finish) hV
  have h1 := hV'.scal_le_of_mem le_rfl (t := s) ⟨hA.le, hA ▸ A.start_lt_finish.le⟩
  have hcl := hψ.close
  rw [family_eq_of_start_le hA.le] at hcl
  have h2 := hcap (A.metric s) ⟨hψ.contMDiffOn, hψ.injOn, hcl⟩ hδ hle.1 hQ z hz
  rw [hzw] at h2
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- **Comparison with the cap.** While `R ≤ B W` in the chart of a cap, for the time `θ / W` at
most and `W (1 + s) ≥ 1`, the metric at the scale of the cap is within a factor of the standard
cap. -/
theorem exists_pullback_bounds (B θ : ℝ) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ 1 → ∀ {S : Stage.{u}} {H : History S}
      {s Q r : ℝ} {ι : Space 3 → S.space.carrier}, H.IsBubblingOff P →
      H.IsCapChart s P.δ Q r ι → 0 < Q → 0 ≤ s → s ≤ S.finish → ∀ {W : ℝ}, 0 < W →
      1 ≤ W * (1 + s) → (S.finish - s) * W ≤ θ →
      (∀ t ∈ Icc s S.finish, ∀ y ∈ Metric.ball (0 : Space 3) r,
        Coord.scal (H.family ι t) y ≤ B * W) →
      ∀ z ∈ Metric.ball (0 : Space 3) r, ∀ v,
        capCoord z v v ≤ N * (Q * pullback (S.metric S.finish) ι z v v) ∧
          Q * pullback (S.metric S.finish) ι z v v ≤ N * capCoord z v v := by
  obtain ⟨N, hN, hbd⟩ := exists_family_bounds.{u} B θ
  refine ⟨N, hN, fun {P} hδ hδ1 {S H s Q r ι} hH hι hQ hs hsf {W} hW hWs hθ hb z hz v => ?_⟩
  have h := hbd hδ hδ1 hH hι hQ hs hW hWs S.finish ⟨hsf, le_rfl⟩ hθ z hz
    (fun t ht => hb t ht z hz) v
  rwa [family_eq_of_start_le S.start_lt_finish.le] at h

/-- A persistent cap contains the ball of radius `d` about the point that it made, where
`√Q d ≤ a`, if its coordinates reach far enough. -/
theorem exists_preimage_of_persist (B θ a : ℝ) :
    ∃ L : ℝ, 1 < L ∧ ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ 1 → ∀ {S : Stage.{u}} {H : History S}
      {s Q r d : ℝ} {ι : Space 3 → S.space.carrier}, H.IsBubblingOff P →
      H.IsCapChart s P.δ Q r ι → L + 1 < r → 0 < Q → 0 ≤ s → s ≤ S.finish → ∀ {W : ℝ}, 0 < W →
      1 ≤ W * (1 + s) → (S.finish - s) * W ≤ θ →
      (∀ t ∈ Icc s S.finish, ∀ y ∈ Metric.ball (0 : Space 3) r,
        Coord.scal (H.family ι t) y ≤ B * W) →
      ∀ {z : Space 3}, ‖z‖ ≤ 1 → √Q * d ≤ a →
      ∀ {y : S.space.carrier}, y ∈ Riemannian.ball (S.metric S.finish) (ι z) d →
        ∃ u, ‖u‖ ≤ L ∧ ι u = y := by
  obtain ⟨N, hN, hbd⟩ := exists_pullback_bounds.{u} B θ
  refine ⟨2 * Real.exp (√N * max a 0 + 1), ?_,
    fun {P} hδ hδ1 {S H s Q r d ι} hH hι hr hQ hs hsf {W} hW hWs hθ hb {z} hz hd {y} hy => ?_⟩
  · linarith [Real.one_le_exp (show 0 ≤ √N * max a 0 + 1 by positivity)]
  have hN0 : 0 < N := one_pos.trans_le hN
  obtain ⟨u, hu, hue⟩ := StandardCap.exists_preimage_of_capCoord_le hι.contMDiffOn hι.injOn
    hι.injective_mfderiv hQ hN0 (a := √N * max a 0 + 1) (by positivity) (d := d)
    (by
      rw [Real.sqrt_mul hN0.le, mul_left_comm, mul_comm d]
      linarith [mul_le_mul_of_nonneg_left (hd.trans (le_max_left a 0)) (Real.sqrt_nonneg N)])
    (fun x hx v => (hbd hδ hδ1 hH hι hQ hs hsf hW hWs hθ hb x hx v).1)
    (by linarith) hz hy
  exact ⟨u, hu, hue⟩

end Riemannian.Surgery.History

namespace Riemannian.Surgery.BlowUpSequence

open Coord (Space)

universe u

variable {ε C κ : ℝ}

/-- The caps of the scales `q k` that made the points `w k` of a blow-up sequence at the times
`s k` persist up to every age below one: in earlier histories in which these points exist and are
that young, the caps have charts of every radius, with `R` at most a multiple of `q k` since. -/
def CapsPersistAlong (B : BlowUpSequence.{u} ε C κ) (s q : ℕ → ℝ)
    (w : ∀ k, (B.S k).space.carrier) : Prop :=
  ∀ θ < 1, ∃ Bd : ℝ, ∀ L : ℝ, ∀ᶠ k in atTop, ∀ ⦃A : Stage.{u}⦄ ⦃HA : History A⦄
    ⦃Φ : OpenPartialHomeomorph (B.S k).space.carrier A.space.carrier⦄,
    History.IsEarlier HA (B.H k) Φ → w k ∈ Φ.source → s k < A.finish →
    (A.finish - s k) * q k ≤ θ →
      ∃ ι : Space 3 → A.space.carrier, HA.IsCapChart (s k) (B.P k).δ (q k) L ι ∧
        Φ (w k) ∈ ι '' Metric.closedBall 0 1 ∧ ∀ t ∈ Icc (s k) A.finish,
          ∀ y ∈ Metric.ball (0 : Space 3) L, Coord.scal (HA.family ι t) y ≤ Bd * q k

/-- **The scales of the caps near the base points** are comparable to those of the base points:
caps younger than the age to which they persist contain these, and older ones have that scale by
their age. -/
theorem exists_scale_le_capScale (B : BlowUpSequence.{u} ε C κ)
    {A K T : ℝ} {w : ∀ k, (B.S k).space.carrier} {s q : ℕ → ℝ} (hV : ∀ k, 0 < B.scale k)
    (hw : ∀ k, w k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k) (A / √(B.scale k)))
    (hs : ∀ k, s k ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish)
    (hK : ∀ k, (B.H k).ScalLEBack (s k) (fun _ => K * B.scale k) (w k))
    (hmade : ∀ k, (B.H k).IsMadeByCap (B.P k) (s k) (q k) (w k)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ k in atTop, B.scale k ≤ M * q k ∧ q k ≤ M * B.scale k := by
  obtain ⟨δ₀, hδ₀, c', hc', hup⟩ := History.exists_capScale_le.{u}
  obtain ⟨θ₁, hθ₁, Bd, hBd⟩ := B.young_caps
  obtain ⟨L, -, hpre⟩ :=
    History.exists_preimage_of_persist.{u} |Bd| (max θ₁ T) (√(c' * |K|) * |A|)
  refine ⟨max (max 1 (c' * |K|)) (max |Bd| (T / θ₁)),
    le_max_of_le_left (le_max_left _ _), ?_⟩
  filter_upwards [hBd (L + 2), B.δ_tendsto.eventually (ge_mem_nhds (lt_min hδ₀ one_pos)),
    B.scal_mul_finish_tendsto.eventually_ge_atTop (T + 1)] with k hk hδ hfin
  rw [le_min_iff] at hδ
  change T + 1 ≤ B.scale k * (B.S k).finish at hfin
  have hq0 : 0 < q k :=
    lt_of_lt_of_le (half_pos (inv_pos.2 (pow_pos (B.h_pos k) 2))) (hmade k).scale_mem.1
  have hVk := hV k
  have hup' : q k ≤ c' * |K| * B.scale k := by
    refine (hup (B.δ_pos k) hδ.1 (B.bubbling k) hq0 (hmade k) (hK k)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_abs_self K) hVk.le) hc'.le
  refine ⟨?_, hup'.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_left _ _)) hVk.le)⟩
  rcases le_or_gt θ₁ (((B.S k).finish - s k) * q k) with hold | hyoung
  · have h1 : (B.S k).finish - s k ≤ T / B.scale k := by linarith [(hs k).1]
    have h2 := mul_le_mul_of_nonneg_right h1 hq0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hVk] at h2
    have h3 := mul_le_mul_of_nonneg_right hold hVk.le
    refine le_trans ?_
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hq0.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ₁]
    linarith
  obtain ⟨ι, hι, ⟨z, hz, hzw⟩, hb⟩ :=
    hk (History.IsEarlier.refl _) (s k) (q k) (w k) (hmade k) hyoung.le
  set W := max (q k) (B.scale k) with hW
  have hW0 : 0 < W := lt_max_of_lt_left hq0
  have hs0 : 0 ≤ s k := (B.bubbling k).nonneg_of_isUnscathed (hK k).isUnscathed
  have hWs : 1 ≤ W * (1 + s k) := by
    have h1 := mul_le_mul_of_nonneg_right (hs k).1 hVk.le
    rw [sub_mul, div_mul_cancel₀ _ hVk.ne'] at h1
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right (q k) (B.scale k))
      (show 0 ≤ 1 + s k by linarith)]
  have hage : ((B.S k).finish - s k) * W ≤ max θ₁ T := by
    rcases max_choice (q k) (B.scale k) with h | h <;> rw [hW, h]
    · exact hyoung.le.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [← le_div_iff₀ hVk]
      linarith [(hs k).1]
  have hb' : ∀ t ∈ Icc (s k) (B.S k).finish, ∀ y ∈ Metric.ball (0 : Space 3) (L + 2),
      Coord.scal ((B.H k).family ι t) y ≤ |Bd| * W := fun t ht y hy =>
    (hb t ht y hy).trans (mul_le_mul (le_abs_self Bd) (le_max_left _ _) hq0.le (abs_nonneg Bd))
  have hd : √(q k) * (A / √(B.scale k)) ≤ √(c' * |K|) * |A| := by
    rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.2 hVk), mul_right_comm _ |A|,
      ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul (Real.sqrt_le_sqrt hup') (le_abs_self A) (by
      have h : _ < ENNReal.ofReal (A / √(B.scale k)) := hw k
      exact le_of_not_gt fun hA => by
        simp [ENNReal.ofReal_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg hA.le (Real.sqrt_nonneg _))] at h)
      (Real.sqrt_nonneg _)
  obtain ⟨v, hv, hvx⟩ := hpre (B.δ_pos k) hδ.2 (B.bubbling k) hι (by linarith) hq0 hs0
    (hs k).2 hW0 hWs hage hb' (mem_closedBall_zero_iff.1 hz) hd
    (show B.x k ∈ _ by rw [hzw]; exact (Riemannian.mem_ball_comm _).1 (hw k))
  have hv' : v ∈ Metric.ball (0 : Space 3) (L + 2) := mem_ball_zero_iff.2 (by linarith)
  have hR := hb (B.S k).finish ⟨(hs k).2, le_rfl⟩ v hv'
  rw [History.family_eq_of_start_le (B.S k).start_lt_finish.le,
    scal_pullback_of_contMDiffOn _ Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv hv',
    hvx] at hR
  exact hR.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self Bd).trans ((le_max_left _ _).trans (le_max_right _ _))) hq0.le)

end Riemannian.Surgery.BlowUpSequence

end
