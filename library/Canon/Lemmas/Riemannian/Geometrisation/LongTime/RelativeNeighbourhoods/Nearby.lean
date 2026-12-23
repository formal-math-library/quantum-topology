/-
Trajectories of nearby points of bounded curvature stay near a controlled centre.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeNeighbourhoods.Trajectory
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Along
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound

/-!
# Trajectories near a controlled centre

Let `x` be a point near a controlled centre at the present and `Q` a scale large against the bound
of the curvature at the centre.  The trajectory of a point `w` within `A / √Q` of `x` along which
`R ≤ B Q` stays, for the time `A / Q`, within the given window about the centre, up to multiples of
`1 / √Q` and of the surgery scale `h`: where `B Q` is small against `h⁻²` the trajectory avoids the
caps and its distance grows at a bounded rate, and otherwise there are only boundedly many
surgeries in that time, each of which costs `O(h)`.

* `Riemannian.Surgery.History.ScalLEBack.forallBack_avoidsCaps`: low curvature avoids caps.
* `Riemannian.Surgery.History.exists_forallBack_nearby`: the window serves the nearby trajectory.

Route: both cases of `History.exists_forallBack_of_ball` (Kleiner–Lott 70, in the blow-up).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

namespace History

variable {P : SurgeryParams}

/-- A trajectory with curvature below a bound under which caps are avoided avoids them. -/
theorem ScalLEBack.forallBack_avoidsCaps {s b : ℝ}
    (hb : ∀ {S : Stage.{u}} {t : ℝ} {y : S.space.carrier},
      Global.scal (S.metric t) y ≤ b → AvoidsCaps P S t y) :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.ScalLEBack s (fun _ => b) x → H.ForallBack (AvoidsCaps P) s x
  | _, .start _, _, h => fun t ht => hb (h.2 t ⟨(le_max_left _ _).trans ht.1, ht.2⟩)
  | _, .surgery _ _ _, _, h => ⟨fun t ht => hb (h.1 t ht),
      fun hlt _ => forallBack_avoidsCaps hb (h.2.resolve_left hlt.not_ge).2⟩

/-- **Nearby trajectories.** For surgeries of small quality, if `R ≤ B Q` along a point within
`A / √Q` of a point at distance less than `d` from a centre with `R ≤ Q₀ ≤ Q` near it, gradient
bounds above `4 Q` in its window of radius `ρ ≥ d + N / √Q + N (D + 1) h`, where `Θ ≤ D h⁻²`, then
back for the time `A / Q` all that holds in the window holds within `A / √Q` of that trajectory. -/
theorem exists_forallBack_nearby :
    ∃ δ₀ > (0 : ℝ), ∀ C ≥ (0 : ℝ), ∀ A > (0 : ℝ), ∀ B > (0 : ℝ), ∃ N > (0 : ℝ),
      ∀ {P : SurgeryParams} {D : ℝ}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h → Real.exp 4 ≤ P.Θ →
        P.Θ ≤ D / P.h ^ 2 →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      ∀ {Q₀ Q d ρ s : ℝ} {o x w : S.space.carrier}, 0 < Q₀ → Q₀ ≤ Q → 0 ≤ s →
        1 ≤ Q * (1 + s) → s ≤ S.finish → S.finish - A / Q ≤ s →
        x ∈ ball (S.metric S.finish) o d →
        w ∈ ball (S.metric S.finish) x (A / √Q) →
        H.ScalLEBack s (fun _ => B * Q) w → d + N / √Q + N * (D + 1) * P.h ≤ ρ →
        H.ForallBack (fun A u y => (∀ z ∈ ball (A.metric u) y (1 / √Q₀),
            Global.scal (A.metric u) z ≤ Q₀) ∧ AvoidsCaps P A u y ∧
          (A.start < u → ∀ z ∈ ball (A.metric u) y ρ, 4 * Q ≤ Global.scal (A.metric u) z →
            Global.gradInner (A.metric u) (Global.scal (A.metric u)) (Global.scal (A.metric u)) z ≤
              C * Global.scal (A.metric u) z ^ 3)) s o →
        ∀ q : ∀ S' : Stage.{u}, ℝ → S'.space.carrier → Prop,
          H.ForallBack (fun S' u y => ∀ z ∈ ball (S'.metric u) y ρ, q S' u z) s o →
          H.ForallBack (fun S' u y => ∀ z ∈ ball (S'.metric u) y (A / √Q), q S' u z) s w := by
  obtain ⟨δ₁, hδ₁, M, hM, htraj⟩ := exists_forallBack_of_ball.{u}
  obtain ⟨δ₂, hδ₂, c, hc, havoid⟩ := exists_avoidsCaps_of_scal_lt.{u}
  refine ⟨min δ₁ δ₂, by positivity, fun C hC A hA B hB => ?_⟩
  obtain ⟨K, hK, htraj⟩ := htraj C hC
  set b := max B 4 with hb_def
  have hb4 : 4 ≤ b := le_max_right _ _
  have hb : 0 < b := by linarith
  refine ⟨max (2 * A + K * √b * A + 1) (M * (326 * A * b / c + 2)),
    lt_max_of_lt_left (by positivity),
    fun {P D} hδ hδle hh hΘ hΘD S H hH Q₀ Q d ρ s o x w hQ₀ hle hs hQs hsS hsA hx hw hback hρ hwin
      q hq => ?_⟩
  simp only [le_min_iff] at hδle
  set N := max (2 * A + K * √b * A + 1) (M * (326 * A * b / c + 2))
  have hN₁ : 2 * A + K * √b * A + 1 ≤ N := le_max_left _ _
  have hN₂ : M * (326 * A * b / c + 2) ≤ N := le_max_right _ _
  have hQ : 0 < Q := hQ₀.trans_le hle
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  have hD : 0 ≤ D := by
    have := (Real.exp_pos 4).le.trans (hΘ.trans hΘD)
    rw [le_div_iff₀ (pow_pos hh 2), zero_mul] at this
    exact this
  have hQb : Q ≤ b * Q := by nlinarith
  have hback' : H.ScalLEBack s (fun _ => b * Q) w :=
    hback.mono fun _ _ => mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le
  have hQs' : 1 ≤ b * Q * (1 + s) :=
    hQs.trans (mul_le_mul_of_nonneg_right hQb (by linarith))
  have hwin' : H.ForallBack (fun A u y => (∀ z ∈ ball (A.metric u) y (1 / √Q₀),
        Global.scal (A.metric u) z ≤ Q₀) ∧ AvoidsCaps P A u y ∧
      (A.start < u → ∀ z ∈ ball (A.metric u) y ρ, b * Q ≤ Global.scal (A.metric u) z →
        Global.gradInner (A.metric u) (Global.scal (A.metric u)) (Global.scal (A.metric u)) z ≤
          C * Global.scal (A.metric u) z ^ 3)) s o :=
    hwin.imp_valid hH fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, fun hlt z hz hzR =>
      h.2.2 hlt z hz (by nlinarith)⟩
  have hwo : w ∈ ball (S.metric S.finish) o (d + A / √Q) :=
    mem_ball_of_mem_ball_of_mem_ball _ hx ((mem_ball_comm _).1 hw)
  -- the radii
  have hT : S.finish - s ≤ A / Q := by linarith
  have hrate : K * √(b * Q) * (S.finish - s) ≤ K * √b * A / √Q := by
    refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul hb.le,
      show A / Q = A / (√Q * √Q) by rw [Real.mul_self_sqrt hQ.le]]
    field_simp
  have hone : 1 / √(b * Q) ≤ 1 / √Q :=
    one_div_le_one_div_of_le hsQ (Real.sqrt_le_sqrt hQb)
  have hA' : 0 < A / √Q := by positivity
  have hQ' : 0 < 1 / √Q := by positivity
  have hNQ : A / √Q + (K * √b * A / √Q + (A / √Q + 1 / √Q)) ≤ N / √Q := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hsQ.le
  have hNh : 0 ≤ N * (D + 1) * P.h := by positivity
  -- from the window to the balls about the trajectory
  have hstep : ∀ R : ℝ, R + A / √Q ≤ ρ → H.ForallBack (fun S' u y =>
      ∀ z ∈ ball (S'.metric u) y R, ∀ p ∈ ball (S'.metric u) z (A / √Q), q S' u p) s o :=
    fun R hR => hq.imp_valid hH fun S' u y _ _ _ h z hz p hp =>
      h p (ball_subset_ball hR (mem_ball_of_mem_ball_of_mem_ball _ hz ((mem_ball_comm _).1 hp)))
  by_cases hlow : b * Q < c * (P.h ^ 2)⁻¹
  · refine htraj P hδ hδle.1 hh hΘ H hH hQ₀ (hle.trans hQb) hs hQs' hsS hwin' hback' hwo 0
      (.inr ⟨rfl, hback'.forallBack_avoidsCaps fun {S' t y} hy =>
        havoid hδ hδle.2 hh (hy.trans_lt hlow)⟩) ?_ _ (hstep _ ?_) <;>
      rw [zero_mul] <;> linarith
  · -- only boundedly many surgeries, each costing `O(h)`
    have herr : M * P.h * (326 * P.Θ * (S.finish - s) + 2) ≤ N * (D + 1) * P.h := by
      have hTQ : P.Θ * (S.finish - s) ≤ D * (A * b / c) := by
        refine (mul_le_mul hΘD hT (by linarith) (by positivity)).trans ?_
        rw [not_lt, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hh 2)] at hlow
        have h1 : 1 / (P.h ^ 2 * Q) ≤ b / c := by
          rw [div_le_div_iff₀ (mul_pos (pow_pos hh 2) hQ) hc]
          linarith
        calc D / P.h ^ 2 * (A / Q) = D * A * (1 / (P.h ^ 2 * Q)) := by ring
          _ ≤ D * A * (b / c) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hD hA.le)
          _ = D * (A * b / c) := by ring
      calc M * P.h * (326 * P.Θ * (S.finish - s) + 2)
          ≤ M * P.h * ((326 * A * b / c + 2) * (D + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h0 : 0 ≤ 326 * A * b / c := by positivity
            have h1 : 326 * A * b / c = 326 * (A * b / c) := by ring
            nlinarith
        _ = M * (326 * A * b / c + 2) * ((D + 1) * P.h) := by ring
        _ ≤ N * ((D + 1) * P.h) := mul_le_mul_of_nonneg_right hN₂ (by positivity)
        _ = _ := by ring
    refine htraj P hδ hδle.1 hh hΘ H hH hQ₀ (hle.trans hQb) hs hQs' hsS hwin' hback' hwo _
      (.inl rfl) ?_ _ (hstep _ ?_) <;> linarith

end History

end Riemannian.Surgery

end
