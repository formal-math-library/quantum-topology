/-
Paths between the contact forms of ellipsoids.
-/
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatFold
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OuterGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereMaps

/-!
# The fold

The segment between the contact forms of the ellipsoids of `n (1 - a)` and `n (1 + b)` on the
three-sphere, one of them moved by a diffeomorphism: energies grow at a smaller rate than the long
orbit.

## Main results

* `SeibergWitten.HeegaardPlug.exists_fold`
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The fold**: a path from the ellipsoid of `n (1 - a)` to that of `n (1 + b)` along which
energies grow by less than the factor `exp (κ (a + b))`. -/
theorem exists_fold : ∃ κ < 1, ∃ θ₀ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₀, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ a ∈ Icc (θ / 2) θ, ∀ b ∈ Icc (θ / 2) θ,
    ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ p ∈ stillBox, G (sphereLine (n * (1 - a)) p) = sphereLine (n * (1 + b)) p) ∧
      ∀ x, IsGrowthAt (𝓡 3) (toricForm (n * (1 - a)))
        (pullback (𝓡 3) (𝓡 3) G (toricForm (n * (1 + b)))) (κ * (a + b)) x := by
  obtain ⟨κ, hκ, θ₁, hθ₁, h⟩ := exists_flatFold
  refine ⟨max κ (4 / 5), max_lt hκ (by norm_num), min θ₁ (1 / 20), by positivity, fun θ hθ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h θ ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
  refine ⟨max n₀ 1, fun n hn a ha b hb => ?_⟩
  obtain ⟨g, hg, hgb, hgr⟩ := hn₀ n ((le_max_left _ _).trans hn) a ha b hb
  have hn0 : (0 : ℝ) < n := by
    have h : 1 ≤ n := (le_max_right _ _).trans hn
    positivity
  have hθ1 : θ < 1 / 20 := hθ.2.trans_le (min_le_right _ _)
  have ha0 : 0 < a := by linarith [ha.1, hθ.1]
  have hb0 : 0 < b := by linarith [hb.1, hθ.1]
  have ha1 : a < 1 / 20 := ha.2.trans_lt hθ1
  have hT : 0 < n * (1 - a) := mul_pos hn0 (by linarith)
  have hT' : 0 < n * (1 + b) := by positivity
  obtain ⟨G, hG, hG'⟩ := hg.exists_diffeomorph hT hT'
  have hbox {p : ℂ × ℝ} (hp : p ∈ stillBox) : ‖p.1‖ < 1 := by
    have h := norm_sub_norm_le p.1 (1 / 2)
    have h2 := mem_ball_iff_norm.1 hp.1
    norm_num at h h2
    linarith
  refine ⟨G, fun p hp => by rw [hG p (hbox hp), hgb p hp], fun x => ?_⟩
  by_cases hx : x ∈ sphereLine (n * (1 - a)) '' (ball 0 1 ×ˢ univ)
  · obtain ⟨p, hp, rfl⟩ := hx
    have hp1 : ‖p.1‖ < 1 := mem_ball_zero_iff.1 hp.1
    have hp2 : ∀ᶠ p' : ℂ × ℝ in 𝓝 p, ‖p'.1‖ < 1 :=
      (continuous_fst.norm.tendsto p).eventually_lt_const hp1
    refine (isGrowthAt_pullback_iff (isLocalDiffeomorphAt_sphereLine hT (by linarith))
      (isSmoothForm_toricForm _) ((isSmoothForm_toricForm _).pullback G.contMDiff)).1 ?_
    refine ((hgr p hp1).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))).congr
      ?_ ?_
    · filter_upwards [hp2] with p' hp' using pullback_toricForm hT (by linarith)
    · filter_upwards [hp2.eventually_nhds] with p' hp'
      have hp'1 := hp'.self_of_nhds
      have hl {S : ℝ} (hS : 0 < S) {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
          MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine S) q :=
        (isLocalDiffeomorphAt_sphereLine hS (by linarith)).mdifferentiableAt (by simp)
      have hg1 := hg.norm_lt_one hT.ne' hT'.ne' hp'1
      have h1 : G ∘ sphereLine (n * (1 - a)) =ᶠ[𝓝 p'] sphereLine (n * (1 + b)) ∘ g := by
        filter_upwards [hp'] with q hq using hG q hq
      rw [pullback_pullback_apply (hl hT hp'1) (G.mdifferentiable (by simp) _), pullback_congr h1,
        ← pullback_pullback_apply (g.mdifferentiable (by simp) _) (hl hT' hg1)]
      have h2 := pullback_toricForm hT' (p := g p') (by linarith)
      exact congrArg (fun η => ContinuousAlternatingMap.compContinuousLinearMap η _) h2
  · have h1 := (isGrowthAt_toricForm hT (T' := n * (1 + b)) (by nlinarith) hx).mono
      (m' := max κ (4 / 5) * (a + b)) ?_
    · refine h1.congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [(hG' x hx).eventually_nhds] with y hy
      rw [pullback_congr hy]
      ext v
      rw [pullback_apply, mfderiv_id]
      rfl
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right κ (4 / 5)) (by linarith))
      rw [div_le_iff₀ hT]
      have h1 : 0 ≤ (n : ℝ) * (a + b) := by positivity
      nlinarith

end SeibergWitten.HeegaardPlug
