/-
Ellipsoids with longer and longer orbits.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Fold
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FoldSteps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsEllipsoid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Segment

/-!
# Ellipsoids with longer and longer orbits

The fold leads from each ellipsoid to one with a longer orbit and does not move the box in which the
plug lies. The one-form grows less than the length of the long orbit.

## Main result

* `SeibergWitten.HeegaardPlug.exists_ellipsoids`: a sequence of such ellipsoids.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The still box lies in the region of the long orbit. -/
theorem norm_lt_one_of_mem_stillBox {p : ℂ × ℝ} (hp : p ∈ stillBox) : ‖p.1‖ < 1 := by
  have h := norm_sub_norm_le p.1 (1 / 2)
  have h2 := mem_ball_iff_norm.1 hp.1
  norm_num at h h2
  linarith

theorem isOpen_stillBox : IsOpen stillBox := isOpen_ball.prod isOpen_Ioo

/-- **Ellipsoids with longer and longer orbits**, irrational ones, and diffeomorphisms that fix the
box and lead from each to the next such that the one-forms grow at most as the logarithm of the
length of the long orbit, times a number less than one. -/
theorem exists_ellipsoids :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (κ : ℝ)
      (T : ℕ → ℝ) (E : ∀ k, Ellipsoid o (T k))
      (H : ℕ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      κ < 1 ∧ (∀ k, (6 < T k ∧ Irrational (T k)) ∧ 0 ≤ κ * Real.log (T (k + 1) / T k)) ∧
        Tendsto T atTop atTop ∧ Tendsto (fun k => T (k + 1) / T k) atTop (𝓝 1) ∧
        (∀ k t, (E k).density ((E k).short (t, 0)) = 1) ∧
        (∀ k, ∀ p ∈ stillBox, H k ((E 0).line p) = (E k).line p) ∧
        ∀ k x, IsGrowthAt (𝓡 3) (pullback (𝓡 3) (𝓡 3) (H k) (E k).form)
          (pullback (𝓡 3) (𝓡 3) (H (k + 1)) (E (k + 1)).form)
          (κ * Real.log (T (k + 1) / T k)) x := by
  obtain ⟨κ₁, hκ₁, θ₀, hθ₀, hfold⟩ := exists_fold
  obtain ⟨κ, hκ, hsteps⟩ := exists_steps (max_lt hκ₁ one_pos) hθ₀
  choose! n₀ hn₀ using hfold
  obtain ⟨T, n, θ, a, b, hT, hlim, hquot, h⟩ := hsteps n₀
  obtain ⟨o, C, η, hC, hCb, hE⟩ := exists_ellipsoid
  choose E hline hη hdens hform using fun k => hE (T k) (hT k).1
  have hG (k : ℕ) : ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ p ∈ stillBox, G (sphereLine (T k) p) = sphereLine (T (k + 1)) p) ∧ ∀ x,
        IsGrowthAt (𝓡 3) (toricForm (T k)) (pullback (𝓡 3) (𝓡 3) G (toricForm (T (k + 1))))
          (κ * Real.log (T (k + 1) / T k)) x := by
    obtain ⟨hθ, h1, h2, h3, h4, h5, h6⟩ := h k
    obtain ⟨G, hG, hG'⟩ := hn₀ (θ k) hθ (n k) h1 (a k) h2 (b k) h3
    rw [h4, h5] at hG hG'
    refine ⟨G, hG, fun x => (hG' x).mono (h6.trans' ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hθ.1, h2.1, h3.1])
  choose G hG hgrow using hG
  have hrate (k : ℕ) : 0 ≤ κ * Real.log (T (k + 1) / T k) := by
    obtain ⟨hθ, -, h2, h3, -, -, h6⟩ := h k
    exact h6.trans' (mul_nonneg (le_max_right _ _) (by linarith [hθ.1, h2.1, h3.1]))
  have hloc (k : ℕ) {p : ℂ × ℝ} (hp : p ∈ stillBox) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (sphereLine (T k)) p :=
    isLocalDiffeomorphAt_sphereLine (by linarith [(hT k).1])
      (by linarith [norm_lt_one_of_mem_stillBox hp])
  have hclosed (k : ℕ) : IsClosed (sphereLine (T k) '' C) :=
    (hC.image_of_continuousOn fun p hp =>
      (hloc k (hCb hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hstep (k : ℕ) (x) : IsGrowthAt (𝓡 3) (E k).form
      (pullback (𝓡 3) (𝓡 3) (G k) (E (k + 1)).form) (κ * Real.log (T (k + 1) / T k)) x := by
    by_cases hx : x ∈ sphereLine (T k) '' C
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [← isGrowthAt_pullback_iff (hloc k (hCb hp)) (E k).isSmoothForm
        ((E (k + 1)).isSmoothForm.pullback (G k).contMDiff)]
      refine ((isGrowthAt_pullback_iff (hloc k (hCb hp)) (E k).isSmoothForm (E k).isSmoothForm).2
        ((E k).isGrowthAt_self (by linarith [(E k).density_ge (sphereLine (T k) p)])
          (hrate k))).congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [isOpen_stillBox.eventually_mem (hCb hp)] with q hq
      have h1 : G k ∘ sphereLine (T k) =ᶠ[𝓝 q] sphereLine (T (k + 1)) := by
        filter_upwards [isOpen_stillBox.eventually_mem hq] with q' hq' using hG k q' hq'
      rw [pullback_pullback_apply ((hloc k hq).mdifferentiableAt (by simp))
        ((G k).mdifferentiable (by simp) _), pullback_congr h1, hη _ _ hq, hη _ _ hq]
    · have hx' : G k x ∉ sphereLine (T (k + 1)) '' C := by
        rintro ⟨p, hp, h⟩
        rw [← hG k p (hCb hp)] at h
        exact hx ⟨p, hp, (G k).injective h⟩
      refine (hgrow k x).congr ?_ ?_
      · filter_upwards [(hclosed k).isOpen_compl.eventually_mem hx] with y hy using hform k y hy
      · filter_upwards [(G k).continuous.continuousAt.eventually
          ((hclosed (k + 1)).isOpen_compl.eventually_mem hx')] with y hy
        exact congrArg (fun η => ContinuousAlternatingMap.compContinuousLinearMap η _)
          (hform (k + 1) _ hy)
  let H (k : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Nat.rec (Diffeomorph.refl (𝓡 3) _ ∞) (fun k H => H.trans (G k)) k
  have hH (k : ℕ) (x) : H (k + 1) x = G k (H k x) := rfl
  refine ⟨o, κ, T, E, H, hκ, fun k => ⟨hT k, hrate k⟩, hlim, hquot, hdens, fun k p hp => ?_,
    fun k x => ?_⟩
  · induction k with
    | zero => rfl
    | succ k ih =>
      have hp1 := norm_lt_one_of_mem_stillBox hp
      rw [hH, ih, hline k p hp1, hline (k + 1) p hp1, hG k p hp]
  · have h1 : pullback (𝓡 3) (𝓡 3) (H (k + 1)) (E (k + 1)).form =
        pullback (𝓡 3) (𝓡 3) (H k) (pullback (𝓡 3) (𝓡 3) (G k) (E (k + 1)).form) := by
      funext y
      rw [pullback_pullback_apply ((H k).mdifferentiable (by simp) _)
        ((G k).mdifferentiable (by simp) _)]
      rfl
    rw [h1, isGrowthAt_pullback_iff ((H k).isLocalDiffeomorph x) (E k).isSmoothForm
      ((E (k + 1)).isSmoothForm.pullback (G k).contMDiff)]
    exact hstep k _

end SeibergWitten.HeegaardPlug
