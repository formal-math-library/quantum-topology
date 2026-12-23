import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Lowered
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses

/-!
# The gap value of a body that no class leaves

Let a sheet have a lift about a body and no trivial circle on its edge. If on some connected part
of the body off the sheet no class of the body dies, the value of the lift there is a gap value: no
level beyond it, seen from it, beats its part of the edge, so that the sheet may be swapped off the
body at this value.

## Main results

* `Canon.Sutured.Piece.IsBody.not_isUpperLevel`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {P : Piece SphereThree} {k θ : SphereThree → ℝ} {φ : SphereThree → ℂ}

/-- Where no class of the body dies on the part off the sheet at `x₀`, no level beyond `θ x₀` is an
upper level as seen from it. -/
theorem Piece.IsBody.not_isUpperLevel (hk : P.IsBody k)
    (hns : IsEmpty ({x | k x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hφ : P.IsSheet φ) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {a : ℝ} (ha : 0 < a)
    (hlift : ∀ x, -a ≤ k x → φ x = Complex.exp (θ x * Complex.I))
    (htr : ∀ x, k x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x))
    (hess : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {x | k x = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) (P.sheet φ))
    (hmeet : ∀ x, 0 ≤ k x → φ x = 1 →
      (connectedComponentIn {y | 0 ≤ k y ∧ φ y = 1} x ∩ {y | k y = 0}).Nonempty)
    {x₀ : SphereThree} (hx₀ : 0 ≤ k x₀) (hne : φ x₀ ≠ 1)
    (hnot : ¬ IsLowered k (connectedComponentIn {y | 0 ≤ k y ∧ φ y ≠ 1} x₀))
    {s : ℝ} (hs : |s| = 1) {n : ℤ} (hn : s * (2 * π * n) < s * θ x₀) :
    ¬ IsUpperLevel k θ s (2 * π * n) := by
  intro hup
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hturn : ∀ x, -a ≤ k x → (φ x = 1 ↔ ∃ m : ℤ, θ x = 2 * π * m) := fun x hx => by
    rw [hlift x hx, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by simpa [mul_comm, mul_left_comm] using congrArg Complex.im hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; push_cast; ring⟩
  have hbody : ∀ {x}, 0 ≤ k x → -a ≤ k x := fun h => by linarith
  have hone : ∀ {x}, 0 ≤ k x → θ x = 2 * π * n → φ x = 1 := fun h e =>
    (hturn _ (hbody h)).2 ⟨n, e⟩
  have hlow := isLowered_of_isUpperLevel (hk.isStage hns) hk.isConnected_edge hθ hs
    (fun x hx he h0 => hφ.regular x (le_of_lt (show 0 < P.height x from hk.subset hx)) (hone hx he)
      ?_)
    (fun x hx he => htr x hx (hone hx.ge he)) ?_
    (fun f hf hfS hinj hfL => hess f hf hfS hinj fun z hz => ?_) hup hx₀ hn.le
  · -- no class dies on the part at `x₀`
    obtain ⟨g, hg, hl, hno⟩ := hlow
    refine hnot ⟨g, hg, hl.mono ?_, hno⟩
    have hsub := connectedComponentIn_subset {y | 0 ≤ k y ∧ φ y ≠ 1} x₀
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show x₀ ∈ {y | 0 ≤ k y ∧ φ y ≠ 1} from ⟨hx₀, hne⟩)) fun y hy =>
      ⟨(hsub hy).1, show s * (2 * π * n) ≤ s * θ y from le_of_not_gt fun hlt => ?_⟩
    obtain ⟨w, hw, hwc⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
      (mem_connectedComponentIn (show x₀ ∈ {y | 0 ≤ k y ∧ φ y ≠ 1} from ⟨hx₀, hne⟩))
      (continuous_const.mul hθ.continuous).continuousOn ⟨hlt.le, hn.le⟩
    exact (hsub hw).2 (hone (hsub hw).1 (mul_left_cancel₀ (fun h => by simp [h] at hs) hwc))
  · -- the differential of the imaginary part at the level
    have hnear : (fun y => (φ y).im) =ᶠ[𝓝 x] fun y => Real.sin (θ y) := by
      filter_upwards [(isOpen_lt continuous_const hk.isCompactSide.contMDiff.continuous).mem_nhds
        (show -a < k x by linarith)] with y hy
      simp [hlift y hy.le, Complex.exp_ofReal_mul_I_im]
    rw [hnear.mfderiv_eq, show (fun y => Real.sin (θ y)) = Real.sin ∘ θ from rfl,
      ((Real.hasDerivAt_sin (θ x)).hasFDerivAt.hasMFDerivAt.comp x
        ((hθ x).mdifferentiableAt hd0).hasMFDerivAt).mfderiv, h0]
    exact ContinuousLinearMap.comp_zero _
  · -- the components of the level meet the edge
    intro x hx he
    obtain ⟨z, hz, hz0⟩ := hmeet x hx (hone hx he)
    refine ⟨z, ?_, hz0⟩
    have hsub := connectedComponentIn_subset {y | 0 ≤ k y ∧ φ y = 1} x
    have hxC := mem_connectedComponentIn (show x ∈ {y | 0 ≤ k y ∧ φ y = 1} from ⟨hx, hone hx he⟩)
    refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (F := {y | 0 ≤ k y} ∩ {y | θ y = 2 * π * n}) hxC fun y hy => ⟨(hsub hy).1, ?_⟩) hz
    show θ y = 2 * π * n
    obtain ⟨m, hm⟩ := (hturn y (hbody (hsub hy).1)).1 (hsub hy).2
    by_contra hne'
    have hmn : (m : ℝ) + 1 ≤ n ∨ (n : ℝ) + 1 ≤ m := by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [.inl (by exact_mod_cast h), absurd hm hne', .inr (by exact_mod_cast h)]
    obtain ⟨w, hw, hwc⟩ : ∃ w ∈ connectedComponentIn {y | 0 ≤ k y ∧ φ y = 1} x,
        θ w = 2 * π * n + π ∨ θ w = 2 * π * n - π := by
      rcases hmn with h | h
      · obtain ⟨w, hw, hwc⟩ := isPreconnected_connectedComponentIn.intermediate_value hy hxC
          hθ.continuous.continuousOn
          (show 2 * π * n - π ∈ Icc (θ y) (θ x) from ⟨by nlinarith [pi_pos], by linarith [pi_pos]⟩)
        exact ⟨w, hw, .inr hwc⟩
      · obtain ⟨w, hw, hwc⟩ := isPreconnected_connectedComponentIn.intermediate_value hxC hy
          hθ.continuous.continuousOn
          (show 2 * π * n + π ∈ Icc (θ x) (θ y) from ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩)
        exact ⟨w, hw, .inl hwc⟩
    obtain ⟨j, hj⟩ := (hturn w (hbody (hsub hw).1)).1 (hsub hw).2
    rcases hwc with hwc | hwc
    · have : (2 * n + 1 : ℤ) = 2 * j := by
        exact_mod_cast (show (2 * n + 1 : ℝ) = 2 * j by rw [hj] at hwc; nlinarith [pi_pos])
      omega
    · have : (2 * n - 1 : ℤ) = 2 * j := by
        exact_mod_cast (show (2 * n - 1 : ℝ) = 2 * j by rw [hj] at hwc; nlinarith [pi_pos])
      omega
  · have h0 : k (f z) = 0 := hfS (sphere_subset_closedBall hz)
    exact ⟨le_of_lt (show 0 < P.height (f z) from hk.subset h0.ge), hone h0.ge (hfL hz)⟩

end Canon.Sutured

end
