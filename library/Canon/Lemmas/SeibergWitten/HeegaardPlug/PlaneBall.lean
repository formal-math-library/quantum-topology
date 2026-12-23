/-
The equation on balls in the planes outside a plug.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WholePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.ConformalChart
import Canon.Lemmas.SeibergWitten.VortexSurface.DualUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeChart

/-!
# Balls in the planes outside a plug

The linearised equation along a plane outside a plug is the equation of Cauchy and Riemann. So it
can be solved on balls, and its adjoint can be solved up to two fields.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_isSolvablePart_ball`
-/

open Complex MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {σ₀ : ℂ} (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2))

include hσ₀

/-- **The linearised equation on a ball** in a plane outside the plug can be solved in a larger
ball, and its adjoint up to two fields. -/
theorem PlugField.exists_isSolvablePart_ball (hct : closedBall 0 2 ⊆ c.target) (hT : 6 < T)
    (hTi : Irrational T) {f : Fin 2 → ℂ → ℂ} (hf : ∀ i, IsPlaneTest univ (f i))
    (hf0 : LinearIndependent ℝ fun i => ∫ z, f i z) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K r : ℝ, 0 ≤ K ∧ ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {Ω Z' : Set (ℝ × M)}
      {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      IsCurveSetting he u v Ω σ P B d foot R → IsClosed Z' → Z' ⊆ interior Ω →
      (∀ w ∈ ball (0 : ℂ) r, let p := F.backMap (2 + I * σ₀, w)
        p ∈ Z' ∧ σ p.1 p.2 = 0 ∧
          ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
      let E := (fun w => F.backMap (2 + I * σ₀, w)) '' ball 0 R₀
      IsSolvablePart he u v σ P B d foot E Z' K δ ∧
        ∀ q : Fin 2 → ℝ → M → ℍ[ℝ], (∀ i, IsTestField univ (q i) ∧
          ∀ (η : ℝ → M → ℍ[ℝ]) (h : ℂ → ℂ), IsTestField univ η → (∀ z ∈ tsupport (f i),
            let p := F.backMap (2 + I * σ₀, z)
            η p.1 p.2 = derivMap e σ p ((h z).re + (h z).im • imQ (F.field p.2))) →
              curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) = ∫ z, ⟪f i z, h z⟫) →
          IsDualSolvablePart he u v σ P B d foot q E Z' K δ := by
  obtain ⟨κ, hκ, hκw⟩ := F.exists_le_plane hσ₀ hct hT hTi (σ₀ := σ₀)
  obtain ⟨K₀, hK₀, h₀⟩ := F.exists_isSurfaceChart_plane hσ₀ hT (|R₀| + 1)
  have hK₀0 : 0 < K₀ := one_pos.trans_le hK₀
  set r₁ := √((1 + |R₀|) ^ 3 * K₀ ^ 2 / κ)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨K₁, R₁, h₁⟩ := exists_isPlaneSolvable_closedBall |R₀| (div_pos hδ hr₁)
  obtain ⟨K₂, R₂, h₂⟩ := exists_planeAdjoint_near hf hf0 |R₀|
    (div_pos (mul_pos (Real.sqrt_pos.2 hκ) hδ) hK₀0)
  obtain ⟨R₃, hR₃⟩ := (Bornology.isBounded_iUnion.2 fun i =>
    (hf i).hasCompactSupport.isBounded).subset_ball 0
  set r := max (|R₀| + 1) (max (max R₁ R₂ + 1) R₃) with hr
  obtain ⟨K, hK, h⟩ := F.exists_isSurfaceChart_plane hσ₀ hT r
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨max (K ^ 6 * (r₁ * |K₁|)) (K ^ 6 * (K₀ * |K₂|) + K₀ * |K₂|), r,
    le_max_of_le_left (by positivity), fun {e he u v Ω Z' σ P B d foot R} hS hZ' hΩ hZσ => ?_⟩
  have hback (z : ℂ) : (F.backMap (2 + I * σ₀, z)).2 = F.back (z, σ₀.im) := by
    rw [F.backMap_eq]
  obtain ⟨G, hG⟩ : ∃ G, G = fun w => F.backMap (2 + I * σ₀, w) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], E = fun w =>
    reCLM.smulRight 1 + imCLM.smulRight (imQ (F.field (F.back (w, σ₀.im)))) := ⟨_, rfl⟩
  have hEb (z b : ℂ) : E z b = b.re + b.im • imQ (F.field (G z).2) := by
    simp [hE, hG, hback, Algebra.smul_def]
  have hF := h (he := he) fun w hw => (hZσ w hw).2.2
  have hF₀ := h₀ (he := he) fun w hw => (hZσ w (ball_subset_ball (le_max_left _ _) hw)).2.2
  have hκG (z b : ℂ) (h : ℍ[ℝ]) (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G z (1 : ℂ) =
      tangentVector F.frame (G z) h) :
      κ ≤ (1 + ‖z‖) ^ 3 * ‖h + b.re + b.im • imQ (F.field (G z).2)‖ ^ 2 := by
    subst hG
    rw [hback]
    exact hκw z b h hh
  rw [← hG, ← hE] at hF hF₀
  have hZσ (z : ℂ) (hz : z ∈ ball 0 r) : G z ∈ Z' ∧ σ (G z).1 (G z).2 = 0 ∧
      ∀ᶠ x in 𝓝 (G z), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2 := by
    rw [hG]
    exact hZσ z hz
  have h0 (z : ℂ) (hz : z ∈ ball 0 r) := And.intro (hΩ (hZσ z hz).1) (hZσ z hz).2.1
  obtain ⟨k', a, hk, ha, hac, hab⟩ := hF.exists_isCurveChart_of_conformal hS hK h0
    (fun z _ b => rfl) (τ := -1) (by simp) (fun z _ b => by simp) fun z hz b => by
      rw [(hZσ z hz).2.2.self_of_nhds.1, hEb]
  -- the lengths
  have hs (z : ℂ) (hz : z ∈ ball 0 r) : 0 ≤ a z ∧ (z ∈ closedBall 0 |R₀| → a z ≤ K₀ ^ 2) ∧
      ∀ b, ‖k' z b‖ ^ 2 * a z = ‖derivMap e σ (G z) (E z b)‖ ^ 2 ∧
        ‖derivMap e σ (G z) (E z b)‖ ≤ ‖b‖ ∧
        ‖b‖ ^ 2 ≤ (1 + ‖z‖) ^ 3 / κ * (‖derivMap e σ (G z) (E z b)‖ ^ 2 * a z) := by
    obtain ⟨h, hh⟩ : ∃ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G z (1 : ℂ) =
      tangentVector e (G z) h := ⟨_, hF.mfderiv_eq hz 1⟩
    obtain ⟨h1, h2⟩ := hab z hz h hh
    refine ⟨h1 ▸ sq_nonneg _, fun hz0 => ?_, fun b => ⟨(h2 b).1, (h2 b).2.1, ?_⟩⟩
    · have h3 := (hF₀.norm_le z (closedBall_subset_ball (lt_add_one _) hz0) 1 0 h hh).2
      rw [map_zero, add_zero, Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one,
        mul_one] at h3
      rw [h1]
      gcongr
    · obtain ⟨c, hc⟩ := (h2 b).2.2
      have h3 := hκG z c h (hh.trans (by
        simp only [tangentVector, (hZσ z hz).2.2.self_of_nhds.2]
        rfl))
      rw [hc, (hZσ z hz).2.2.self_of_nhds.1, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hGc : ContinuousOn G (ball 0 r) := hF.contMDiffOn.continuousOn
  have hX : closedBall (0 : ℂ) |R₀| ⊆ ball 0 r :=
    closedBall_subset_ball ((lt_add_one _).trans_le (le_max_left _ _))
  have hX₁ : closedBall (0 : ℂ) R₁ ⊆ ball 0 r := closedBall_subset_ball (by
    linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂ + 1) R₃,
      le_max_right (|R₀| + 1) (max (max R₁ R₂ + 1) R₃)])
  have hX₂ : closedBall (0 : ℂ) R₂ ⊆ ball 0 r := closedBall_subset_ball (by
    linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂ + 1) R₃,
      le_max_right (|R₀| + 1) (max (max R₁ R₂ + 1) R₃)])
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hE0 (p : ℝ × M) (hp : p ∈ G '' ball 0 R₀) :
      ∀ᶠ x : ℝ × M in 𝓝 p, σ x.1 x.2 = 0 → x ∈ G '' ball 0 R₀ := by
    obtain ⟨z, hz, rfl⟩ := hp
    exact hF.eventually_mem_image hS h0 (hX (ball_subset_closedBall
      (ball_subset_ball (le_abs_self _) hz))) (isOpen_ball.mem_nhds hz)
  have hZE {Z : Set (ℝ × M)} (hZE : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ G '' ball 0 R₀) (p : ℝ × M)
      (hp : p ∈ Z) (h0 : σ p.1 p.2 = 0) : p ∈ G '' closedBall 0 |R₀| :=
    image_mono ((ball_subset_ball (le_abs_self _)).trans ball_subset_closedBall) (hZE p hp h0)
  rw [← hG]
  intro _
  refine ⟨IsSolvablePart.mono hS hΩ ⟨hE0, fun Z hZ hZZ' hZE' =>
    hk.isSolvable_of_norm_le hS ha hK6 hGc hac (fun z hz => ⟨(hs z hz).1, fun b => ?_⟩)
      (isCompact_closedBall _ _) hX hX₁ hr₁ (fun z hz b => ?_) (c := |K₁|) (δ := δ / r₁)
      (abs_nonneg _) (by positivity) (by simpa only [IsPlaneSolvable, sq_abs] using h₁)
      continuousOn_const continuousOn_const continuousOn_const ⟨hZ, hZZ'.trans hΩ⟩ ⟨hZ', hΩ⟩
      (hZE hZE') fun z hz => (hZσ z (hX₁ hz)).1⟩ (by positivity) (le_max_left _ _) (by positivity)
        (mul_div_cancel₀ _ hr₁.ne').le, fun q hq => ?_⟩
  · have h1 := (hs z hz).2.2 b
    exact h1.1.trans_le (pow_le_pow_left₀ (norm_nonneg _) h1.2.1 2)
  · obtain ⟨h1, h2, h3⟩ := hs z (hX hz)
    have h4 := h2 hz
    rw [(h3 b).1, Real.sq_sqrt (by positivity)]
    refine (h3 b).2.2.trans ?_
    rw [mem_closedBall_zero_iff] at hz
    calc (1 + ‖z‖) ^ 3 / κ * (‖derivMap e σ (G z) (E z b)‖ ^ 2 * a z)
        ≤ (1 + |R₀|) ^ 3 / κ * (‖derivMap e σ (G z) (E z b)‖ ^ 2 * K₀ ^ 2) := by gcongr
      _ = _ := by ring
  · refine IsDualSolvablePart.mono hS hZ' hΩ ⟨hE0, fun Z hZ hZZ' hZE' =>
      ha.isDualSolvable_of_norm_le hk hS hK6 hGc hac (μ := fun z => (1 + ‖z‖) ^ 3 / κ)
        (by fun_prop) (fun z => by positivity) (fun z hz => ⟨(hs z hz).1, fun b =>
          ((hs z hz).2.2 b).2⟩) (isCompact_closedBall _ _) hX hX₂ hK₀0
        (fun z hz => (hs z (hX hz)).2.1 hz) (c := |K₂|) (δ := δ / K₀) (abs_nonneg _) (by positivity)
        (f := f) (fun i => ⟨(hf i).contDiff, (hf i).hasCompactSupport, ?_⟩) (fun g hg hg1 => ?_)
        contDiffOn_const contDiffOn_const contDiffOn_const ⟨hZ, hZZ'.trans hΩ⟩ ⟨hZ', hΩ⟩
        (hZE hZE') (fun z hz => (hZσ z hz).1) (fun i => (hq i).1) fun i η h hη hηh => ?_⟩
      (by positivity) (le_max_right _ _) (by positivity) (mul_div_cancel₀ _ hK₀0.ne').le
    · exact ((subset_iUnion _ i).trans hR₃).trans (ball_subset_ball
        ((le_max_right _ _).trans (le_max_right _ _)))
    · obtain ⟨c, w, hw, hcw, h1⟩ := h₂ g hg hg1
      refine ⟨c, w, hw, by rwa [sq_abs], ?_⟩
      simp only [div_mul_eq_mul_div, integral_div]
      rw [div_le_iff₀ hκ]
      refine h1.trans_eq ?_
      rw [mul_div_assoc, mul_pow, Real.sq_sqrt hκ.le, mul_comm]
    · refine (hq i).2 η h hη fun z hz => ?_
      subst hG
      exact (hηh z hz).trans (by rw [ContinuousLinearMap.comp_apply, hEb])

end SeibergWitten.HeegaardPlug
