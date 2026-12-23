/-
The tangent of the half-line of a broken solution.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEndReversed

/-!
# The tangent of a half-line of solutions

A solution glued with a trajectory at its late end moves, as the neck grows, by minus twice the
velocity of the trajectory cut off before the neck, up to an exponentially small multiple of the
growth.  Up to such an error that velocity is the kernel vector of the linearisation at the glued
solution on which the moved bordering function is one.  So a reading falls along the half-line
where it is positive on that vector and rises where it is negative there.  With the trajectory
first the directions are the opposite ones.

* `FarTopology.InstantonClosed.exists_norm_preglue_tangent_le`: the tangent of the spliced paths.
* `FarTopology.InstantonClosed.exists_velocity_nearlyKernel`: the cut-off velocity.
* `FarTopology.InstantonClosed.eventually_reading_gluedEnd`,
  `FarTopology.InstantonClosed.eventually_reading_gluedEnd_reversed`: the direction of the reading.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]
  {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {A₁ : S →ₗ[ℝ] H} {b : H} {p d p' d' : ℝ → H} {C δ : ℝ}

/-- **The tangent of the spliced paths**: as the length grows they move by minus twice the cut-off
velocity of the second piece, up to an exponentially small error and one of higher order. -/
theorem exists_norm_preglue_tangent_le (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ)
    (hu : UniformContinuous d') :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ ε > 0, ∃ η > 0, ∀ T T' s, 2 ≤ T → T ≤ T' → T' ≤ T + η →
      ‖preglue b p p' T' (s - T') - preglue b p p' T (s - T) +
          (2 * (T' - T)) • ((1 - spliceCutOff (s - T)) • d' (s - 2 * T))‖ ≤
        (N * Real.exp (-δ * T) + ε) * (T' - T) := by
  obtain ⟨D, hD, hder, hcut, -, hzero⟩ := exists_spliceCutOff_bounds
  obtain ⟨K, hK, hneck⟩ := exists_neck_bounds hp hp' hδ
  have hC := hp.nonneg
  have hd' : ∀ s, HasDerivAt p' (d' s) s := fun s => by
    simpa [Function.comp_def] using (hp'.hasDerivAt (-s)).scomp s (hasDerivAt_neg s)
  have hd'C : ∀ s, ‖d' s‖ ≤ C := fun s => by simpa using hp'.norm_velocity_le (-s)
  refine ⟨2 * D * K, by positivity, fun ε hε => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.1 hu (ε / 4) (by positivity)
  refine ⟨min (η₀ / 4) (ε / (4 * D * C + 1)), lt_min (by positivity) (by positivity),
    fun T T' s hT hle hle' => ?_⟩
  set u := (1 - spliceCutOff (s - T)) • d' (s - 2 * T) with hudef
  have hh : ∀ τ, HasDerivAt (fun τ => preglue b p p' τ (s - τ) + (2 * (τ - T)) • u)
      (-(deriv spliceCutOff (s - τ)) • (p s - p' (s - 2 * τ)) +
        (1 - spliceCutOff (s - τ)) • ((-2 : ℝ) • d' (s - 2 * τ)) + (2 : ℝ) • u) τ := fun τ => by
    have h1 : HasDerivAt (fun τ => spliceCutOff (s - τ)) (-(deriv spliceCutOff (s - τ))) τ := by
      simpa [Function.comp_def] using (contDiff_spliceCutOff.differentiable (by simp)
        (s - τ)).hasDerivAt.comp τ ((hasDerivAt_id τ).const_sub s)
    have h2 : HasDerivAt (fun τ => p' (s - 2 * τ)) ((-2 : ℝ) • d' (s - 2 * τ)) τ := by
      simpa [Function.comp_def] using (hd' (s - 2 * τ)).scomp τ
        (((hasDerivAt_id τ).const_mul (2 : ℝ)).const_sub s)
    have h3 : HasDerivAt (fun τ => (2 * (τ - T)) • u) ((2 : ℝ) • u) τ := by
      simpa using (((hasDerivAt_id τ).sub_const T).const_mul (2 : ℝ)).smul_const u
    have e : (fun τ => preglue b p p' τ (s - τ)) =
        fun τ => spliceCutOff (s - τ) • (p s - p' (s - 2 * τ)) + p' (s - 2 * τ) := by
      funext τ
      rw [preglue_eq, sub_add_cancel, show s - τ - τ = s - 2 * τ by ring]
      module
    refine HasDerivAt.add ?_ h3
    rw [e]
    refine ((h1.smul ((hasDerivAt_const τ (p s)).sub h2)).add h2).congr_deriv ?_
    simp only [Pi.sub_apply, zero_sub]
    module
  have hbound : ∀ τ ∈ Icc T T',
      ‖-(deriv spliceCutOff (s - τ)) • (p s - p' (s - 2 * τ)) +
        (1 - spliceCutOff (s - τ)) • ((-2 : ℝ) • d' (s - 2 * τ)) + (2 : ℝ) • u‖ ≤
        2 * D * K * Real.exp (-δ * T) + ε := fun τ hτ => by
    rw [show -(deriv spliceCutOff (s - τ)) • (p s - p' (s - 2 * τ)) +
        (1 - spliceCutOff (s - τ)) • ((-2 : ℝ) • d' (s - 2 * τ)) + (2 : ℝ) • u =
      -(deriv spliceCutOff (s - τ)) • (p s - p' (s - 2 * τ)) +
        (-2 : ℝ) • ((spliceCutOff (s - T) - spliceCutOff (s - τ)) • d' (s - 2 * τ) +
          (1 - spliceCutOff (s - T)) • (d' (s - 2 * τ) - d' (s - 2 * T))) by
        rw [hudef]; module]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      rcases le_or_gt 1 |s - τ| with h | h
      · rw [hzero _ h, abs_zero, zero_mul]
        positivity
      · obtain ⟨⟨e1, e2, -⟩, -⟩ := hneck T τ τ (s - τ) (s - τ) (by linarith) hτ.1 hτ.1 h.le h.le
        rw [sub_add_cancel] at e1
        rw [show s - τ - τ = s - 2 * τ by ring] at e2
        rw [mul_assoc (2 * D), mul_comm 2 D, mul_assoc D]
        refine mul_le_mul (hder _) ?_ (norm_nonneg _) hD
        have e3 := norm_sub_le_norm_sub_add_norm_sub (p s) b (p' (s - 2 * τ))
        rw [norm_sub_rev b] at e3
        linarith
    · have hτT : |T - τ| ≤ min (η₀ / 4) (ε / (4 * D * C + 1)) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.1])]
        linarith [hτ.2]
      have e1 : ‖(spliceCutOff (s - T) - spliceCutOff (s - τ)) • d' (s - 2 * τ)‖ ≤ ε / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul (hcut _ _) (hd'C _) (norm_nonneg _) (by positivity)).trans ?_
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        have h := hτT.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h
        nlinarith [abs_nonneg (T - τ)]
      have e2 : ‖(1 - spliceCutOff (s - T)) • (d' (s - 2 * τ) - d' (s - 2 * T))‖ ≤ ε / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [(spliceCutOff_mem (s - T)).2])]
        refine (mul_le_of_le_one_left (norm_nonneg _)
          (by linarith [(spliceCutOff_mem (s - T)).1])).trans ?_
        rw [← dist_eq_norm]
        refine (hη ?_).le
        rw [Real.dist_eq, show s - 2 * τ - (s - 2 * T) = 2 * (T - τ) by ring, abs_mul, abs_two]
        linarith [hτT.trans (min_le_left _ _)]
      rw [norm_smul, norm_neg, Real.norm_two]
      linarith [norm_add_le ((spliceCutOff (s - T) - spliceCutOff (s - τ)) • d' (s - 2 * τ))
        ((1 - spliceCutOff (s - T)) • (d' (s - 2 * τ) - d' (s - 2 * T)))]
  have h := (convex_Icc T T').norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ => (hh τ).hasDerivWithinAt) hbound (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
  simp only [sub_self, mul_zero, zero_smul, add_zero, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hle)] at h
  rwa [add_sub_right_comm] at h

variable {G : ℝ → H → H} {G₁ : H → H} {E : ℝ → H → H →L[ℝ] H} {E₁ : H → H →L[ℝ] H}

/-- **The cut-off velocity is nearly in the kernel** of the linearisation at the glued paths. -/
theorem exists_velocity_nearlyKernel (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ)
    (hA : ∀ s, 1 ≤ s → A s = A₁) (hG : ∀ s, 1 ≤ s → G s = G₁) (hE : ∀ s, 1 ≤ s → E s = E₁)
    {k : ℝ} (hk : 0 ≤ k)
    (hGK : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    {D₁ : ℝ →ᵇ H} (hD₁ : ∀ s, D₁ s = d' s) {B₁ : ℝ →ᵇ (H →L[ℝ] H)}
    (hB₁ : ∀ s, B₁ s = fderiv ℝ G₁ (p' s) + E₁ (p' s))
    (hvel : IsWeakPath i (fun _ => A₁) B₁ 0 d') {C' : ℝ} :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ T (x : ℝ → H) (B : ℝ →ᵇ (H →L[ℝ] H)), 3 ≤ T →
      (∀ s, ‖x s‖ ≤ min 1 (C' * Real.exp (-δ * T))) →
      (∀ s, B s = fderiv ℝ (G s) (preglue b p p' T (s - T) + x s) +
        E s (preglue b p p' T (s - T) + x s)) →
      ∃ f u : ℝ →ᵇ H, IsWeakPath i A B f u ∧ ‖f‖ ≤ N * Real.exp (-δ * T) ∧
        ∀ s, u s = (1 - spliceCutOff (s - T)) • d' (s - 2 * T) := by
  obtain ⟨D, hD, hder, -, -, hzero⟩ := exists_spliceCutOff_bounds
  have hC := hp.nonneg
  have hd'C : ∀ s, ‖d' s‖ ≤ C := fun s => by simpa using hp'.norm_velocity_le (-s)
  have hd'c : Continuous d' := D₁.continuous.congr hD₁
  set N₁ := 2 * k * (2 * C * Real.exp (2 * δ) + |C'|) * C with hN₁
  set N₂ := D * (C * Real.exp (2 * δ)) with hN₂
  refine ⟨N₁ + N₂, by positivity, fun T x B hT hx hB => ?_⟩
  have hχ : ∀ s, 1 - spliceCutOff (s - T) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [(spliceCutOff_mem (s - T)).2], by linarith [(spliceCutOff_mem (s - T)).1]⟩
  have hχc : Continuous fun s => 1 - spliceCutOff (s - T) :=
    continuous_const.sub (contDiff_spliceCutOff.continuous.comp (continuous_sub_right T))
  have hdc : Continuous fun s => d' (s - 2 * T) := hd'c.comp (continuous_sub_right _)
  have hχ' : ∀ s, HasDerivAt (fun s => 1 - spliceCutOff (s - T))
      (-(deriv spliceCutOff (s - T))) s := fun s => by
    simpa using (((contDiff_spliceCutOff.differentiable (by simp) (s - T)).hasDerivAt
      ).comp_sub_const s T).const_sub 1
  let u : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup _ (hχc.smul hdc) C fun s => by
    show ‖(1 - spliceCutOff (s - T)) • d' (s - 2 * T)‖ ≤ C
    rw [norm_smul, Real.norm_of_nonneg (hχ s).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ s).2).trans (hd'C _)
  have hub : ∀ s, u s = (1 - spliceCutOff (s - T)) • d' (s - 2 * T) := fun s => rfl
  have hexp : Real.exp (-δ * (T - 2)) = Real.exp (2 * δ) * Real.exp (-δ * T) := by
    rw [← Real.exp_add]
    ring_nf
  have hsmall : ∀ s, ‖(B s - B₁ (s - 2 * T)) (u s)‖ ≤ N₁ * Real.exp (-δ * T) := fun s => by
    rw [hub]
    rcases lt_or_ge s (T - 1) with h | h
    · rw [spliceCutOff_of_le (by linarith), sub_self, zero_smul, map_zero, norm_zero]
      positivity
    · have h1 : 1 ≤ s := by linarith
      have hxs := hx s
      obtain ⟨hx1, hx2⟩ := le_min_iff.1 hxs
      have hy : ‖preglue b p p' T (s - T) + x s‖ ≤ C + 1 :=
        (norm_add_le _ _).trans (add_le_add (norm_preglue_le hp hp' _ _) hx1)
      have hy' : ‖p' (s - 2 * T)‖ ≤ C + 1 := by
        have := hp'.norm_le (-(s - 2 * T))
        rw [neg_neg] at this
        linarith
      have hnear := (norm_preglue_add_sub_le hp hp' hδ zero_le_one (by linarith) (x s)).2 h
      rw [show T - 1 - 1 = T - 2 by ring, hexp] at hnear
      obtain ⟨k1, k2⟩ := hGK s _ _ hy hy'
      rw [hG s h1] at k1
      rw [hE s h1] at k2
      have hop : ‖B s - B₁ (s - 2 * T)‖ ≤
          2 * k * ((2 * C * Real.exp (2 * δ) + |C'|) * Real.exp (-δ * T)) := by
        rw [hB, hB₁, hG s h1, hE s h1, add_sub_add_comm]
        refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
        rw [mul_assoc 2 k, ← two_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hk) zero_le_two
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos (-δ * T)).le]
      refine ((B s - B₁ (s - 2 * T)).le_opNorm _).trans ?_
      have hu' : ‖(1 - spliceCutOff (s - T)) • d' (s - 2 * T)‖ ≤ C := by
        rw [norm_smul, Real.norm_of_nonneg (hχ s).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ s).2).trans (hd'C _)
      refine (mul_le_mul hop hu' (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [hN₁]
      ring
  have hneck : ∀ s, ‖(-(deriv spliceCutOff (s - T))) • d' (s - 2 * T)‖ ≤
      N₂ * Real.exp (-δ * T) := fun s => by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    rcases le_or_gt 1 |s - T| with h | h
    · rw [hzero _ h, abs_zero, zero_mul]
      positivity
    · have h' := hp'.norm_velocity_le_exp (2 * T - s) (by linarith [(abs_lt.1 h).2])
      rw [norm_neg, neg_sub] at h'
      have hle : Real.exp (-δ * (2 * T - s)) ≤ Real.exp (2 * δ) * Real.exp (-δ * T) := by
        rw [← hexp]
        exact Real.exp_le_exp.2 (by nlinarith [(abs_lt.1 h).2])
      refine (mul_le_mul (hder _) (h'.trans (mul_le_mul_of_nonneg_left hle hC)) (norm_nonneg _)
        hD).trans_eq ?_
      rw [hN₂]
      ring
  let f : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => (-(deriv spliceCutOff (s - T))) • d' (s - 2 * T) + (B s - B₁ (s - 2 * T)) (u s))
    (((((contDiff_spliceCutOff.continuous_deriv (by simp)).comp (continuous_sub_right T)).neg).smul
      hdc).add ((B.continuous.sub (B₁.continuous.comp (continuous_sub_right _))).clm_apply
        u.continuous))
    ((N₁ + N₂) * Real.exp (-δ * T)) fun s => (norm_add_le _ _).trans
      (by linarith [hsmall s, hneck s])
  refine ⟨f, u, ?_, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _,
    hub⟩
  have h1 := ((hvel.comp_add_time (-(2 * T))).timeSmul hχ').congr_operator (A := A) fun s => by
    rcases lt_or_ge s 1 with h | h
    · exact .inl (by simp [spliceCutOff_of_le (show s - T ≤ -1 by linarith)])
    · exact .inr (hA s h)
  convert h1.change B using 1
  · funext s
    simp [f, hub, ← sub_eq_add_neg]
  · funext s
    simp [hub, ← sub_eq_add_neg]

/-- **The direction of a reading along the half-line.**  For all long necks: a reading whose
differential is, against the exponentially small errors, not small on the bordered kernel vector
falls along the half-line where it is positive there and rises where it is negative. -/
theorem eventually_reading_gluedEnd (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 < δ)
    (hu : UniformContinuous d')
    (hA : ∀ s, 1 ≤ s → A s = A₁) (hG : ∀ s, 1 ≤ s → G s = G₁) (hE : ∀ s, 1 ≤ s → E s = E₁)
    {k : ℝ} (hk : 0 ≤ k)
    (hGK : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    {D₁ : ℝ →ᵇ H} (hD₁ : ∀ s, D₁ s = d' s) {B₁ : ℝ →ᵇ (H →L[ℝ] H)}
    (hB₁ : ∀ s, B₁ s = fderiv ℝ G₁ (p' s) + E₁ (p' s))
    (hvel : IsWeakPath i (fun _ => A₁) B₁ 0 d')
    {Q₁ : (ℝ →ᵇ H) →L[ℝ] ℝ} {r : ℝ}
    (hQr : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q₁ v = Q₁ w)
    {P v : ℝ → ℝ →ᵇ H} {T₀ C' c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ T, T₀ ≤ T → (∀ s, P T s = preglue b p p' T (s - T)) ∧
      ‖v T‖ ≤ C' * Real.exp (-δ * T) ∧
      ∀ T', T ≤ T' → ‖v T - v T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'|) :
    ∃ M : ℝ, ∀ᶠ T in atTop, ∀ B : ℝ →ᵇ (H →L[ℝ] H),
      (∀ s, B s = fderiv ℝ (G s) (P T s + v T s) + E s (P T s + v T s)) →
      (∀ f u : ℝ →ᵇ H, IsWeakPath i A B f u →
        ‖u‖ ≤ c * (‖f‖ + ‖Q₁ (shiftPath (2 * T) u)‖)) →
      ∀ κ : ℝ →ᵇ H, IsWeakPath i A B 0 κ → Q₁ (shiftPath (2 * T) κ) = 1 →
      ∀ (g : (ℝ →ᵇ H) → ℝ) (l : (ℝ →ᵇ H) →L[ℝ] ℝ) (σ : ℤ), HasFDerivAt g l (P T + v T) →
      ‖l‖ * (M * Real.exp (-δ * T)) < Q₁ D₁ * |l κ| →
      (σ = 1 ∧ 0 < l κ ∨ σ = -1 ∧ l κ < 0) →
      ∀ᶠ T' in 𝓝[>] T, -σ = 1 ∧ g (P T + v T) < g (P T' + v T') ∨
        -σ = -1 ∧ g (P T' + v T') < g (P T + v T) := by
  obtain ⟨N, hN, htan⟩ := exists_norm_preglue_tangent_le hp hp' hδ.le hu
  obtain ⟨N', hN', hker⟩ := exists_velocity_nearlyKernel (C' := C') hp hp' hδ.le hA hG hE hk hGK
    hD₁ hB₁ hvel
  have hC := hp.nonneg
  refine ⟨N + |C'| + 2 * c * N', ?_⟩
  have hexp : Tendsto (fun T : ℝ => C' * Real.exp (-δ * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C'
  filter_upwards [hexp.eventually_le_const one_pos, eventually_ge_atTop T₀,
    eventually_ge_atTop (3 : ℝ), eventually_gt_atTop (r + 1)] with T hsmall hT hT3 hTr
  intro B hB hlow κ hκ hqκ g l σ hg hmargin hσ
  obtain ⟨hP, hv, hlip⟩ := hz T hT
  have he := Real.exp_pos (-δ * T)
  have hCe : C' * Real.exp (-δ * T) ≤ |C'| * Real.exp (-δ * T) :=
    mul_le_mul_of_nonneg_right (le_abs_self C') he.le
  obtain ⟨f, u, hfu, hf, hub⟩ := hker T (v T) B hT3
    (fun s => le_min (((v T).norm_coe_le_norm s).trans (hv.trans hsmall))
      (((v T).norm_coe_le_norm s).trans hv))
    (fun s => by rw [hB, hP])
  set m := Q₁ D₁ with hmdef
  have hqu : Q₁ (shiftPath (2 * T) u) = m := hQr _ _ fun s hs => by
    rw [shiftPath_apply, hub, spliceCutOff_of_ge (by linarith [(abs_le.1 hs).1]),
      add_sub_cancel_right, sub_zero, one_smul, hD₁]
  have huκ : ‖u - m • κ‖ ≤ c * (N' * Real.exp (-δ * T)) := by
    have h := hlow f (u - m • κ) (by
      convert hfu.sub (hκ.smul m) using 1
      · simp
      · funext s
        simp)
    simp only [map_sub, map_smul, hqu, hqκ, smul_eq_mul, mul_one, sub_self, norm_zero,
      add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hf hc)
  set M := N + |C'| + 2 * c * N' with hM
  set K := 2 * ‖u‖ + (N + |C'|) * Real.exp (-δ * T) + 1 with hK
  have hK0 : 0 < K := by positivity
  -- the motion of the half-line
  have hmove : ∀ ε, 0 < ε → ε ≤ 1 → ∀ᶠ T' in 𝓝[>] T,
      ‖P T' + v T' - (P T + v T) + (2 * (T' - T)) • u‖ ≤
        ((N + |C'|) * Real.exp (-δ * T) + ε) * (T' - T) := fun ε hε _ => by
    obtain ⟨η, hη, hηb⟩ := htan ε hε
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (show T < T + η by linarith)),
      self_mem_nhdsWithin] with T' h2 h1
    have h1' : T ≤ T' := le_of_lt h1
    have hv' : ‖v T' - v T‖ ≤ |C'| * Real.exp (-δ * T) * (T' - T) := by
      rw [norm_sub_rev]
      refine (hlip T' h1').trans ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1')]
      exact mul_le_mul_of_nonneg_right hCe (sub_nonneg.2 h1')
    have hP' : ‖P T' - P T + (2 * (T' - T)) • u‖ ≤
        (N * Real.exp (-δ * T) + ε) * (T' - T) :=
      (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity) (sub_nonneg.2 h1'))).2
        fun s => by
          simpa [(hz T' (hT.trans h1')).1 s, hP s, hub s] using
            hηb T T' s (by linarith) h1' h2
    rw [show P T' + v T' - (P T + v T) + (2 * (T' - T)) • u =
      P T' - P T + (2 * (T' - T)) • u + (v T' - v T) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hP' hv').trans_eq (by ring))
  have hlim : Tendsto (fun T' => P T' + v T' - (P T + v T)) (𝓝[>] T) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun T' => K * (T' - T)) (𝓝[>] T) (𝓝 0))
    · filter_upwards [hmove 1 one_pos le_rfl, self_mem_nhdsWithin] with T' h h1
      have h' := norm_le_add_norm_add (P T' + v T' - (P T + v T)) ((2 * (T' - T)) • u)
      rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.1 h1])] at h'
      rw [hK]
      linarith
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto' T 0
        (by simp)).mono_left nhdsWithin_le_nhds
  -- a reading that is positive on the kernel vector falls
  suffices key : ∀ (g : (ℝ →ᵇ H) → ℝ) (l : (ℝ →ᵇ H) →L[ℝ] ℝ), HasFDerivAt g l (P T + v T) →
      ‖l‖ * (M * Real.exp (-δ * T)) < m * l κ →
      ∀ᶠ T' in 𝓝[>] T, g (P T' + v T') < g (P T + v T) by
    rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h2] at hmargin
      exact (key g l hg hmargin).mono fun T' h => .inr ⟨by simp [h1], h⟩
    · rw [abs_of_neg h2] at hmargin
      refine (key _ _ hg.neg ?_).mono fun T' h => .inl ⟨by simp [h1], by simpa using h⟩
      rwa [norm_neg l, neg_apply]
  intro g l hg hl
  set γ := m * l κ - ‖l‖ * (M * Real.exp (-δ * T)) with hγ
  have hγ0 : 0 < γ := sub_pos.2 hl
  filter_upwards [hmove (min 1 (γ / (‖l‖ + 1))) (lt_min one_pos (by positivity)) (min_le_left _ _),
    hlim.eventually ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hg).bound
      (show 0 < γ / (2 * K) by positivity)), hmove 1 one_pos le_rfl,
    self_mem_nhdsWithin] with T' h1 h2 h3 hT'
  have hΔ : 0 < T' - T := sub_pos.2 hT'
  set Δ := T' - T with hΔdef
  set w := P T' + v T' - (P T + v T) with hw
  rw [show P T + v T + w = P T' + v T' by rw [hw]; abel, Real.norm_eq_abs] at h2
  have hwK : ‖w‖ ≤ K * Δ := by
    have h' := norm_le_add_norm_add w ((2 * Δ) • u)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h'
    rw [hK]
    linarith
  have hl1 : l w ≤ -(2 * Δ) * l u +
      ‖l‖ * (((N + |C'|) * Real.exp (-δ * T) + min 1 (γ / (‖l‖ + 1))) * Δ) := by
    have h := (le_abs_self _).trans
      ((l.le_opNorm (w + (2 * Δ) • u)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg l)))
    rw [map_add, map_smul, smul_eq_mul] at h
    linarith
  have hl2 : m * l κ - ‖l‖ * (c * (N' * Real.exp (-δ * T))) ≤ l u := by
    have h := (le_abs_self _).trans
      ((l.le_opNorm (m • κ - u)).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_rev (m • κ) u).le.trans huκ) (norm_nonneg l)))
    rw [map_sub, map_smul, smul_eq_mul] at h
    linarith
  have hε : ‖l‖ * min 1 (γ / (‖l‖ + 1)) ≤ γ := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg l)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hη : γ / (2 * K) * ‖w‖ ≤ γ / 2 * Δ := by
    refine (mul_le_mul_of_nonneg_left hwK (by positivity)).trans_eq ?_
    field_simp
  have hmain : l w ≤ -(γ * Δ) := by
    set e := Real.exp (-δ * T)
    set ε₀ := min 1 (γ / (‖l‖ + 1))
    have hnn : 0 ≤ ‖l‖ * (M * e) * Δ := by positivity
    have e1 : ‖l‖ * ε₀ * Δ ≤ γ * Δ := mul_le_mul_of_nonneg_right hε hΔ.le
    have e2 := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 2 * Δ by positivity)
    have e3 : 2 * Δ * (m * l κ) = 2 * (γ * Δ) + 2 * (‖l‖ * (M * e) * Δ) := by rw [hγ]; ring
    have e4 : ‖l‖ * ((N + |C'|) * e + ε₀) * Δ + 2 * Δ * (‖l‖ * (c * (N' * e))) =
        ‖l‖ * (M * e) * Δ + ‖l‖ * ε₀ * Δ := by rw [hM]; ring
    linarith
  linarith [(abs_le.1 h2).2, mul_pos hγ0 hΔ]

/-- **The direction of a reading along the reversed half-line.**  With the trajectory first a
reading rises where its differential is positive on the bordered kernel vector and falls where it
is negative. -/
theorem eventually_reading_gluedEnd_reversed (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 < δ)
    (hu : UniformContinuous d)
    (hA : ∀ s, s ≤ -1 → A s = A₁) (hG : ∀ s, s ≤ -1 → G s = G₁) (hE : ∀ s, s ≤ -1 → E s = E₁)
    {k : ℝ} (hk : 0 ≤ k)
    (hGK : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    {D₁ : ℝ →ᵇ H} (hD₁ : ∀ s, D₁ s = d s) {B₁ : ℝ →ᵇ (H →L[ℝ] H)}
    (hB₁ : ∀ s, B₁ s = fderiv ℝ G₁ (p s) + E₁ (p s))
    (hvel : IsWeakPath i (fun _ => A₁) B₁ 0 d)
    {Q₁ : (ℝ →ᵇ H) →L[ℝ] ℝ} {r : ℝ}
    (hQr : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q₁ v = Q₁ w)
    {P v : ℝ → ℝ →ᵇ H} {T₀ C' c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ T, T₀ ≤ T → (∀ s, P T s = preglue b p p' T (s + T)) ∧
      ‖v T‖ ≤ C' * Real.exp (-δ * T) ∧
      ∀ T', T ≤ T' → ‖v T - v T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'|) :
    ∃ M : ℝ, ∀ᶠ T in atTop, ∀ B : ℝ →ᵇ (H →L[ℝ] H),
      (∀ s, B s = fderiv ℝ (G s) (P T s + v T s) + E s (P T s + v T s)) →
      (∀ f u : ℝ →ᵇ H, IsWeakPath i A B f u →
        ‖u‖ ≤ c * (‖f‖ + ‖Q₁ (shiftPath (-(2 * T)) u)‖)) →
      ∀ κ : ℝ →ᵇ H, IsWeakPath i A B 0 κ → Q₁ (shiftPath (-(2 * T)) κ) = 1 →
      ∀ (g : (ℝ →ᵇ H) → ℝ) (l : (ℝ →ᵇ H) →L[ℝ] ℝ) (σ : ℤ), HasFDerivAt g l (P T + v T) →
      ‖l‖ * (M * Real.exp (-δ * T)) < Q₁ D₁ * |l κ| →
      (σ = 1 ∧ 0 < l κ ∨ σ = -1 ∧ l κ < 0) →
      ∀ᶠ T' in 𝓝[>] T, σ = 1 ∧ g (P T + v T) < g (P T' + v T') ∨
        σ = -1 ∧ g (P T' + v T') < g (P T + v T) := by
  obtain ⟨M, hM⟩ := eventually_reading_gluedEnd (i := i) (A := fun t => -A (-t)) (A₁ := -A₁)
    (b := b) (p := fun s => p' (-s)) (d := fun s => -d' (-s)) (p' := fun s => p (-s))
    (d' := fun s => -d (-s)) (G := fun t x => -G (-t) x) (G₁ := fun x => -G₁ x)
    (E := fun t x => -E (-t) x) (E₁ := fun x => -E₁ x) (D₁ := -revPath D₁) (B₁ := -revPath B₁)
    (Q₁ := -Q₁.comp revPath) (r := r) (P := fun T => revPath (P T))
    (v := fun T => revPath (v T)) (T₀ := T₀) (C' := C') (c := c) hp' (by simpa using hp) hδ
    (uniformContinuous_neg.comp (hu.comp uniformContinuous_neg))
    (fun s hs => by simp only [hA (-s) (by linarith)])
    (fun s hs => by simp only [hG (-s) (by linarith)])
    (fun s hs => by simp only [hE (-s) (by linarith)]) hk
    (fun s x y hx hy => by
      simp only [fderiv_fun_neg, ← neg_sub', norm_neg]
      exact hGK (-s) x y hx hy)
    (fun s => by simp [hD₁])
    (fun s => by simp [hB₁, fderiv_fun_neg]; abel)
    (by
      convert (isWeakPath_comp_neg hvel).smul (-1) using 1 <;> funext s <;> simp)
    (fun v w h => by simp [hQr _ _ fun s hs => (show revPath v s = revPath w s from
      h (-s) (by rwa [abs_neg]))]) hc
    (fun T hT => ⟨fun s => by
      rw [revPath_apply, (hz T hT).1, show -s + T = -(s - T) by ring, preglue_neg]
      , by simpa using (hz T hT).2.1, fun T' hT' => by
      rw [← map_sub, norm_revPath]
      exact (hz T hT).2.2 T' hT'⟩)
  refine ⟨M, hM.mono fun T hT B hB hlow κ hκ hqκ g l σ hg hmargin hσ => ?_⟩
  have hQrev : ∀ u : ℝ →ᵇ H, (-Q₁.comp revPath) (shiftPath (2 * T) u) =
      -Q₁ (shiftPath (-(2 * T)) (revPath u)) := fun u => by
    simp [revPath_shiftPath]
  have key := hT (-revPath B) (fun s => by simp [hB, fderiv_fun_neg]; abel) (fun f u hfu => ?_)
    (-revPath κ) ?_ (by rw [hQrev]; simp [hqκ]) (fun u => g (revPath u)) (l.comp revPath) (-σ) ?_
    ?_ ?_
  · simpa using key
  · have h := hlow (-revPath f) (revPath u)
      ((isWeakPath_revPath_iff (B' := B) _ (fun t => by simp)).1 hfu)
    rw [hQrev, norm_neg]
    simpa using h
  · convert (isWeakPath_comp_neg hκ).smul (-1) using 1 <;> funext s <;> simp
  · have h := hg
    rw [← revPath_revPath (P T + v T)] at h
    simpa [Function.comp_def] using h.comp _ (revPath (Z := H)).hasFDerivAt
  · have hn : ‖l.comp (revPath (Z := H))‖ = ‖l‖ := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg l) fun u =>
        (l.le_opNorm _).trans_eq (congrArg (‖l‖ * ·) (norm_revPath u)))
        (l.opNorm_le_bound (ContinuousLinearMap.opNorm_nonneg _) fun u => ?_)
      simpa using (l.comp (revPath (Z := H))).le_opNorm (revPath u)
    rw [hn]
    simpa using hmargin
  · rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨by simp [h1], by simpa using h2⟩
    · exact .inl ⟨by simp [h1], by simpa using h2⟩

end FarTopology.InstantonClosed

end
