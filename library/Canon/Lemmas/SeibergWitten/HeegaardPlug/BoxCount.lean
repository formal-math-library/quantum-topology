/-
Zeros of solutions across the lines of a flow box.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists

/-!
# Zeros across the lines of a flow box

The number of zeros of a solution on discs across the lines of a flow box does not change along the
lines, as long as there are no zeros on the boundary.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.exists_isDiscCount`: where the field has length one, the
  two-form of the zeros counts the zeros on discs.
* `SeibergWitten.HeegaardPlug.PathSequence.integral_discDensity_eq`: the numbers of zeros across the
  lines.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The integral of a two-form over a small disc. -/
theorem EmbeddedContact.integral_discDensity_mul
    {τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {D : ℂ → ℝ × M} {R : ℝ}
    (hR : 0 < R) (hD : ∀ w ∈ ball (0 : ℂ) R, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 D w) :
    ∫ w in ball 0 1, discDensity τ (fun w => D (R * w)) w = ∫ w in ball 0 R, discDensity τ D w := by
  have h1 := Measure.setIntegral_comp_smul_of_pos MeasureTheory.volume (discDensity τ D)
    (ball (0 : ℂ) 1) hR
  rw [smul_unitBall_of_pos hR, Complex.finrank_real_complex] at h1
  rw [← mul_inv_cancel_left₀ (pow_pos hR 2).ne' (∫ w in ball 0 R, discDensity τ D w),
    ← smul_eq_mul (_⁻¹), ← h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
  have h2 : HasFDerivAt (fun z : ℂ => R * z) _ w := (hasFDerivAt_id (𝕜 := ℝ) w).const_mul (R : ℂ)
  have h3 : (R : ℂ) * w ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hw
  rw [discDensity_comp_plane (hD _ h3) h2.differentiableAt, h2.fderiv]
  simp [sq]

namespace SeibergWitten.HeegaardPlug.PathSequence

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {P : PathSequence o} {n : ℕ}

/-- **The number of zeros** on discs is the integral of the two-form of the zeros, where the field
of the path `n` agrees with a unit field. -/
theorem exists_isDiscCount (hz : IsSmoothFamily (P.path n)) {v : M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) :
    ∃ Z c τ, IsDiscCount Z c ∧ IsCountingForm Z c τ ∧ ∀ p : ℝ × M,
      v =ᶠ[𝓝 p.2] (P.field n).field → (p ∈ Z ↔ p ∈ P.smallSet n) ∧ τ p = P.form n p := by
  have hdir := P.contMDiff_direction_field n
  have hn := P.direction_field_self n
  obtain ⟨τ, hτ⟩ := LargeField.exists_isWindingForm hdir hn hv hz
  obtain ⟨c, hc, hcτ, -⟩ := hτ.exists_isDiscCount hdir hn hv hv1 hz
  refine ⟨_, c, τ, hc, hcτ, fun p hp => ?_⟩
  have hU : LargeField.IsSameOn (P.field n).isFrame (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x)
      (fun x => (P.field n).vector (P.direction x) x) v (P.field n).field
      {y | v =ᶠ[𝓝 y] (P.field n).field} :=
    ⟨isOpen_setOfPred_eventually_nhds, fun _ _ _ => rfl, fun _ _ => rfl, fun _ hy => hy.eq_of_nhds⟩
  refine ⟨?_, hU.eq_of_isWindingForm hdir hn hv hv1 hτ (P.isWindingForm n) hp⟩
  simp only [smallSet, LargeField.smallSet, mem_ofPred, hU.alphaPath_eq hp]

/-- **The number of zeros across the lines** of a flow box does not change along the lines. -/
theorem integral_discDensity_eq (hz : IsSmoothFamily (P.path n))
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) {R s t : ℝ}
    (hR : 0 < R) (hRf : closedBall 0 R ×ˢ uIcc 0 s ⊆ f.source)
    (h1 : ∀ p ∈ closedBall (0 : ℂ) R ×ˢ uIcc 0 s, ∀ᶠ y in 𝓝 (f p),
      (P.field n).field y ⬝ᵥ (P.field n).field y = 1)
    (hp : ∀ w : ℂ, ‖w‖ = R → ∀ s' ∈ uIcc 0 s, (t, f (w, s')) ∉ P.smallSet n) :
    ∫ w in ball 0 1, discDensity (P.form n) (fun w => (t, f (R * w, s))) w =
      ∫ w in ball 0 1, discDensity (P.form n) (fun w => (t, f (R * w, 0))) w := by
  have h0 : (0 : ℂ × ℝ) ∈ closedBall (0 : ℂ) R ×ˢ uIcc 0 s :=
    ⟨mem_closedBall_self hR.le, left_mem_uIcc⟩
  obtain ⟨v, hv, hv1, hvf⟩ := exists_unit_field_eq_of_starConvex (P.field n).contMDiff hf
    ((isCompact_closedBall (0 : ℂ) R).prod isCompact_uIcc) hRf h0
      (((convex_closedBall (0 : ℂ) R).prod (convex_uIcc 0 s)).starConvex h0) h1
  obtain ⟨Z, c, τ, hc, hτ, hZ⟩ := exists_isDiscCount hz hv hv1
  obtain ⟨U, V, hU, -, hRU, hsV, hUV⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) R)
    isCompact_uIcc f.open_source hRf
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1) : (R : ℂ) * w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hw
  obtain ⟨g, hg, hgU, hg1⟩ := exists_contDiff_eventuallyEq_id
    (hU.preimage (continuous_const_mul (R : ℂ))) fun w hw =>
      hRU (hb w (mem_closedBall_zero_iff.1 hw))
  -- the discs between the two
  have hst (θ : ℝ) : Real.smoothTransition θ * s ∈ uIcc 0 s := by
    have h2 := Real.smoothTransition.nonneg θ
    have h3 := Real.smoothTransition.le_one θ
    rw [mem_uIcc]
    exact (le_total 0 s).imp (fun h => ⟨mul_nonneg h2 h, mul_le_of_le_one_left h h3⟩)
      fun h => ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h2 h⟩
  let H (x : ℝ × ℂ) : ℝ × M := (t, f (R * g x.2, Real.smoothTransition x.1 * s))
  have hH : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ H := by
    refine contMDiff_const.prodMk (hf.contMDiffOn.comp_contMDiff (ContDiff.contMDiff ?_)
      fun x => hUV ⟨hgU x.2, hsV (hst x.1)⟩)
    exact (contDiff_const.mul (hg.comp contDiff_snd)).prodMk
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have hvH (θ : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) : v =ᶠ[𝓝 (H (θ, w)).2] (P.field n).field := by
    simp only [H, (hg1 w hw).eq_of_nhds, id]
    exact hvf _ ⟨hb w hw, hst θ⟩
  have hHZ (θ : ℝ) (w : ℂ) (hw : ‖w‖ = 1) : H (θ, w) ∉ Z := by
    rw [(hZ _ (hvH θ w hw.le)).1]
    simp only [H, (hg1 w hw.le).eq_of_nhds, id]
    exact hp _ (by simp [hw, hR.le]) _ (hst θ)
  have hI (θ : ℝ) : (c fun w => H (θ, w) : ℝ) = ∫ w in ball 0 1, discDensity (P.form n)
      (fun w => (t, f (R * w, Real.smoothTransition θ * s))) w := by
    refine (hτ.eq_integral _ (hH.comp (contDiff_prodMk_right θ).contMDiff) (hHZ θ)).trans
      (setIntegral_congr_fun measurableSet_ball fun w hw => ?_)
    have hw' := (mem_ball_zero_iff.1 hw).le
    have h2 : (fun w => H (θ, w)) =ᶠ[𝓝 w] fun w => (t, f (R * w, Real.smoothTransition θ * s)) := by
      filter_upwards [hg1 w hw'] with w hw
      simp only [H, hw, id]
    refine Eq.trans ?_ (discDensity_congr h2)
    rw [discDensity, ← (hZ _ (hvH θ w hw')).2]
    rfl
  have h2 := hI 1
  rw [← hc.eq_of_homotopy H hH fun θ _ w hw => hHZ θ w hw, hI 0] at h2
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, one_mul] at h2
  exact h2.symm

end SeibergWitten.HeegaardPlug.PathSequence
