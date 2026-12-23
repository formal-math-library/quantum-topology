/-
The choices of the configuration space invariant, without uniqueness of Pontryagin numbers.
-/
import Canon.Lemmas.FurtherTheory.KKT.RotationNumber
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Uniqueness

/-!
# All choices of a rational homology sphere

A Pontryagin number of a framing standard at infinity is one within every smaller radius: a filling
of a smaller ball changes the number of the filled framing and that of the filled translations by
the same integral.  So a number of one framing gives, for every point at infinity, framing and
propagator of the same manifold, a number by whose quarter difference the logarithm of the series
moves.
-/

noncomputable section

namespace Manifold3.KKTInvariantWitnesses

open Set Filter Topology Manifold Manifold3.KKT
open scoped Manifold ContDiff

/-- **A number does not depend on the radius**: it is one within every smaller radius. -/
theorem isAsymptoticFramingNumber_of_le {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r s p : ℝ}
    {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hp : IsAsymptoticFramingNumber o e r τ p) (hs : 0 < s) (hsr : s ≤ r) :
    IsAsymptoticFramingNumber o e s τ p := by
  obtain ⟨hst, ρ₁, h₁, e₁, φ₁, τ₁, σ₁', σ₁, q₁, q₁', hρ₁, hρ₁r, he₁, hd₁, hi₁, hr₁, hv₁, ht₁, hf₁,
    hf₁', hq₁, hq₁', rfl⟩ := hp
  have hst' := hst.of_eqOn hst.1 hs hsr fun _ _ => rfl
  obtain ⟨ρ₂, h₂, e₂, φ₂, τ₂, σ₂', σ₂, hρ₂, hρ₂s, he₂, hd₂, hi₂, hr₂, hv₂, ht₂, hf₂, hf₂', hF, hfr,
    hF', hfr'⟩ := hst'.exists_fillings
  have hρ₁1 : ρ₁ < 1 := hρ₁r.trans_le hst.2.2.1
  have hρ₂r : ρ₂ < r := hρ₂s.trans_le hsr
  -- the first filling, for the second parametrisation of the sphere
  obtain ⟨σ, hσ⟩ := exists_isFilledFraming he₂ hρ₁1 h₁ τ₂
  have hq := hq₁'.of_endChart he₁ he₂ hd₁ hi₁ hr₁ hv₁ hd₂ hi₂ hr₂ hv₂ ht₁ ht₂ hρ₁.le hρ₁1 hf₁' hσ
  -- the changes of the filling in the manifold and in the sphere have one integral
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (frameRatio σ₁ σ₂) := fun x =>
    contMDiffAt_frameRatio hq₁.2.1 hfr isOpen_univ (mem_univ x)
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (frameRatio σ σ₂') := fun x =>
    contMDiffAt_frameRatio hq.2.1 hfr' isOpen_univ (mem_univ x)
  have hint := integral_cubeTraceForm_eq_of_ends hst.1 he₂ (max_lt hρ₁r hρ₂r) hst.2.2.1 hg
    (fun x => bijective_frameRatio x) (fun x hx => frameRatio_filled_eq_one hf₁ hf₂ hx) hk
    (fun x => bijective_frameRatio x) (fun x hx => frameRatio_filled_eq_one hσ hf₂' hx)
    fun w hw => by
      have hwr := mem_ball_zero_iff.1 hw
      have hstd := fun u hu hur v =>
        translation_standard he₂ hv₂ ht₂ (w := u) hu (lt_of_lt_of_le hur hst.2.2.1) v
      exact frameRatio_filled_eq
        (((hst.1.1 ⟨w, Metric.ball_subset_ball hst.2.2.1 hw⟩).mfderivToContinuousLinearEquiv
          (by simp)).injective)
        (filled_apply_end hst.1.2.1 hst.2.2.1 hρ₁.le hρ₁r hst.2.2.2.2.2 hf₁ hwr)
        (filled_apply_end hst.1.2.1 hst.2.2.1 hρ₂.le hρ₂r hst.2.2.2.2.2 hf₂ hwr)
        (filled_apply_end he₂.2.1 hst.2.2.1 hρ₁.le hρ₁r hstd hσ hwr)
        (filled_apply_end he₂.2.1 hst.2.2.1 hρ₂.le hρ₂r hstd hf₂' hwr)
  have h := isFramingNumber_frameMul hg (fun x => det_frameRatio_pos (hq₁.1.2 x) (hF.2 x)) hq₁
  have h' := isFramingNumber_frameMul hk (fun x => det_frameRatio_pos (hq.1.2 x) (hF'.2 x)) hq
  rw [frameMul_frameRatio] at h h'
  exact ⟨hst', ρ₂, h₂, e₂, φ₂, τ₂, σ₂', σ₂, _, _, hρ₂, hρ₂s, he₂, hd₂, hi₂, hr₂, hv₂, ht₂, hf₂,
    hf₂', h, h', by rw [hint]; ring⟩

/-- **One number gives numbers for all choices** on a rational homology sphere `N` that is
diffeomorphic to `M`, and the logarithm of the series moves by the quarters of their differences. -/
theorem exists_number_log_eq {M N : BordismB.ClosedOrientedManifold 3}
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hMN : M.orientation.Diffeomorphic N.orientation) {e : EuclideanSpace ℝ (Fin 3) → M.carrier}
    {r p : ℝ} {τ : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {Z : Jacobi.Space.Completed ℝ} (hη : IsPropagator M.orientation e r τ η)
    (hp : IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Jacobi.Space.IsConfigurationSeries M.orientation η Z)
    {e' : EuclideanSpace ℝ (Fin 3) → N.carrier} {r' : ℝ}
    {τ' : (x : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η' : (q : N.carrier × N.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {Z' : Jacobi.Space.Completed ℝ} (hη' : IsPropagator N.orientation e' r' τ' η')
    (hZ' : Jacobi.Space.IsConfigurationSeries N.orientation η' Z') :
    ∃ p', IsAsymptoticFramingNumber N.orientation e' r' τ' p' ∧
      GradedCompletion.log Z' = ((p' - p) / 4) • framingAnomaly + GradedCompletion.log Z := by
  have := hN.2.2.2.2.1
  obtain ⟨Φ, hΦ⟩ := hMN
  have hη₁ := hη.image Φ hΦ
  obtain ⟨f, hf, hev⟩ := exists_diffeomorph_eventuallyEq_endParametrisation hη₁.1.1 hη'.1.1
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hη₂ := hη₁.image f hf
  have hp₂ := (hasTransport N N f hf).1 _ _ _ _ ((hasTransport M N Φ hΦ).1 e r τ p hp)
  have hZ₂ := (hasTransport N N f hf).2 _ _ ((hasTransport M N Φ hΦ).2 η Z hZ)
  set s := min ρ (min r r')
  have hs : 0 < s := lt_min hρ (lt_min hη.1.2.1 hη'.1.2.1)
  have hsr : s ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hsr' : s ≤ r' := (min_le_right _ _).trans (min_le_right _ _)
  have heq : EqOn e' (f ∘ Φ ∘ e) (Metric.ball 0 s) := fun w hw =>
    (hball w (Metric.ball_subset_ball (min_le_left _ _) hw)).symm
  have hη₃ := hη₂.of_eqOn hη'.1.1 hs hsr heq
  obtain ⟨p', hp', h⟩ := FurtherTheory.RotationNumber.exists_number_log_eq hN hη₃
    ((isAsymptoticFramingNumber_of_le hp₂ hs hsr).of_eqOn hη₃.1 le_rfl heq.symm) hZ₂
    (hη'.of_eqOn hη'.1.1 hs hsr' fun _ _ => rfl) hZ'
  exact ⟨p', hp'.of_eqOn hη'.1 hsr' fun _ _ => rfl, h⟩

end Manifold3.KKTInvariantWitnesses

end
