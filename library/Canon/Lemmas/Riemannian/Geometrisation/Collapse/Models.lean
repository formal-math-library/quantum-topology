/-
Fundamental groups near the anchors of collapse.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.LocalGeometry
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.LimitModel
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Rescaling
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit

/-!
# Fundamental groups at the scale of collapse

In metrics with local control of the curvature let an anchor be a point `z` with a radius `s` such
that the ball of radius `s` has volume at least `w s³` and the curvature is almost non-negative at
the scale `s` far around it.  The loops near an anchor have virtually abelian images in the
fundamental group of a larger ball.

Route: otherwise the failing anchors, rescaled, converge to a non-negatively curved manifold.

* `Geometrisation.exists_limit_at_anchors`: a subsequence of rescaled anchors has a non-negatively
  curved limit.
* `Geometrisation.exists_virtuallyAbelian_loops`: the images.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Geometrisation

open Riemannian

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Limit models.** A subsequence of metrics rescaled at anchors `z i` of radii `s i` tending to
`0`, with curvature almost non-negative at that scale ever farther around them and local control up
to levels tending to infinity, has a complete connected pointed limit, and the curvature of the
subsequence is eventually almost non-negative on every ball. -/
theorem exists_limit_at_anchors {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hrbar : ∀ j, 0 < rbar j)
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hctrl : ∀ i, HasLocalControl (g i) (φ i) rbar K) {w : ℝ} (hw : 0 < w) {s ε : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs0 : Tendsto s atTop (𝓝 0)) (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε atTop (𝓝 0)) (z : ℕ → M)
    (hcurv : ∀ i, CurvatureMemOn (g i) (Riemannian.ball (g i) (z i) (s i / ε i))
      (Ici (-(ε i / s i) ^ 2)))
    (hvol : ∀ i, w * s i ^ 3 ≤
      (Riemannian.volumeMeasure (g i)).real (Riemannian.ball (g i) (z i) (s i))) :
    ∃ (κ : Type) (_ : Countable κ) (H : Type) (_ : TopologicalSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H) (_ : T2Space H)
      (_ : SecondCountableTopology H) (_ : ConnectedSpace H) (ψ : ℕ → ℕ)
      (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)) (p : H)
      (e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin 3)))
      (P : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M),
      StrictMono ψ ∧ Riemannian.IsComplete gH ∧
      IsChartPointedLimit (fun i => scaleMetric (g (ψ i)) ((s (ψ i))⁻¹ ^ 2)) (fun i => z (ψ i))
        gH p e P ∧
      ∀ A η : ℝ, 0 < η → ∀ᶠ i in atTop,
        CurvatureMemOn (scaleMetric (g (ψ i)) ((s (ψ i))⁻¹ ^ 2))
          (Riemannian.ball (scaleMetric (g (ψ i)) ((s (ψ i))⁻¹ ^ 2)) (z (ψ i)) A) (Ici (-η)) := by
  have hsec := eventually_curvatureMemOn_rescaled g hs hε hε0 z hcurv
  obtain ⟨χ, ρ, hχ, hρ, hcentre, hlow, hbound, -⟩ :=
    exists_uniform_charts (fun i => scaleMetric (g i) ((s i)⁻¹ ^ 2)) z hw
      (le_volume_real_ball_rescaled g hs z hvol) (fun A => ⟨1, zero_le_one, hsec A one_pos⟩)
      (exists_eventually_derivSq_rescaled_le g hs hε hε0 z hcurv hvol hw hs0 hφ hrbar hctrl)
  obtain ⟨κ, hκ, H, _, _, _, _, _, _, ψ, gH, p, e, P, hψ, hcompl, hlim⟩ :=
    exists_isChartPointedLimit _ z hχ hρ hcentre hlow hbound
  exact ⟨κ, hκ, H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ψ, gH, p, e, P, hψ, hcompl, hlim,
    fun A η hη => hψ.tendsto_atTop.eventually (hsec A hη)⟩

/-- **Virtually abelian images at the anchors.** For every `c` there are `C` and `ε` such that for
large `n` the loops in the ball of radius `c s` about an anchor `z` of radius `s ≤ ε` of the
collapse have images in a finitely generated virtually abelian subgroup of the fundamental group of
every set containing the ball of radius `C s`. -/
theorem exists_virtuallyAbelian_loops {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hrbar : ∀ j, 0 < rbar j)
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hctrl : ∀ n, HasLocalControl (g n) (φ n) rbar K) {w : ℝ} (hw : 0 < w) (c : ℝ) :
    ∃ C : ℝ, ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (z : M) (s : ℝ), s ∈ Ioc 0 ε →
      CurvatureMemOn (g n) (Riemannian.ball (g n) z (s / ε)) (Ici (-(ε / s) ^ 2)) →
      w * s ^ 3 ≤ (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) z s) →
      ∀ S : Set M, Riemannian.ball (g n) z (C * s) ⊆ S → ∀ hz : z ∈ S,
      ∃ F : Subgroup (FundamentalGroup S ⟨z, hz⟩), F.FG ∧
        (∀ γ : Path (⟨z, hz⟩ : S) ⟨z, hz⟩,
          (∀ t, (γ t : M) ∈ Riemannian.ball (g n) z (c * s)) →
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ F) ∧
        ∃ B : Subgroup F, B.FiniteIndex ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
  by_contra! hneg
  -- failing anchors at a sequence of levels tending to infinity
  have hfail : ∀ i : ℕ, ∃ n ≥ i, ∃ (z : M) (s : ℝ), s ∈ Ioc 0 (1 / (i + 1 : ℝ)) ∧
      CurvatureMemOn (g n) (Riemannian.ball (g n) z (s / (1 / (i + 1 : ℝ))))
        (Ici (-((1 / (i + 1 : ℝ)) / s) ^ 2)) ∧
      w * s ^ 3 ≤ (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) z s) ∧
      ∃ S : Set M, Riemannian.ball (g n) z ((i : ℝ) * s) ⊆ S ∧ ∃ hz : z ∈ S,
        ∀ F : Subgroup (FundamentalGroup S ⟨z, hz⟩), F.FG →
          (∀ γ : Path (⟨z, hz⟩ : S) ⟨z, hz⟩,
            (∀ t, (γ t : M) ∈ Riemannian.ball (g n) z (c * s)) →
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ F) →
          ∀ B : Subgroup F, B.FiniteIndex → ∃ a ∈ B, ∃ b ∈ B, a * b ≠ b * a := fun i => by
    obtain ⟨n, hn, h⟩ := (frequently_atTop.1
      (hneg (i : ℝ) (1 / (i + 1 : ℝ)) (by positivity))) i
    exact ⟨n, hn, h⟩
  choose n hn z s hs hcurv hvol S hS hz hbad using hfail
  have hs0 : ∀ i, 0 < s i := fun i => (hs i).1
  have hε : ∀ i : ℕ, (0 : ℝ) < 1 / (i + 1 : ℝ) := fun i => by positivity
  have hε0 : Tendsto (fun i : ℕ => 1 / (i + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsT : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun i => (hs0 i).le) (fun i => (hs i).2) hε0
  have hn' : Tendsto (fun i => φ (n i)) atTop atTop :=
    hφ.comp (tendsto_atTop_mono hn tendsto_id)
  let h : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) := fun i => scaleMetric (g (n i)) ((s i)⁻¹ ^ 2)
  obtain ⟨κ, _, H, _, _, _, _, _, _, ψ, gH, p, e, P, hψ, hcompl, hlim, hsec⟩ :=
    exists_limit_at_anchors hrbar (fun i => g (n i)) hn' (fun i => hctrl (n i)) hw hs0 hsT hε hε0 z
      hcurv hvol
  obtain ⟨C, hC⟩ := hlim.exists_virtuallyAbelian_loops hcompl (fun m η hη => hsec m η hη) c
  obtain ⟨i, hi, hiC⟩ := (hC.and (hψ.tendsto_atTop.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)))).exists
  have hball : ∀ a, Riemannian.ball (h (ψ i)) (z (ψ i)) a =
      Riemannian.ball (g (n (ψ i))) (z (ψ i)) (s (ψ i) * a) := ball_rescaled (hs0 _) _
  obtain ⟨F, hF, hγ, B, hB, hcomm⟩ := hi (S (ψ i)) (by
    rw [hball]
    refine (Riemannian.ball_subset_ball _ _ ?_).trans (hS (ψ i))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hiC (hs0 _).le) (hz (ψ i))
  obtain ⟨a, ha, b, hb, hab⟩ := hbad (ψ i) F hF
    (fun γ hγc => hγ γ fun t => by rw [hball, mul_comm]; exact hγc t) B hB
  exact hab (hcomm a ha b hb)

end Geometrisation
