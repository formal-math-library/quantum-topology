import Canon.Lemmas.Links5.Proofs.ConeDeformation.TubeSection

/-!
# The parts of a chart near the geodesic

A chart of an end developed onto a deleted tube, whose image is a neighbourhood of a cusp and lies
in a horoball, turns the distance from the geodesic into the depth in the cusp: its parts near the
geodesic lie in small horoballs and contain smaller ones.

## Main results

* `IsTubeChart.notMem_closure`: points developed into the geodesic are not limits of a chart.
* `IsTubeChart.exists_image_subset`: near the geodesic a chart is as deep in the cusp as wished.
* `IsTubeChart.exists_setOf_lt_subset`: every part near the geodesic is a neighbourhood of the cusp.
-/

noncomputable section

open Hyperbolic Set Topology Filter
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g : SL(2, ℂ)} {u v : ℂ} {R : ℝ}
  {ψ : ℝ × ℂ → UpperHalfSpace} {g₀ : SL(2, ℂ)} {a b : ℂ}

namespace IsTubeChart

variable (h : IsTubeChart P m l g u v R ψ)

include h

/-- A point developed into the geodesic is not a limit of points of a chart: a small circle about
the geodesic would lift to a closed curve. -/
theorem notMem_closure {p : UpperHalfSpace} (hp : (g⁻¹ • P.dev p).z = 0) :
    p ∉ closure (ψ '' tubeDomain R) := by
  intro hcl
  obtain ⟨e, hpe, he⟩ := isLocalHomeomorph_dev P p
  obtain ⟨ε, hε, hεe⟩ := Metric.isOpen_iff.1 e.open_target (P.dev p) (he ▸ e.map_source hpe)
  obtain ⟨_, ⟨hxs, hxb⟩, x, hx, rfl⟩ := mem_closure_iff.1 hcl
    (e.source ∩ P.dev ⁻¹' Metric.ball (P.dev p) ε)
    (e.open_source.inter (Metric.isOpen_ball.preimage P.continuous_dev))
    ⟨hpe, Metric.mem_ball_self hε⟩
  have hmem : ∀ θ : ℝ, ((x.1, x.2 + θ * Complex.I) : ℝ × ℂ) ∈ tubeDomain R :=
    fun θ => ⟨hx.1, trivial⟩
  have hball : ∀ θ : ℝ,
      P.dev (ψ (x.1, x.2 + θ * Complex.I)) ∈ Metric.ball (P.dev p) ε := fun θ => by
    have h1 : UpperHalfSpace.axial (θ * Complex.I) (g⁻¹ • P.dev p) = g⁻¹ • P.dev p :=
      UpperHalfSpace.ext (by simp [UpperHalfSpace.axial, hp]) (by simp [UpperHalfSpace.axial])
    rw [Metric.mem_ball, h.dev_apply _ (hmem θ), ← axial_tubePoint, ← dist_smul g⁻¹, inv_smul_smul,
      ← h1, axial_eq_affineMatrix_smul, axial_eq_affineMatrix_smul, dist_smul, ← dist_smul g,
      smul_inv_smul, ← h.dev_apply x hx]
    exact hxb
  have hA : Continuous fun θ : ℝ => ψ (x.1, x.2 + θ * Complex.I) :=
    h.continuousOn.comp_continuous (by fun_prop) hmem
  have h0 : ψ (x.1, x.2 + (0 : ℝ) * Complex.I) = ψ x := by simp
  have hright : ∀ θ : ℝ, P.dev (e.symm (P.dev (ψ (x.1, x.2 + θ * Complex.I)))) =
      P.dev (ψ (x.1, x.2 + θ * Complex.I)) := fun θ => by
    have h1 := e.right_inv (hεe (hball θ))
    rwa [← he] at h1
  have hAB := eqOn_of_dev_eq (P := P) isPreconnected_univ (x := (0 : ℝ)) hA.continuousOn
    (f₂ := fun θ : ℝ => e.symm (P.dev (ψ (x.1, x.2 + θ * Complex.I))))
    (e.continuousOn_symm.comp_continuous (P.continuous_dev.comp hA)
      fun θ => hεe (hball θ)).continuousOn
    (fun θ _ => (hright θ).symm) trivial (by
      rw [h0, he, e.left_inv hxs])
  have h2 := hAB (mem_univ (2 * Real.pi))
  have h3 : P.dev (ψ (x.1, x.2 + (2 * Real.pi : ℝ) * Complex.I)) = P.dev (ψ x) := by
    rw [h.dev_apply _ (hmem _), h.dev_apply x hx, ← axial_tubePoint]
    push_cast
    exact congrArg _ (UpperHalfSpace.ext (by simp [UpperHalfSpace.axial])
      (by simp [UpperHalfSpace.axial]))
  beta_reduce at h2
  rw [h3, he, e.left_inv hxs] at h2
  have h4 := congrArg Prod.snd (h.injOn (hmem _) hx h2)
  simp [Real.pi_ne_zero] at h4

/-- **Near the geodesic a chart is as deep in the cusp as wished.** -/
theorem exists_image_subset (hc : IsCuspFrame S m l g₀ a b) {c : ℝ} (hc0 : 0 < c)
    (hlow : ψ '' tubeDomain R ⊆ {p | c < height g₀ p}) {T : ℝ}
    (hT : {p | T < height g₀ p} ⊆ ψ '' tubeDomain R) (T' : ℝ) :
    ∃ δ > 0, δ ≤ R ∧ ψ '' tubeDomain δ ⊆ {p | T' < height g₀ p} := by
  have hT₁ : 0 < max (max T T') 0 + 1 := by positivity
  obtain ⟨δ, hδ, hδR, hδT⟩ := h.exists_forall_height_ne hc hT₁ fun p hp => by
    obtain ⟨x, hx, rfl⟩ := hT (show T < height g₀ p by
      linarith [le_max_left (max T T') 0, le_max_left T T'])
    rw [h.dev_apply x hx, inv_smul_smul]
    exact (tubePoint_mem_deletedTube hx).1
  have hne : ∀ p ∈ ψ '' tubeDomain δ, height g₀ p ≠ max (max T T') 0 + 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hδT x hx
  by_cases hhigh : ∃ p ∈ ψ '' tubeDomain δ, max (max T T') 0 + 1 < height g₀ p
  · obtain ⟨p, hp, hpT⟩ := hhigh
    exact ⟨δ, hδ, hδR, (subset_of_disjoint_horosphere (h.isPreconnected_image hδR) hne hp hpT).trans
      (setOf_lt_height_subset g₀ (by linarith [le_max_left (max T T') 0, le_max_right T T']))⟩
  push Not at hhigh
  exfalso
  -- points of the chart near the geodesic, moved over a bounded part of the boundary plane
  have hx : ∀ n : ℕ, ((δ / (n + 2), 0) : ℝ × ℂ) ∈ tubeDomain δ := fun n =>
    ⟨⟨by positivity, div_lt_self hδ (by have := n.cast_nonneg (α := ℝ); linarith)⟩, trivial⟩
  choose i j hij using fun n : ℕ => hc.exists_norm_le (ψ (δ / (n + 2), 0))
  set K := {p : UpperHalfSpace | ‖(g₀⁻¹ • p).z‖ ≤ ‖a‖ + ‖b‖ ∧
    height g₀ p ∈ Icc c (max (max T T') 0 + 1)}
  have hK : IsCompact K := isCompact_setOf_height g₀ _ hc0 _
  have hmem : ∀ n : ℕ, ((m ^ i n * l ^ j n : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (ψ (δ / (n + 2), 0)) ∈ K := fun n => by
    refine ⟨hij n, ?_⟩
    rw [hc.height_apply]
    have h1 := mem_image_of_mem ψ (hx n)
    exact ⟨(hlow (image_mono (tubeDomain_mono hδR) h1)).le, hhigh _ h1⟩
  obtain ⟨p, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have h1 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => Real.sinh (δ / ((φ n : ℝ) + 2))) atTop (𝓝 0) := by
    have := (Real.continuous_sinh.tendsto 0).comp (h1.comp hφ.tendsto_atTop)
    rwa [Real.sinh_zero] at this
  have h3 := ((continuous_axisRatio P g).tendsto p).comp hlim
  have h4 : axisRatio P g p = 0 := by
    refine tendsto_nhds_unique h3 (h2.congr fun n => ?_)
    show _ = axisRatio P g _
    rw [Function.comp_apply, h.axisRatio_zpow_mul_zpow,
      h.axisRatio_apply (tubeDomain_mono hδR (hx _))]
  refine h.notMem_closure (p := p) ?_
    (mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_))
  · rwa [axisRatio, div_eq_zero_iff, or_iff_left (UpperHalfSpace.t_pos _).ne', norm_eq_zero] at h4
  · rw [Function.comp_apply, ← h.zpow_mul_zpow (tubeDomain_mono hδR (hx _))]
    exact mem_image_of_mem _ ⟨(tubeDomain_mono hδR (hx _)).1, trivial⟩

/-- **Every part of a chart near the geodesic is a neighbourhood of the cusp.** -/
theorem exists_setOf_lt_subset (hc : IsCuspFrame S m l g₀ a b) (huv : LinearIndependent ℝ ![u, v])
    {c : ℝ} (hc0 : 0 < c) (hlow : ψ '' tubeDomain R ⊆ {p | c < height g₀ p}) {T : ℝ}
    (hT : {p | T < height g₀ p} ⊆ ψ '' tubeDomain R) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    ∃ T', {p | T' < height g₀ p} ⊆ ψ '' tubeDomain r := by
  obtain ⟨δ, hδ, hδR, hδT⟩ := h.exists_image_subset hc hc0 hlow hT (max T 0 + 1)
  -- the level at distance `s` from the geodesic has bounded height
  set s := min r δ / 2 with hs
  have hs0 : 0 < s := half_pos (lt_min hr.1 hδ)
  have hsr : s < r := (half_lt_self (lt_min hr.1 hδ)).trans_le (min_le_left _ _)
  have hsR : s < R := hsr.trans_le hr.2
  have hsδ : s ≤ δ := ((half_lt_self (lt_min hr.1 hδ)).trans_le (min_le_right _ _)).le
  have hmem : ∀ w : ℂ, ((s, w) : ℝ × ℂ) ∈ tubeDomain R := fun w => ⟨⟨hs0, hsR⟩, trivial⟩
  have hcont : Continuous fun w : ℂ => height g₀ (ψ (s, w)) :=
    (continuous_height g₀).comp (h.continuousOn.comp_continuous (by fun_prop) hmem)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (‖u‖ + ‖v‖)).bddAbove_image hcont.continuousOn
  have hbound : ∀ w : ℂ, height g₀ (ψ (s, w)) ≤ C := fun w => by
    obtain ⟨i, j, hij⟩ := exists_int_norm_sub_le huv w
    have h1 := h.zpow_mul_zpow (hmem (w - (i * u + j * v))) i j
    rw [sub_add_cancel] at h1
    rw [h1, hc.height_apply]
    exact hC ⟨_, by rwa [mem_closedBall_zero_iff], rfl⟩
  -- above it the points are all nearer to the geodesic or all farther
  have hne : ∀ p ∈ {p | max (max T 0) C < height g₀ p}, axisRatio P g p ≠ Real.sinh s := by
    intro p hp hps
    obtain ⟨x, hx, rfl⟩ := hT (((le_max_left T 0).trans (le_max_left _ C)).trans_lt hp)
    rw [h.axisRatio_apply hx] at hps
    have h1 := hbound x.2
    rw [← Real.sinh_injective hps, Prod.mk.eta] at h1
    exact ((le_max_right _ C).trans_lt hp).not_ge h1
  have hpre := isPreconnected_setOf_lt_height g₀ (T := max (max T 0) C)
    ((le_max_right T 0).trans (le_max_left _ C))
  by_cases hnear : ∃ p ∈ {p | max (max T 0) C < height g₀ p}, axisRatio P g p < Real.sinh s
  · obtain ⟨p₁, hp₁, hlt⟩ := hnear
    refine ⟨max (max T 0) C, fun p hp => ?_⟩
    have hps : axisRatio P g p < Real.sinh s := by
      by_contra hge
      obtain ⟨q, hq, hqs⟩ := hpre.intermediate_value hp₁ hp (continuous_axisRatio P g).continuousOn
        ⟨hlt.le, not_lt.1 hge⟩
      exact hne q hq hqs
    obtain ⟨x, hx, rfl⟩ := hT (((le_max_left T 0).trans (le_max_left _ C)).trans_lt hp)
    rw [h.axisRatio_apply hx] at hps
    exact ⟨x, ⟨⟨hx.1.1, (Real.sinh_lt_sinh.1 hps).trans hsr⟩, trivial⟩, rfl⟩
  push Not at hnear
  exfalso
  obtain ⟨D, hD, hDT⟩ := hc.exists_pos_bound (f := axisRatio P g) (c := max T 0 + 1)
    (d := max (max T 0) C) (by positivity) (continuous_axisRatio P g).continuousOn (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := hT (show T < height g₀ p by linarith [hp.1, le_max_left T 0])
      rw [h.axisRatio_apply hx]
      exact Real.sinh_pos_iff.2 hx.1.1) h.axisRatio_zpow_mul_zpow
  have ht : 0 < min s (Real.arsinh D) / 2 := half_pos (lt_min hs0 (Real.arsinh_pos_iff.2 hD))
  have hts : min s (Real.arsinh D) / 2 < min s (Real.arsinh D) := by linarith
  have hx : ((min s (Real.arsinh D) / 2, 0) : ℝ × ℂ) ∈ tubeDomain s :=
    ⟨⟨ht, hts.trans_le (min_le_left _ _)⟩, trivial⟩
  have hxR := tubeDomain_mono hsR.le hx
  have h1 := hδT (mem_image_of_mem ψ (tubeDomain_mono hsδ hx))
  have h2 : height g₀ (ψ (min s (Real.arsinh D) / 2, 0)) ≤ max (max T 0) C := by
    by_contra hgt
    have h3 := hnear _ (not_le.1 hgt)
    rw [h.axisRatio_apply hxR] at h3
    exact hx.1.2.not_ge (Real.sinh_le_sinh.1 h3)
  have h3 := hDT _ ⟨(show max T 0 + 1 < _ from h1).le, h2⟩
  rw [h.axisRatio_apply hxR, ← Real.arsinh_le_arsinh, Real.arsinh_sinh] at h3
  exact (hts.trans_le (min_le_right _ _)).not_ge h3

end IsTubeChart

end Links5.ConeDeformation

end
