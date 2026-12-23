/-
Doubling of volumes at the scale of the curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityRadius
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Immersion
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Lifting
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Riemannian.CurvatureNorm

/-!
# Doubling of volumes

If `|Rm| ≤ r⁻²` on the ball of radius `r` about a point of a closed manifold, then the volume
ratio at the radii `s ≤ c r / 2` is at least a fraction of that at `c r`, for constants of the
dimension, however collapsed the manifold is. In normal coordinates of radius `8 c r` all points
near the centre have about as many preimages as the centre.

* `Riemannian.exists_volume_ball_mul_pow_le`: the comparison.
* `Riemannian.exists_volume_ball_le_mul`: doubling, the case `s = c r / 2`.
-/

open Set Filter Metric MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

/-- **Relative volume of small balls.** There are constants `c` and `L` of the dimension such that
on a closed manifold a ball of radius `r` with `|Rm| ≤ r⁻²` has, about its centre, balls of radius
`s ≤ c r / 2` whose volume over `sⁿ` is at least `1 / L` times that of the ball of radius `c r`
over `(c r)ⁿ`. -/
theorem exists_volume_ball_mul_pow_le (n : ℕ) : ∃ c ∈ Ioc (0 : ℝ) 1, ∃ L : ℝ, 0 < L ∧
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ Riemannian.ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹) →
      ∀ s ∈ Ioc 0 (c * r / 2),
        (Riemannian.volumeMeasure g).real (Riemannian.ball g x (c * r)) * s ^ n ≤
          L * (c * r) ^ n * (Riemannian.volumeMeasure g).real (Riemannian.ball g x s) := by
  obtain ⟨c₀, hc₀, hN⟩ := exists_isNormalMapOn_bounds n
  set c₁ := min 1 c₀
  have hc₁ : 0 < c₁ := lt_min one_pos hc₀
  have hc₁1 : c₁ ≤ 1 := min_le_left _ _
  refine ⟨c₁ / 8, ⟨by positivity, by linarith⟩, 16 ^ n, by positivity, fun {M} _ _ _ _ _ _ _
    g x r hr hRm σ hσ => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set ρ := c₁ * r with hρdef
  have hρ : 0 < ρ := mul_pos hc₁ hr
  rw [show c₁ / 8 * r = ρ / 8 by rw [hρdef]; ring] at hσ ⊢
  -- normal coordinates
  have : IsContinuousRiemannianBundle (Space n) (fun x : M => TangentSpace (𝓡 n) x) :=
    isContinuousRiemannianBundle g
  have hclosed : IsClosed {y | Manifold.riemannianEDist (𝓡 n) x y ≤ ENNReal.ofReal ρ} := by
    let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) M
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  obtain ⟨ψ, hψ⟩ := exists_isNormalMapOn g x (r := ρ) hclosed.isCompact
  have hsup : ∀ m, ∃ C, ∀ y, Global.derivSq g m y ≤ C := fun m => by
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image (Global.contMDiff_derivSq g m).continuous.continuousOn
    exact ⟨C, fun y => hC ⟨y, mem_univ y, rfl⟩⟩
  choose C hC using hsup
  set C' : ℕ → ℝ := fun m => if m = 0 then ((r ^ 2)⁻¹) ^ 2 else C m
  obtain ⟨k, hk⟩ := hN ρ C' (by
    simp only [C', ↓reduceIte]
    rw [hρdef, mul_pow, ← mul_assoc, mul_comm (_ ^ 2) (c₁ ^ 4), mul_assoc,
      show ((r ^ 2)⁻¹) ^ 2 * r ^ 4 = 1 by field_simp, mul_one]
    exact (pow_le_of_le_one hc₁.le hc₁1 (by norm_num)).trans (min_le_right _ _))
  obtain ⟨hmet, hbd⟩ := hk g x ψ hψ fun m y hy => by
    rcases eq_or_ne m 0 with rfl | hm
    · have hball : y ∈ Riemannian.ball g x r :=
        hy.trans_le (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hr.le hc₁1))
      have h := hRm y hball
      rw [Global.curvatureNorm_eq_sqrt_derivSq_zero, Real.sqrt_le_left (by positivity)] at h
      simpa [C'] using h
    · simpa [C', hm] using hC m y
  set G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun y => comapForm ψ g y
  have hlo : ∀ y ∈ Metric.ball (0 : Space n) ρ, ∀ v, ‖v‖ ^ 2 ≤ 2 * G y v v := fun y hy v => by
    have h1 : 1 / 2 * ‖v‖ ^ 2 ≤ G y v v := ((hbd y hy).2.1 v).1
    linarith
  have hpull : ∀ y ∈ Metric.ball (0 : Space n) ρ, ∀ u v, G y u v =
      g.inner (ψ y) (mfderiv (𝓡 n) (𝓡 n) ψ y u) (mfderiv (𝓡 n) (𝓡 n) ψ y v) := fun _ _ _ _ => rfl
  have hB : IsBranched ψ G ρ := isBranched_of_pullback hψ.contMDiffOn hmet.toIsMetricOn hpull hlo
    fun y hy v => ((hbd y hy).2.1 v).2
  have hexp : IsExpandingOn ψ (Metric.ball (0 : Space n) ρ) √2 := by
    refine ⟨Metric.isOpen_ball, hψ.contMDiffOn, fun z hz => ⟨(hbd z hz).1, ?_⟩, by positivity,
      fun z hz v => ?_⟩
    · exact LinearMap.surjective_of_injective
        (V := Space n) (f := (show Space n →L[ℝ] Space n from mfderiv (𝓡 n) (𝓡 n) ψ z).toLinearMap)
        (hbd z hz).1
    · rw [← ofReal_norm, enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2),
        ← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq (norm_nonneg v)]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hlo z hz v))
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  -- the preimages of the centre
  have hfin : (Metric.closedBall (0 : Space n) (ρ / 4) ∩ ψ ⁻¹' {x}).Finite := by
    set Z := Metric.closedBall (0 : Space n) (ρ / 4) ∩ ψ ⁻¹' {x}
    have hsub : Metric.closedBall (0 : Space n) (ρ / 4) ⊆ Metric.ball 0 ρ :=
      Metric.closedBall_subset_ball (by linarith)
    have hZ : IsCompact Z := (isCompact_closedBall _ _).of_isClosed_subset
      ((hψ.contMDiffOn.continuousOn.mono hsub).preimage_isClosed_of_isClosed
        Metric.isClosed_closedBall isClosed_singleton) inter_subset_left
    choose V hV _ hVinj using fun z : Z => hB.exists_injOn (hsub z.2.1)
    obtain ⟨t, ht⟩ := hZ.elim_nhds_subcover' (fun z hz => V ⟨z, hz⟩) fun z hz => hV ⟨z, hz⟩
    refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (ht hz)
    exact ⟨a, ha, (hVinj a (mem_of_mem_nhds (hV a)) hza (a.2.2.trans hz.2.symm))⟩
  set Z := hfin.toFinset
  have hZ1 : 0 < Z.card := Finset.card_pos.2 ⟨0, hfin.mem_toFinset.2
    ⟨Metric.mem_closedBall_self (by linarith), hψ.map_zero⟩⟩
  set N := Z.card
  set μ := Riemannian.volumeMeasure g
  have : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  -- the points near the centre have at least as many preimages
  have hup : (N : ℝ≥0∞) * μ (Riemannian.ball g x (ρ / 8)) ≤
      ENNReal.ofReal (√2 ^ n) * volume (Metric.ball (0 : Space n) ρ) := by
    refine mul_volumeMeasure_le hB hψ.contMDiffOn hpull fun q hq => ?_
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hq
    obtain ⟨T, hT, hTq⟩ := hexp.exists_preimage_map hγ hlen (S := (Z : Set (Space n)))
      fun z hz => by
        obtain ⟨hz1, hz2⟩ := hfin.mem_toFinset.1 hz
        refine ⟨hz2.trans hγ0.symm, fun w hw => ?_⟩
        rw [mem_closedBall_iff_norm] at hw
        rw [mem_closedBall_zero_iff] at hz1
        rw [mem_ball_zero_iff]
        linarith [norm_le_norm_add_norm_sub' w z,
          mul_le_mul_of_nonneg_right h2 (show 0 ≤ ρ / 8 by linarith)]
    refine ⟨fun i => T (Z.equivFin.symm i), fun i j h =>
      Z.equivFin.symm.injective (Subtype.ext (hT (Z.equivFin.symm i).2 (Z.equivFin.symm j).2 h)),
      fun i => ⟨?_, ((hTq _ (Z.equivFin.symm i).2).1.trans hγ1)⟩⟩
    have hz := (hfin.mem_toFinset.1 (Z.equivFin.symm i).2).1
    have hd := (hTq _ (Z.equivFin.symm i).2).2
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' (T (Z.equivFin.symm i)) (Z.equivFin.symm i : Space n),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ ρ / 8 by linarith)]
  -- and at most as many
  have hσρ : σ ≤ ρ / 16 := hσ.2.trans_eq (by ring)
  have hdist : ∀ a ∈ Metric.ball (0 : Space n) σ, ψ a ∈ Riemannian.ball g x σ :=
    fun a ha => (hψ.riemannianEDist_le (Metric.ball_subset_ball (by linarith) ha)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hσ.1).2 (mem_ball_zero_iff.1 ha))
  have hlow : volume (Metric.ball (0 : Space n) σ) ≤
      ENNReal.ofReal (√2 ^ n) * N * μ (Riemannian.ball g x σ) := by
    refine (volume_le_mul_volumeMeasure hB hψ.contMDiffOn hpull hσ.1 (by linarith)
      fun t ht heq => ?_).trans (mul_le_mul_right
        (measure_mono (show ψ '' Metric.ball 0 σ ⊆ Riemannian.ball g x σ from
          image_subset_iff.2 hdist)) _)
    rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    have hda : Manifold.riemannianEDist (𝓡 n) (ψ a) x < ENNReal.ofReal σ := by
      rw [Manifold.riemannianEDist_comm]
      exact hdist a (ht ha)
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hda
    obtain ⟨T, hT, hTx⟩ := hexp.exists_preimage_map hγ hlen (S := (t : Set (Space n)))
      fun z hz => ⟨(heq z hz a ha).trans hγ0.symm, fun w hw => by
        have hz' := mem_ball_zero_iff.1 (ht hz)
        rw [mem_closedBall_iff_norm] at hw
        rw [mem_ball_zero_iff]
        linarith [norm_le_norm_add_norm_sub' w z, mul_le_mul_of_nonneg_right h2 hσ.1.le]⟩
    refine Finset.card_le_card_of_injOn T (fun z hz => hfin.mem_toFinset.2 ⟨?_,
      (hTx z hz).1.trans hγ1⟩) hT
    have hz' := mem_ball_zero_iff.1 (ht hz)
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' (T z) z, (hTx z hz).2,
      mul_le_mul_of_nonneg_right h2 hσ.1.le]
  -- comparison
  have hv : ∀ t, 0 < t → (volume (Metric.ball (0 : Space n) t)).toReal =
      t ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal := fun t ht => by
    rw [Measure.addHaar_ball_of_pos volume _ ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  set v := (volume (Metric.ball (0 : Space n) 1)).toReal
  have hv0 : 0 < v := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have e1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hup
  have e2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top N)) (measure_ne_top μ _)) hlow
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ √2 ^ n by positivity), hv _ hρ, hv _ hσ.1] at e1 e2
  refine le_of_mul_le_mul_left ?_ (mul_pos hv0 (Nat.cast_pos.2 hZ1 : (0 : ℝ) < N))
  have e3 : (√2 ^ n) * (√2 ^ n) = (2 : ℝ) ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
  calc v * N * (μ.real (Riemannian.ball g x (ρ / 8)) * σ ^ n)
      = (σ ^ n * v) * (N * μ.real (Riemannian.ball g x (ρ / 8))) := by ring
    _ ≤ (√2 ^ n * N * μ.real (Riemannian.ball g x σ)) * (√2 ^ n * (ρ ^ n * v)) :=
        mul_le_mul e2 e1 (by positivity) (by positivity)
    _ = (√2 ^ n * √2 ^ n) * ρ ^ n * (v * N * μ.real (Riemannian.ball g x σ)) := by ring
    _ = _ := by
        rw [e3, ← mul_pow, ← mul_pow, show (16 : ℝ) * (ρ / 8) = 2 * ρ by ring]
        ring

/-- **Doubling.** There are constants `c` and `L` of the dimension such that on a closed manifold
a ball of radius `r` with `|Rm| ≤ r⁻²` has, about its centre, a ball of radius `c r` of volume at
most `L` times that of its half. -/
theorem exists_volume_ball_le_mul (n : ℕ) : ∃ c ∈ Ioc (0 : ℝ) 1, ∃ L : ℝ, 0 < L ∧
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ Riemannian.ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹) →
        (Riemannian.volumeMeasure g).real (Riemannian.ball g x (c * r)) ≤
          L * (Riemannian.volumeMeasure g).real (Riemannian.ball g x (c * r / 2)) := by
  obtain ⟨c, hc, L, hL, h⟩ := exists_volume_ball_mul_pow_le n
  refine ⟨c, hc, L * 2 ^ n, by positivity, fun {M} _ _ _ _ _ _ _ g x r hr hRm => ?_⟩
  have hcr : 0 < c * r := mul_pos hc.1 hr
  have := h g x r hr hRm (c * r / 2) ⟨half_pos hcr, le_rfl⟩
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at this
  exact le_of_mul_le_mul_right (this.trans_eq (by ring)) (pow_pos hcr n)

end Riemannian
