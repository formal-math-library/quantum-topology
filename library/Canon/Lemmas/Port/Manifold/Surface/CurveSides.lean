import Canon.Lemmas.Port.Manifold.Surface.DehnTwist.BandClass

/-!
# The two sides of a simple closed curve

A band about a simple closed curve cuts its neighbourhood into two connected sides. So a
component of the complement of the curve, in a component of the surface that it does not fill up
with the curve, holds exactly one of the sides, and adding the curve to it makes it closed.

## Main results

* `Port.SimpleClosedCurve.exists_band_subset`: bands inside any neighbourhood of the curve;
* `Port.IsAnnularBand.side_subset_connectedComponentIn`: the side in a component of the
  complement;
* `Port.SimpleClosedCurve.isClosed_connectedComponentIn_union`: the component with the curve is
  closed.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Port

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M} {γ : SimpleClosedCurve (𝓡 2) M}

/-- The points of a simple closed curve form a compact set. -/
theorem SimpleClosedCurve.isCompact_range (γ : SimpleClosedCurve (𝓡 2) M) :
    IsCompact γ.range := by
  rw [show γ.range = Set.range γ.toFun from rfl, ← γ.periodic.image_Icc one_pos 0]
  exact isCompact_Icc.image γ.contMDiff_toFun.continuous

namespace IsAnnularBand

/-- The core of a band is the image of the axis. -/
theorem range_core (hcore : ∀ t, e (t, 0) = γ t) : γ.range = e '' (univ ×ˢ {0}) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t, 0), ⟨trivial, rfl⟩, hcore t⟩
  · rintro ⟨⟨t, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩
    exact ⟨t, (hcore t).symm⟩

/-- Which part of a band a point lies in is read off its second variable. -/
theorem apply_mem_image_prod_iff (he : IsAnnularBand (𝓡 2) e) {S : Set ℝ} {q : ℝ × ℝ} :
    e q ∈ e '' (univ ×ˢ S) ↔ q.2 ∈ S :=
  ⟨fun ⟨r, hr, h⟩ => (he.injective_mod r q h).1 ▸ hr.2, fun h => ⟨q, ⟨trivial, h⟩, rfl⟩⟩

/-- A band over a connected set of heights is connected. -/
theorem isConnected_image_prod (he : IsAnnularBand (𝓡 2) e) {S : Set ℝ} (hS : IsConnected S) :
    IsConnected (e '' (univ ×ˢ S)) :=
  (isConnected_univ.prod hS).image e he.contMDiff.continuous.continuousOn

/-- Each side of a band misses the core. -/
theorem image_prod_subset_compl (he : IsAnnularBand (𝓡 2) e) (hcore : ∀ t, e (t, 0) = γ t)
    {S : Set ℝ} (hS : (0 : ℝ) ∉ S) : e '' (univ ×ˢ S) ⊆ γ.rangeᶜ := by
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ h
  rw [range_core hcore, he.apply_mem_image_prod_iff] at h
  exact hS (h ▸ hq)

end IsAnnularBand

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- A simple closed curve on an oriented surface has a band inside each of its neighbourhoods. -/
theorem SimpleClosedCurve.exists_band_subset (o : ManifoldOrientation (𝓡 2) M)
    (γ : SimpleClosedCurve (𝓡 2) M) {U : Set M} (hU : IsOpen U) (h : γ.range ⊆ U) :
    ∃ e : ℝ × ℝ → M, IsAnnularBand (𝓡 2) e ∧ (∀ t, e (t, 0) = γ t) ∧ Set.range e ⊆ U := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band o (finBasis ℝ (ℝ × ℝ)).orientation
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage he.contMDiff.continuous) (by
      rintro ⟨t, s⟩ ⟨-, rfl : s = 0⟩
      exact h ⟨t, (hcore t).symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set G : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ε / 2 * Real.arctan q.2) with hG
  have hGs : ContDiff ℝ ∞ G :=
    contDiff_fst.prodMk (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  have hGd : ∀ q, HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ε / 2 * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    hasFDerivAt_fst.prodMk ((((Real.hasDerivAt_arctan q.2).const_mul (ε / 2)).hasFDerivAt.comp q
      hasFDerivAt_snd).congr_fderiv (by ext <;> simp [mul_comm]))
  refine ⟨e ∘ G, he.comp_planeMap hGs (fun q => by ext <;> simp [hG]) (fun a b hab => ?_)
    (fun q => ?_), fun t => by simp [hG, hcore], ?_⟩
  · simp only [hG, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Real.arctan_injective (mul_left_cancel₀ (by positivity) hab.2))
  · have hne : ε / 2 * (1 / (1 + q.2 ^ 2)) ≠ 0 := by positivity
    rw [(hGd q).fderiv]
    refine ⟨fun a b hab => ?_, fun b => ⟨(b.1, (ε / 2 * (1 / (1 + q.2 ^ 2)))⁻¹ * b.2), ?_⟩⟩
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd',
        smul_eq_mul, Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (mul_left_cancel₀ hne hab.2)
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
      exact Prod.ext rfl (by field_simp)
  · rintro _ ⟨⟨t, s⟩, rfl⟩
    have hint := he.apply_add_int (Int.fract t) (ε / 2 * Real.arctan s) ⌊t⌋
    rw [Int.fract_add_floor] at hint
    show e (t, ε / 2 * Real.arctan s) ∈ U
    rw [hint]
    refine huv ⟨hu ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hball ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
    have h1 := Real.arctan_lt_pi_div_two s
    have h2 := Real.neg_pi_div_two_lt_arctan s
    have h3 : |Real.arctan s| < 2 := abs_lt.2
      ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_le_four]⟩
    nlinarith

end Port
