import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.AxisProjection
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover

/-!
# Retracting a cusp into a small set

A map that high in a cusp approaches a point, a line with null periods or the ideal point of a
frame can be moved there along segments, equivariantly for isometries fixing the point, the line or
the frame, into a set that a group carries into one of arbitrarily small measure.

## Main results

* `Canon.UpperHalfSpace3.min_height_le_height_segmentPoint`: horoballs are convex.
* `Canon.UpperHalfSpace3.exists_collar_of_point`
* `Canon.UpperHalfSpace3.exists_collar_of_axis`
* `Canon.UpperHalfSpace3.exists_collar_of_parabolic`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped MatrixGroups ENNReal

namespace Canon.UpperHalfSpace3

variable {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {Λ : Set (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {F F₀ : UpperHalfSpace3 → UpperHalfSpace3}
  {g : SL(2, ℂ)}

/-- A segment stays at least as high as the lower of its ends. -/
theorem min_height_le_height_segmentPoint (p q : UpperHalfSpace3) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : min p.height q.height ≤ (segmentPoint p q τ).height := by
  set x := (1 - τ) • lorentzPoint p + τ • lorentzPoint q with hxdef
  have hx : x ∈ timelike := segmentForm_mem_timelike p q hτ
  have hτ' := sub_nonneg.2 hτ.2
  have hxx : 1 ≤ formInner x x := by
    rw [← formBilin_apply, hxdef]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, formBilin_apply,
      formInner_lorentzPoint, dist_self, Real.cosh_zero, smul_eq_mul, dist_comm q p]
    nlinarith [mul_nonneg (mul_nonneg hτ' hτ.1) (sub_nonneg.2 (Real.one_le_cosh (dist p q)))]
  have h1 : ∀ z : UpperHalfSpace3, lorentzPoint z 1 = z.height⁻¹ := fun z => by
    simp [lorentzPoint_eq]
  set m := min p.height q.height
  have hm : 0 < m := lt_min p.height_pos q.height_pos
  rw [← inv_le_inv₀ (segmentPoint p q τ).height_pos hm, ← h1,
    show segmentPoint p q τ = rayPoint x from rfl, lorentzPoint_rayPoint hx, Pi.smul_apply,
    smul_eq_mul]
  have hx1 : x 1 ≤ m⁻¹ := by
    simp only [hxdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
    calc (1 - τ) * p.height⁻¹ + τ * q.height⁻¹ ≤ (1 - τ) * m⁻¹ + τ * m⁻¹ := by
          gcongr
          · exact min_le_left _ _
          · exact hτ.1
          · exact min_le_right _ _
      _ = m⁻¹ := by ring
  have hx0 : 0 ≤ x 1 := by
    simp only [hxdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
    exact add_nonneg (mul_nonneg hτ' (inv_nonneg.2 p.height_pos.le))
      (mul_nonneg hτ.1 (inv_nonneg.2 q.height_pos.le))
  exact (mul_le_of_le_one_left hx0 (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hxx))).trans hx1

/-- A retraction with segments in its image gives a collar of arbitrarily small measure if the
group carries the image into a compact null set and the map approaches the image. -/
theorem exists_collar_of_retraction (R : C(UpperHalfSpace3, UpperHalfSpace3))
    (hR : ∀ u ∈ Λ, ∀ y, u (R y) = R (u y))
    (hconv : ∀ y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R y) (R y') τ ∈ range R)
    {S : Set UpperHalfSpace3} (hS : IsCompact S) (hS0 : hyperbolicMeasure S = 0)
    (hRS : ∀ y ∈ range R, ∃ δ : Δ, δ.1 y ∈ S)
    (hlim : ∀ ε > (0 : ℝ), ∃ T, ∀ x, T < (g⁻¹ • x).height → dist (F x) (R (F x)) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : C(UpperHalfSpace3, UpperHalfSpace3)) (C A : Set UpperHalfSpace3) (T : ℝ),
      hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧ (∀ u ∈ Λ, ∀ y, u (R y) = R (u y)) ∧
      (∀ x, T < (g⁻¹ • x).height → ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (F x) (R (F x)) τ ∈ C) ∧
      (∀ y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R y) (R y') τ ∈ C) ∧
      ∀ y ∈ C, ∃ δ : Δ, δ.1 y ∈ A := by
  have hlim0 : Tendsto (fun r => hyperbolicMeasure (Metric.cthickening r S)) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
    rw [← hS0]
    exact (tendsto_measure_cthickening_of_isClosed
      ⟨1, one_pos, hyperbolicMeasure_ne_top_of_isCompact hS.cthickening⟩
      hS.isClosed).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hrA, hr : 0 < r⟩ := ((hlim0.eventually_le_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by simpa)).and self_mem_nhdsWithin).exists
  obtain ⟨T, hT⟩ := hlim r hr
  refine ⟨R, {y | ∃ z ∈ range R, dist y z ≤ r}, Metric.cthickening r S, T, hrA, hR,
    fun x hx τ hτ => ⟨_, mem_range_self _, (dist_segmentPoint_le _ _ hτ).trans (hT x hx).le⟩,
    fun y y' τ hτ => ⟨_, hconv y y' τ hτ, (dist_self _).trans_le hr.le⟩, fun y ⟨z, hz, hd⟩ => ?_⟩
  obtain ⟨δ, hδ⟩ := hRS z hz
  exact ⟨δ, Metric.mem_cthickening_of_dist_le _ _ _ _ hδ (le_of_eq_of_le (δ.1.dist_eq _ _) hd)⟩

/-- A collar at a point that the isometries fix. -/
theorem exists_collar_of_point {p : UpperHalfSpace3} (hΛ : ∀ u ∈ Λ, u p = p)
    (hlim : ∀ ε > (0 : ℝ), ∃ T, ∀ x, T < (g⁻¹ • x).height → dist (F x) p < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : C(UpperHalfSpace3, UpperHalfSpace3)) (C A : Set UpperHalfSpace3) (T : ℝ),
      hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧ (∀ u ∈ Λ, ∀ y, u (R y) = R (u y)) ∧
      (∀ x, T < (g⁻¹ • x).height → ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (F x) (R (F x)) τ ∈ C) ∧
      (∀ y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R y) (R y') τ ∈ C) ∧
      ∀ y ∈ C, ∃ δ : Δ, δ.1 y ∈ A := by
  refine exists_collar_of_retraction (.const _ p) (fun u hu _ => hΛ u hu)
    (fun y y' τ _ => ⟨p, ?_⟩) (isCompact_singleton (x := p)) ?_ (fun y hy => ⟨1, ?_⟩) hlim hε
  · simp only [ContinuousMap.const_apply]
    rw [segmentPoint, ← add_smul, sub_add_cancel, rayPoint_smul_lorentzPoint one_pos]
  · exact withDensity_absolutelyContinuous _ _ (by
      rw [measurableEmbedding_toEuclidean.comap_apply, image_singleton, measure_singleton])
  · obtain ⟨_, rfl⟩ := hy
    rfl

/-- A collar at an axis of the group whose ends the isometries fix. -/
theorem exists_collar_of_axis {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂)
    (hΛ : ∀ u ∈ Λ, u • l₁ = l₁ ∧ u • l₂ = l₂) (e : Δ) {c : ℝ} (hc : 1 < c)
    (h₁ : formAction e.1 l₁.1 = c • l₁.1) (h₂ : formAction e.1 l₂.1 = c⁻¹ • l₂.1)
    (hlim : ∀ ε > (0 : ℝ), ∃ T, ∀ x, T < (g⁻¹ • x).height →
      dist (F x) (axisProjection l₁ l₂ (F x)) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : C(UpperHalfSpace3, UpperHalfSpace3)) (C A : Set UpperHalfSpace3) (T : ℝ),
      hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧ (∀ u ∈ Λ, ∀ y, u (R y) = R (u y)) ∧
      (∀ x, T < (g⁻¹ • x).height → ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (F x) (R (F x)) τ ∈ C) ∧
      (∀ y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R y) (R y') τ ∈ C) ∧
      ∀ y ∈ C, ∃ δ : Δ, δ.1 y ∈ A := by
  obtain ⟨S, hS, hS0, hSmem⟩ := exists_segment hl e.1 hc h₁ h₂
  refine exists_collar_of_retraction ⟨_, continuous_axisProjection hl⟩
    (fun u hu y => map_axisProjection hl u (hΛ u hu).1 (hΛ u hu).2 y)
    (fun y y' τ hτ => axisProjection_segmentPoint hl y y' hτ) hS hS0 (fun y hy => ?_) hlim hε
  obtain ⟨k, hk⟩ := hSmem y hy
  exact ⟨e ^ k, by rwa [SubgroupClass.coe_zpow]⟩

/-- A collar at the ideal point of a frame, when the group carries high points of the frame into
small sets. A second map that goes high in the frame is fixed by the retraction. -/
theorem exists_collar_of_parabolic (g' : SL(2, ℂ)) (hΛ : ∀ u ∈ Λ, ∃ w, u = frameTranslation g' w)
    (hsmall : ∀ ε > (0 : ℝ), ∃ (H : ℝ) (A : Set UpperHalfSpace3), 0 < H ∧
      hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧ ∀ y, H < (g'⁻¹ • y).height → ∃ δ : Δ, δ.1 y ∈ A)
    (hlim : ∀ L, ∃ T, ∀ x, T < (g⁻¹ • x).height → L < (g'⁻¹ • F x).height)
    (hlim₀ : ∀ L, ∃ T, ∀ x, T < (g⁻¹ • x).height → L < (g'⁻¹ • F₀ x).height)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : C(UpperHalfSpace3, UpperHalfSpace3)) (C A : Set UpperHalfSpace3) (T : ℝ),
      hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧ (∀ u ∈ Λ, ∀ y, u (R y) = R (u y)) ∧
      (∀ x, T < (g⁻¹ • x).height → ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (F x) (R (F x)) τ ∈ C) ∧
      (∀ y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R y) (R y') τ ∈ C) ∧
      (∀ y ∈ C, ∃ δ : Δ, δ.1 y ∈ A) ∧
      ∀ x, T < (g⁻¹ • x).height → R (F₀ x) = F₀ x := by
  obtain ⟨H, A, hH, hA, hmem⟩ := hsmall ε hε
  obtain ⟨T, hT⟩ := hlim (H + 1)
  obtain ⟨T₀, hT₀⟩ := hlim₀ (H + 1)
  let raise : UpperHalfSpace3 → UpperHalfSpace3 := fun z =>
    ⟨z.base, max z.height (H + 1), lt_max_of_lt_left z.height_pos⟩
  have hraise : Continuous raise := isInducing_toEuclidean.continuous_iff.2 (by
    have h0 : Continuous fun z : UpperHalfSpace3 => z.base.re :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_toEuclidean
    have h1 : Continuous fun z : UpperHalfSpace3 => z.base.im :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_toEuclidean
    have h2 : Continuous fun z : UpperHalfSpace3 => max z.height (H + 1) :=
      continuous_height.max continuous_const
    show Continuous fun z => (raise z).toEuclidean
    simp only [toEuclidean, raise]
    fun_prop)
  let R : C(UpperHalfSpace3, UpperHalfSpace3) :=
    ⟨fun y => g' • raise (g'⁻¹ • y), (continuous_const_smul g').comp
      (hraise.comp (continuous_const_smul g'⁻¹))⟩
  have hRh : ∀ y, H + 1 ≤ (g'⁻¹ • R y).height := fun y => by
    show H + 1 ≤ (g'⁻¹ • g' • raise (g'⁻¹ • y)).height
    rw [inv_smul_smul]
    exact le_max_right _ _
  have hfix : ∀ y, H + 1 < (g'⁻¹ • y).height → R y = y := fun y hy => by
    show g' • raise (g'⁻¹ • y) = y
    conv_rhs => rw [← smul_inv_smul g' y]
    congr 1
    ext1
    · rfl
    · exact max_eq_left hy.le
  have hseg : ∀ p q τ, τ ∈ Icc (0 : ℝ) 1 → H + 1 ≤ (g'⁻¹ • p).height →
      H + 1 ≤ (g'⁻¹ • q).height → H + 1 ≤ (g'⁻¹ • segmentPoint p q τ).height :=
    fun p q τ hτ hp hq => by
      rw [← toIsometryEquiv_apply, map_segmentPoint _ p q hτ, toIsometryEquiv_apply,
        toIsometryEquiv_apply]
      exact (le_min hp hq).trans (min_height_le_height_segmentPoint _ _ hτ)
  refine ⟨R, {y | H + 1 ≤ (g'⁻¹ • y).height}, A, max T T₀, hA, fun u hu y => ?_,
    fun x hx τ hτ => hseg _ _ τ hτ (hT x ((le_max_left _ _).trans_lt hx)).le (hRh _),
    fun y y' τ hτ => hseg _ _ τ hτ (hRh y) (hRh y'), fun y hy => hmem y (by
      have hy' : H + 1 ≤ (g'⁻¹ • y).height := hy
      linarith), fun x hx => hfix _ (hT₀ x ((le_max_right _ _).trans_lt hx))⟩
  obtain ⟨w, rfl⟩ := hΛ u hu
  show frameTranslation g' w (g' • raise (g'⁻¹ • y)) = g' • raise (g'⁻¹ • frameTranslation g' w y)
  refine MulAction.injective g'⁻¹ ?_
  dsimp only
  rw [inv_smul_frameTranslation, inv_smul_smul, inv_smul_smul, inv_smul_frameTranslation]
  ext1
  · simp [raise, translationMatrix_smul_base]
  · simp [raise, translationMatrix_smul_height]

end Canon.UpperHalfSpace3

end
