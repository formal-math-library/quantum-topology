import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.HalfExterior

/-!
# The squeeze on the exterior of a capped tube

The squeeze is a closed embedding of the exterior of a capped tube onto the part of that exterior
in `x₀ ≤ 0`. It fixes the boundary torus over `Re z ≤ 0`, and the points that it takes to
`x₀ = 0` are those over `Re z ≥ 0`.

## Main results

* `Canon.IsCappedTubeMap.image_squeeze`
* `Canon.IsCappedTubeMap.exists_of_squeeze_zero`
-/

noncomputable section

open Set Topology Real

namespace Canon

open CapSqueeze

/-- The points outside the open solid torus of a map of the cylinder. -/
lemma mem_knotExterior_iff (f : Circle × ℂ → SphereThree) {q : SphereThree} :
    q ∈ knotExterior (fun p : SolidTorus => f (p.1, p.2)) ↔
      ∀ (z : Circle) w, ‖w‖ < 1 → f (z, w) ≠ q := by
  simp only [tubeExterior, iUnion_const, mem_compl_iff, mem_image, not_exists, not_and]
  exact ⟨fun h z w hw => h (z, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩) hw,
    fun h p hp => h p.1 p.2 hp⟩

/-- The radius and height under which the exterior of a capped tube is squeezed. -/
structure IsSqueezeSize (η c δ : ℝ) : Prop where
  eta_pos : 0 < η
  eta_le : η ≤ 1
  delta_pos : 0 < δ
  delta_lt : δ < c
  delta_le : δ ≤ 1 / 8

namespace IsCappedTubeMap

variable {η c δ : ℝ} {f : Circle × ℂ → SphereThree} (h : IsCappedTubeMap η c f)
  (hs : IsSqueezeSize η c δ)
include h hs

lemma knotExterior_subset : knotExterior (fun p : SolidTorus => f (p.1, p.2)) ⊆
    {q | q.1 0 < -δ ∨ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ cylinderRadius η ^ 2} := fun q hq => by
  rcases lt_or_ge (q.1 0) (-δ) with h' | h'
  · exact .inl h'
  · exact .inr ((h.mem_exterior_iff hs.eta_pos hs.eta_le hs.delta_lt hs.delta_le h').1
      ((mem_knotExterior_iff f).1 hq))

theorem isClosedEmbedding_squeeze (hf : IsTube fun p : SolidTorus => f (p.1, p.2)) :
    IsClosedEmbedding fun q : knotExterior (fun p : SolidTorus => f (p.1, p.2)) =>
      squeeze δ (cylinderRadius η) q := by
  have hr := cylinderRadius_pos η
  have hr1 := cylinderRadius_lt_one hs.eta_pos
  have hδ1 : δ ≤ 1 := hs.delta_le.trans (by norm_num)
  have : CompactSpace (knotExterior fun p : SolidTorus => f (p.1, p.2)) :=
    isCompact_iff_compactSpace.1 hf.isClosed_knotExterior.isCompact
  exact (((continuousOn_squeeze hs.delta_pos hδ1 hr.le hr1).mono
      (h.knotExterior_subset hs)).domRestrict).isClosedEmbedding
    ((injOn_squeeze hs.delta_pos hδ1 hr.le hr1).mono (h.knotExterior_subset hs)).injective

/-- The squeeze takes the exterior onto its part in `x₀ ≤ 0`. -/
theorem image_squeeze :
    squeeze δ (cylinderRadius η) '' knotExterior (fun p : SolidTorus => f (p.1, p.2)) =
      knotExterior (fun p : SolidTorus => f (p.1, p.2)) ∩ {p | p.1 0 ≤ 0} := by
  have hr := cylinderRadius_pos η
  have hr1 := cylinderRadius_lt_one hs.eta_pos
  have hδ1 : δ ≤ 1 := hs.delta_le.trans (by norm_num)
  have hin : ∀ q : SphereThree, -δ ≤ q.1 0 → q.1 0 ^ 2 + q.1 1 ^ 2 ≤ cylinderRadius η ^ 2 →
      q ∈ knotExterior fun p : SolidTorus => f (p.1, p.2) := fun q hq hc =>
    (mem_knotExterior_iff f).2
      ((h.mem_exterior_iff hs.eta_pos hs.eta_le hs.delta_lt hs.delta_le hq).2 hc)
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨q, hq, rfl⟩
    have hD := h.knotExterior_subset hs hq
    refine ⟨?_, squeeze_apply_zero_nonpos hs.delta_pos hδ1 hr.le hr1 hD⟩
    rcases le_or_gt (q.1 0) (-δ) with h' | h'
    · rwa [squeeze_of_le h']
    · obtain ⟨h1, h2⟩ :=
        squeeze_mem hs.delta_pos hδ1 hr.le hr1 (hD.resolve_left h'.not_gt) h'.le
      exact hin _ h1 h2
  · rcases le_or_gt (p.1 0) (-δ) with h' | h'
    · exact ⟨p, hp.1, squeeze_of_le h'⟩
    · obtain ⟨q, hq, hqc, e⟩ := exists_squeeze_eq hs.delta_pos hδ1 hr.le hr1 hp.2 h'
        ((h.knotExterior_subset hs hp.1).resolve_left h'.not_gt)
      exact ⟨q, hin q hq.le hqc, e⟩

/-- The squeeze fixes the boundary torus over `Re z ≤ 0`. -/
theorem squeeze_eq_self_of_nonpos {z : Circle} (hz : (z : ℂ).re ≤ 0) (w : Circle) :
    squeeze δ (cylinderRadius η) (f (z, w)) = f (z, w) := by
  rcases le_or_gt ((f (z, (w : ℂ))).1 0) (-δ) with h' | h'
  · exact squeeze_of_le h'
  · have hz' : -(1 / 4) ≤ (z : ℂ).re := by
      by_contra hz'
      linarith [h.le_neg z w (not_le.1 hz'), hs.delta_lt]
    rw [h.eq_standard z w hz']
    have hv := standard_discShrink_val η z w
    refine squeeze_eq_self hs.delta_pos (hs.delta_le.trans (by norm_num))
      (cylinderRadius_pos η).le (cylinderRadius_lt_one hs.eta_pos) ?_ ?_
    · simp only [hv, Matrix.cons_val]
      linear_combination cylinderRadius η ^ 2 * sq_re_add_sq_im z
    · simp only [hv, Matrix.cons_val]
      exact mul_nonpos_of_nonneg_of_nonpos (cylinderRadius_pos η).le hz

/-- The squeeze flattens the boundary torus over `Re z ≥ 0` to the plane. -/
theorem squeeze_eq_wallPoint {z : Circle} (hz : 0 ≤ (z : ℂ).re) (w : Circle) :
    (squeeze δ (cylinderRadius η) (f (z, w))).1 = wallPoint η (z : ℂ).im w := by
  rw [h.eq_standard z w (le_trans (by norm_num) hz)]
  exact squeeze_standard_of_re_nonneg hs.eta_pos hs.delta_pos (hs.delta_le.trans (by norm_num))
    hz w

/-- What the squeeze takes to the plane is on the boundary torus over `Re z ≥ 0`. -/
theorem exists_of_squeeze_zero {q : SphereThree}
    (hq : q ∈ knotExterior fun p : SolidTorus => f (p.1, p.2))
    (h0 : (squeeze δ (cylinderRadius η) q).1 0 = 0) :
    ∃ z w : Circle, 0 ≤ (z : ℂ).re ∧ f (z, w) = q := by
  obtain ⟨hq0, hqr⟩ := eq_of_squeeze_zero hs.delta_pos (hs.delta_le.trans (by norm_num))
    (cylinderRadius_pos η).le (cylinderRadius_lt_one hs.eta_pos)
    (h.knotExterior_subset hs hq) h0
  have hA : axisRadiusSq q = cylinderRadius η ^ 2 := hqr
  obtain ⟨⟨z, b⟩, rfl⟩ : q ∈ range standardTubeMap := by
    rw [range_standardTubeMap]
    show 0 < axisRadiusSq q
    rw [hA]
    exact pow_pos (cylinderRadius_pos η) 2
  rw [axisRadiusSq_standardTubeMap, sq_cylinderRadius, one_div, one_div, inv_inj,
    add_right_inj] at hA
  have hη2 : 0 < η ^ 2 := pow_pos hs.eta_pos 2
  obtain ⟨w, hw, hwn⟩ := exists_discShrink_eq hs.eta_pos (b := b) (by rw [hA]; linarith)
  have hw1 : ‖w‖ = 1 := by
    rw [hA, show η ^ 2 / 2 / (η ^ 2 - η ^ 2 / 2) = 1 by
      rw [div_eq_one_iff_eq (by linarith)]; ring,
      Complex.normSq_eq_norm_sq] at hwn
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hwn
  have hz : 0 ≤ (z : ℂ).re := by
    have := mul_nonneg hq0 (sqrt_nonneg (1 + Complex.normSq b))
    simpa [standardTubeMap, SphereThree.mk',
      div_mul_cancel₀ _ (sqrt_pos.2 (one_add_normSq_pos b)).ne'] using this
  refine ⟨z, ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩, hz, ?_⟩
  rw [h.eq_standard z w (le_trans (by norm_num) hz), hw]

end IsCappedTubeMap

end Canon
