/-
The volume of thin tubes about a holomorphic curve near one of its points.
-/
import Canon.Lemmas.Manifold.FrameVolumeTube
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal

/-!
# The volume near a point of the curve

Near a point of the curve of zeros of a normal section `σ` the volume of the set where `|σ| ≤ r` is
at most a multiple of `r ^ 2`, and the part where `σ` points in a given direction is not much
smaller.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_measure_tube_le`: the bound from above.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_le_measure_sector`: the bound from below.
-/

open Filter Manifold MeasureTheory Module MonopoleFloer FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot SeibergWitten.LargeField Set
open scoped ContDiff ENNReal Manifold Matrix NNReal Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface.IsNormalSection

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0)

/-- The component of a spinor in the line at a point. -/
private def linePart (v n : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ℍ[ℝ] →L[ℝ] lineSpace v n :=
  (alphaMap v n).codRestrict _ (isProj_alphaMap hv hn).map_mem

include hn hn1 hv hv1 hσ hp h0

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem regular : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, lineSpace (v p.1 p.2) (direction he u p.2)) ∞
        (fun q : ℝ × Y => linePart _ _ (hv1 p.1 p.2) (hn1 p.2) (σ q.1 q.2)) ∧
    Function.Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, lineSpace (v p.1 p.2) (direction he u p.2))
        (fun q : ℝ × Y => linePart _ _ (hv1 p.1 p.2) (hn1 p.2) (σ q.1 q.2)) p) := by
  refine ⟨(linePart _ _ (hv1 p.1 p.2) (hn1 p.2)).contMDiff.comp hσ.contMDiff,
    fun w : lineSpace (v p.1 p.2) (direction he u p.2) => ?_⟩
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => σ q.1 q.2) p :=
    hσ.contMDiff.mdifferentiableAt (by simp)
  have h2 := ((linePart _ _ (hv1 p.1 p.2) (hn1 p.2)).hasMFDerivAt.comp p h1.hasMFDerivAt).mfderiv
  refine ⟨tangentVector e p (normalVector e σ p.1 p.2 w), ?_⟩
  have h3 := hσ.derivMap_normalVector hn hv h0 hp w.2
  rw [derivMap_apply, pathDeriv_eq_mfderiv h1.hasMFDerivAt] at h3
  refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ]
    lineSpace (v p.1 p.2) (direction he u p.2) =>
      L (tangentVector e p (normalVector e σ p.1 p.2 w))) h2).trans ?_
  refine (congrArg (linePart _ _ (hv1 p.1 p.2) (hn1 p.2)) h3).trans (Subtype.ext ?_)
  exact (isProj_alphaMap (hv1 p.1 p.2) (hn1 p.2)).map_id w w.2

/-- **Thin tubes** about the curve. -/
theorem exists_measure_tube_le : ∃ U ∈ 𝓝 p, ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ r, 0 ≤ r → r ≤ r₀ →
    (volume.prod (frameVolume e)) {q ∈ U | ‖σ q.1 q.2‖ ≤ r} ≤ ENNReal.ofReal (C * r ^ 2) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨h1, h2⟩ := regular hn hn1 hv hv1 hσ hp h0
  obtain ⟨U, hU, C, r₀, hr₀, h3⟩ := exists_frameVolume_tube_le (isLocalFrameOn_product he) h1
    (by rw [h0, map_zero]) h2
  refine ⟨U, hU, C, r₀, C.coe_nonneg, hr₀, fun r hr hrr => ?_⟩
  have h4 := h3 r hr hrr
  rw [finrank_lineSpace (hv1 p.1 p.2) (hn1 p.2), show frameVolume (cylinderFrame e) =
    volume.prod (frameVolume e) from frameVolume_cylinderFrame he] at h4
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine (measure_mono ?_).trans h4
  refine fun q hq => ⟨hq.1, le_trans ?_ hq.2⟩
  have h5 := norm_sq_eq (φ := σ q.1 q.2) (hv1 p.1 p.2) (hn1 p.2)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h5]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The part of the tubes** where the section points in a given direction. -/
theorem exists_le_measure_sector {A : ℍ[ℝ]}
    (hA : imQ (v p.1 p.2) * A = A * imQ (direction he u p.2)) (hA0 : A ≠ 0) {W : Set (ℝ × Y)}
    (hW : W ∈ 𝓝 p) : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ r, 0 ≤ r → r ≤ r₀ →
      ENNReal.ofReal (c * r ^ 2) ≤ (volume.prod (frameVolume e))
        {q ∈ W | ‖σ q.1 q.2‖ ≤ r ∧ ‖A‖ / 8 * r ≤ ⟪σ q.1 q.2, A⟫} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨h1, h2⟩ := regular hn hn1 hv hv1 hσ hp h0
  set L := linePart _ _ (hv1 p.1 p.2) (hn1 p.2)
  have hL (w : ℍ[ℝ]) : (L w : ℍ[ℝ]) = alphaMap (v p.1 p.2) (direction he u p.2) w := rfl
  have h3 : ∀ᶠ q : ℝ × Y in 𝓝 p, ‖σ q.1 q.2‖ ≤ 2 * ‖L (σ q.1 q.2)‖ := by
    have h4 : Continuous fun q : ℝ × Y => ‖alphaMap (v q.1 q.2) (direction he u q.2) -
        alphaMap (v p.1 p.2) (direction he u p.2)‖ :=
      (continuous_norm (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ])).comp
        ((contMDiff_alphaMap (he := he) hn hv).continuous.sub continuous_const)
    have h5 : ‖alphaMap (v p.1 p.2) (direction he u p.2) -
        alphaMap (v p.1 p.2) (direction he u p.2)‖ < 1 / 2 :=
      (norm_eq_zero (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ]).2 (sub_self _)).trans_lt (half_pos one_pos)
    filter_upwards [(h4.tendsto p).eventually_lt_const h5] with q hq
    have h5 := (isProj_alphaMap (hv1 q.1 q.2) (hn1 q.2)).map_id (σ q.1 q.2) (hσ.imQ_mul q.1 q.2)
    have h6 := (alphaMap (v q.1 q.2) (direction he u q.2) -
      alphaMap (v p.1 p.2) (direction he u p.2)).le_of_opNorm_le hq.le (σ q.1 q.2)
    have h7 := norm_add_le (σ q.1 q.2 - L (σ q.1 q.2)) (L (σ q.1 q.2))
    rw [sub_apply, ← hL] at h6
    replace h6 := (congrArg (fun x => ‖x - (L (σ q.1 q.2) : ℍ[ℝ])‖) h5).symm.trans_le h6
    rw [sub_add_cancel] at h7
    linarith [show ‖(L (σ q.1 q.2) : ℍ[ℝ])‖ = ‖L (σ q.1 q.2)‖ from rfl]
  obtain ⟨C, r₀, hr₀, h4⟩ := exists_le_frameVolume_tube (isLocalFrameOn_product he) h1
    (by rw [h0, map_zero]) h2 (inter_mem hW h3)
  set a : lineSpace (v p.1 p.2) (direction he u p.2) := ⟨A, hA⟩
  have ha : 0 < ‖A‖ := norm_pos_iff.2 hA0
  refine ⟨1 / (64 * (C + 1)), r₀, by positivity, hr₀, fun r hr hrr => ?_⟩
  have h5 : ‖(r / (4 * ‖A‖)) • a‖ = r / 4 := by
    rw [norm_smul, show ‖a‖ = ‖A‖ from rfl, Real.norm_of_nonneg (by positivity)]
    field_simp
  have h6 := h4 (r / 8) ((r / (4 * ‖A‖)) • a) (by positivity) (by linarith) (by linarith)
  rw [finrank_lineSpace (hv1 p.1 p.2) (hn1 p.2), show frameVolume (cylinderFrame e) =
    volume.prod (frameVolume e) from frameVolume_cylinderFrame he] at h6
  have h7 : ENNReal.ofReal ((r / 8) ^ 2) ≤ (C + 1) * (volume.prod (frameVolume e))
      {q ∈ W | ‖σ q.1 q.2‖ ≤ r ∧ ‖A‖ / 8 * r ≤ ⟪σ q.1 q.2, A⟫} := by
    refine h6.trans (mul_le_mul' le_self_add (measure_mono fun q hq => ?_))
    obtain ⟨⟨hqW, hq1 : ‖σ q.1 q.2‖ ≤ 2 * ‖L (σ q.1 q.2)‖⟩,
      hq2 : ‖L (σ q.1 q.2) - (r / (4 * ‖A‖)) • a‖ ≤ r / 8⟩ := hq
    refine ⟨hqW, ?_, ?_⟩
    · have h8 := norm_add_le (L (σ q.1 q.2) - (r / (4 * ‖A‖)) • a) ((r / (4 * ‖A‖)) • a)
      rw [sub_add_cancel] at h8
      linarith
    · have h8 : ⟪σ q.1 q.2, A⟫ = ⟪(L (σ q.1 q.2) : ℍ[ℝ]), A⟫ := by
        rw [hL, inner_alphaMap]
        exact congrArg (inner ℝ _) ((isProj_alphaMap (hv1 p.1 p.2) (hn1 p.2)).map_id A hA).symm
      replace hq2 : ‖(L (σ q.1 q.2) : ℍ[ℝ]) - (r / (4 * ‖A‖)) • A‖ ≤ r / 8 := hq2
      have h9 := (abs_le.1 ((abs_real_inner_le_norm _ A).trans
        (mul_le_mul_of_nonneg_right hq2 (norm_nonneg A)))).1
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h9
      have h10 : r / (4 * ‖A‖) * ‖A‖ ^ 2 = r / 4 * ‖A‖ := by field_simp
      rw [h8]
      linarith
  have h8 : (C + 1 : ℝ≥0∞) = ENNReal.ofReal (C + 1) := by
    rw [ENNReal.ofReal_add C.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one]
  have h9 : 0 < (C + 1 : ℝ) := by positivity
  rw [h8, mul_comm, ← ENNReal.div_le_iff (by simpa using h9) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_div_of_pos h9] at h7
  refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_) h7
  field_simp
  ring

end SeibergWitten.VortexSurface.IsNormalSection
