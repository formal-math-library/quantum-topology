/-
Caps in terms of balls and punctured projective spaces.
-/
import Canon.Lemmas.Links3.Proofs.RicciFlow.CapCore
import Canon.Lemmas.Links3.RicciFlow.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.Necks.Inversion
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# Caps

The arguments about Ricci flow describe a cap by its core: this is a compact ball or projective
space less an open ball, bounded by the middle sphere of a neck, the inner half of which lies in the
core. For `Published3.RicciFlow.IsCap` the cap is an open ball or projective space without a point,
and the core is what remains when the end is taken away. That the core has the form that the
arguments use is a theorem on three-manifolds.

* `Published3.RicciFlow.IsCap.isBallWith_or_isPuncturedWith`: the core of a cap.
* `Published3.RicciFlow.exists_isCapPoint_surgery`: the points in the core of a cap of good quality
  are cap points of the arguments.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Set Metric Topology Riemannian.Coord TopologicalSpace

noncomputable section

namespace Published3.RicciFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {ε C Q : ℝ} {U : Opens M} {φ ψ : Space 3 → M}

omit [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] in
/-- The middle sphere of a neck in its chart. -/
private theorem range_neckChart_zero (ψ : Space 3 → M) :
    (range fun s => _root_.Riemannian.Surgery.neckChart (√2 * ε) 0 ψ (s, 0)) =
      ψ '' sphere (0 : Space 3) 1 := by
  rw [image_eq_range]
  exact congrArg range (funext fun s => by
    simp [_root_.Riemannian.Surgery.neckChart, _root_.Riemannian.Surgery.neckHeight])

omit [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of a neck in its chart. -/
private theorem exists_neckChart_eq (hε : 0 < ε) (ψ : Space 3 → M) {y : Space 3}
    (hy : y ∈ standardNeck ε) : ∃ q, _root_.Riemannian.Surgery.neckChart (√2 * ε) 0 ψ q = ψ y ∧
      (q.2 ≤ 0 ↔ ‖y‖ ≤ 1) ∧ (0 ≤ q.2 ↔ 1 ≤ ‖y‖) := by
  have hε2 : 0 < √2 * ε := mul_pos (Real.sqrt_pos.2 two_pos) hε
  have ha : 0 < 2 / (Real.pi * (√2 * ε)) := div_pos two_pos (mul_pos Real.pi_pos hε2)
  have hy0 := norm_pos_iff.2 hy.1
  rw [standardNeck_eq_shell] at hy
  have hs : |Real.log ‖y‖| < (√2 * ε)⁻¹ :=
    abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hy0).2 hy.1, (Real.log_lt_iff_lt_exp hy0).2 hy.2⟩
  let v : sphere (0 : Space 3) 1 := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'])⟩
  have h1 := _root_.Riemannian.Surgery.neckChart_tan hε2 0 hs ψ v
  have h2 := _root_.Riemannian.Surgery.neckHeight_tan hε2 0 hs
  refine ⟨_, h1.trans (by rw [Real.exp_log hy0, smul_inv_smul₀ hy0.ne']), ?_⟩
  generalize 0 + 2 / (Real.pi * (√2 * ε)) * Real.tan (Real.log ‖y‖ / (2 / (Real.pi * (√2 * ε)))) = t
    at h2
  rw [_root_.Riemannian.Surgery.neckHeight, sub_zero] at h2
  rw [← Real.log_nonpos_iff hy0.le, ← Real.log_nonneg_iff hy0, ← h2, mul_nonneg_iff_of_pos_left ha,
    ← smul_eq_mul (α := ℝ), smul_nonpos_iff_nonpos_of_pos_left ha, Real.arctan_le_zero,
    Real.arctan_nonneg, div_le_iff₀ ha, le_div_iff₀ ha, zero_mul]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A neck about the boundary of the core of a cap has exactly one half in the core. -/
theorem IsCap.forall_mem_closedCapCore_iff (h : IsCap g ε C U φ) (hψ : IsNeck g ε Q ψ)
    (hε : √2 * ε < 2) (hfr : frontier (closedCapCore ε U φ) = ψ '' sphere 0 1) :
    (∀ y ∈ standardNeck ε, ψ y ∈ closedCapCore ε U φ ↔ ‖y‖ ≤ 1) ∨
      ∀ y ∈ standardNeck ε, ψ y ∈ closedCapCore ε U φ ↔ 1 ≤ ‖y‖ := by
  refine (Links.CapCore.mem_iff_of_frontier_eq (hψ.surgery.isOpenEmbedding_neckChart hε 0)
    h.closure_capCore (hfr.trans (range_neckChart_zero ψ).symm)).imp (fun h y hy => ?_)
      fun h y hy => ?_
  all_goals
    obtain ⟨q, hq, h1, h2⟩ := exists_neckChart_eq hψ.quality_pos ψ hy
    rw [← hq, h]
  exacts [h1, h2]

/-- **The core of a cap** is a compact ball or projective space without an open ball. -/
theorem IsCap.isBallWith_or_isPuncturedWith [T2Space M] (h : IsCap g ε C U φ) (hε : √2 * ε < 2) :
    NecksCaps.IsBallWith (Space 3) (closedCapCore ε U φ) (frontier (closedCapCore ε U φ)) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) (closedCapCore ε U φ)
        (frontier (closedCapCore ε U φ)) := by
  obtain ⟨Q, ψ, hψ, -, hfr⟩ := h.exists_frontier_eq
  obtain ⟨c, hc, hcK, hmid⟩ : ∃ c : sphere (0 : Space 3) 1 × ℝ → M, IsOpenEmbedding c ∧
      (∀ q, c q ∈ closedCapCore ε U φ ↔ q.2 ≤ 0) ∧
        (range fun s => c (s, 0)) = frontier (closedCapCore ε U φ) := by
    have hc := hψ.surgery.isOpenEmbedding_neckChart hε 0
    rcases Links.CapCore.mem_iff_of_frontier_eq hc h.closure_capCore
      (hfr.trans (range_neckChart_zero ψ).symm) with hcK | hcK
    · exact ⟨_, hc, hcK, (range_neckChart_zero ψ).trans hfr.symm⟩
    · refine ⟨fun q => _root_.Riemannian.Surgery.neckChart (√2 * ε) 0 ψ (q.1, -q.2), hc.comp
        (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding), fun q => ?_, ?_⟩
      · rw [hcK, neg_nonneg]
      · simp only [neg_zero]
        exact (range_neckChart_zero ψ).trans hfr.symm
  have hK := h.isCompact_closedCapCore
  have hKo : IsOpen (closedCapCore ε U φ \ range fun s => c (s, 0)) := by
    rw [hmid, self_sdiff_frontier]
    exact isOpen_interior
  have hv : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  rw [← hmid]
  rcases h.diffeomorphic with ⟨⟨Φ⟩⟩ | ⟨p, ⟨Φ⟩⟩
  · refine Or.inl (Links.CapCore.isBallWith_of_threeSpace (hv.comp
      Φ.symm.toHomeomorph.isOpenEmbedding) hc hK ?_ hKo hcK)
    rw [Φ.symm.toHomeomorph.surjective.range_comp, Subtype.range_coe]
    exact sdiff_subset
  · refine Links.CapCore.isBallWith_or_isPuncturedWith_of_projectiveSpace (p := p) (hv.comp
      Φ.symm.toHomeomorph.isOpenEmbedding) hc hK ?_ hKo hcK
    rw [Φ.symm.toHomeomorph.surjective.range_comp, Subtype.range_coe]
    exact sdiff_subset

/-- The core of a cap of good quality ends in a neck whose inner half lies in the core. -/
private theorem exists_innerNeck {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
      {ε C Q : ℝ} {U : Opens M} {φ ψ : Space 3 → M}, ε ≤ ε₀ → IsCap g ε C U φ → IsNeck g ε Q ψ →
        frontier (closedCapCore ε U φ) = ψ '' sphere 0 1 →
        ∃ χ, _root_.Riemannian.Surgery.IsNeck g ε' Q χ ∧
          frontier (closedCapCore ε U φ) = χ '' sphere 0 1 ∧
          ∀ y ∈ _root_.Riemannian.Surgery.shell 3 ε'⁻¹, χ y ∈ closedCapCore ε U φ ↔ ‖y‖ ≤ 1 := by
  obtain ⟨ε₁, hε₁, hinv⟩ := _root_.Riemannian.Surgery.exists_isNeck_inversion hε'
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨min (min ε₁ ε') 1 / √2, div_pos (lt_min (lt_min hε₁ hε') one_pos) h2, ?_⟩
  intro M _ _ _ g ε C Q U φ ψ hε h hψ hfr
  rw [le_div_iff₀' h2, le_min_iff, le_min_iff] at hε
  have hsh {y} (hy : y ∈ _root_.Riemannian.Surgery.shell 3 ε'⁻¹) : y ∈ standardNeck ε := by
    rw [standardNeck_eq_shell]
    exact _root_.Riemannian.Surgery.shell_mono (inv_anti₀ hψ.surgery.quality_pos hε.1.2) hy
  rcases h.forall_mem_closedCapCore_iff hψ (hε.2.trans_lt one_lt_two) hfr with hK | hK
  · exact ⟨ψ, hψ.surgery.mono hε.1.2, hfr, fun y hy => hK y (hsh hy)⟩
  · refine ⟨_, hinv g hε.1.1 hψ.surgery, hfr.trans (image_congr fun y hy => ?_), fun y hy => ?_⟩
    · rw [EuclideanGeometry.inversion_of_mem_sphere hy]
    · have hn : ‖EuclideanGeometry.inversion 0 1 y‖ = ‖y‖⁻¹ := by
        simpa using EuclideanGeometry.dist_inversion_center 0 y 1
      rw [hK _ (hsh (_root_.Riemannian.Surgery.inversion_mem_shell hy)), hn,
        one_le_inv₀ (norm_pos_iff.2 (_root_.Riemannian.Surgery.ne_zero_of_mem_shell hy))]

/-- **Caps.** For `ε' > 0` and `a > 1`, a point in the core of an `(ε, C)`-cap of small enough
quality lies in an `(ε', a C)`-cap of the arguments. -/
theorem exists_isCapPoint_surgery {ε' a : ℝ} (hε' : 0 < ε') (ha : 1 < a) :
    ∃ ε₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε C : ℝ} {x : M}, ε ≤ ε₀ → IsCapPoint g ε C x →
        _root_.Riemannian.Surgery.IsCapPoint g ε' (a * C) x := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨ε₁, hε₁, hscal⟩ := _root_.Riemannian.Surgery.exists_scal_near_neck
    (show 0 < 1 - a⁻¹ by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ ha)
  obtain ⟨ε₂, hε₂, hneck⟩ := exists_innerNeck hε'
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨min ε₂ (min ε₁ 1 / √2), lt_min hε₂ (div_pos (lt_min hε₁ one_pos) h2), ?_⟩
  rintro M _ _ _ _ g ε C x hε ⟨U, φ, h, hx⟩
  rw [le_min_iff, le_div_iff₀' h2, le_min_iff] at hε
  obtain ⟨Q, ψ, hψ, hψU, hfr⟩ := h.exists_frontier_eq
  obtain ⟨χ, hχ, hfrχ, hK⟩ := hneck hε.1 h hψ hfr
  -- a point of the middle sphere
  obtain ⟨y₀, hy₀⟩ := exists_norm_eq (Space 3) (zero_le_one (α := ℝ))
  have hy₀s := mem_standardNeck_of_norm_eq_one hψ.quality_pos hy₀
  have hp : ψ y₀ ∈ U := hψU ⟨y₀, hy₀s, rfl⟩
  have hQ := hψ.scale_pos
  have hR := hscal g hψ.surgery hε.2.1 y₀ (standardNeck_eq_shell (ε := ε) ▸ hy₀s)
  rw [scal_eq_scalarCurvatureAt, abs_le] at hR
  have hlow : Q ≤ a * Riemannian.scalarCurvatureAt g (ψ y₀) := by
    have : a⁻¹ * Q ≤ Riemannian.scalarCurvatureAt g (ψ y₀) := by linarith [hR.1]
    rwa [inv_mul_le_iff₀ ha0] at this
  have hupp : Riemannian.scalarCurvatureAt g (ψ y₀) ≤ a * Q := by
    have : 2 - a⁻¹ ≤ a := by
      have := mul_inv_cancel₀ ha0.ne'
      nlinarith [inv_pos.2 ha0, sq_nonneg (a - 1)]
    nlinarith [hR.2]
  obtain ⟨c, hcC, hc⟩ := h.curvature_le
  have hbdd : BddAbove (Riemannian.scalarCurvatureAt g '' U) :=
    ⟨c * Riemannian.scalarCurvatureAt g (ψ y₀), by rintro _ ⟨y, hy, rfl⟩; exact hc y hy _ hp⟩
  have hsup : Riemannian.scalarCurvatureAt g (ψ y₀) ≤ sSup (Riemannian.scalarCurvatureAt g '' U) :=
    le_csSup hbdd ⟨_, hp, rfl⟩
  have hp0 := h.curvature_pos _ hp
  have hC : 0 < C := by
    have := ENNReal.ofReal_pos.1 (bot_le.trans_lt h.diameter_lt)
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 (hp0.trans_le hsup))).1 this
  refine ⟨closedCapCore ε U φ, Q, χ, hχ, hx,
    hfrχ ▸ h.isBallWith_or_isPuncturedWith (hε.2.2.trans_lt one_lt_two), ?_, ?_, fun z hz => ?_⟩
  · rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    exact (hK y hy).2 hy1
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩ h
    exact ((hK y hy).1 h).not_gt hy1
  · have hz0 := h.curvature_pos z hz.1
    rw [scal_eq_scalarCurvatureAt]
    refine ⟨?_, ?_, mem_ball_of_distanceIn_lt (s := U) (lt_of_le_of_lt
      (le_iSup₂_of_le x (interior_subset hx).1 (le_iSup₂_of_le
        (f := fun y _ => Riemannian.distanceIn g _ x y) z hz.1 le_rfl))
      (h.diameter_lt.trans_le (ENNReal.ofReal_le_ofReal ?_)))⟩
    · calc Q ≤ a * Riemannian.scalarCurvatureAt g (ψ y₀) := hlow
        _ ≤ a * (C * Riemannian.scalarCurvatureAt g z) := by
          gcongr
          exact (hc _ hp _ hz.1).trans (by gcongr)
        _ = _ := (mul_assoc _ _ _).symm
    · calc Riemannian.scalarCurvatureAt g z ≤ C * Riemannian.scalarCurvatureAt g (ψ y₀) :=
          (hc _ hz.1 _ hp).trans (by gcongr)
        _ ≤ C * (a * Q) := by gcongr
        _ = _ := by ring
    · have h1 : √Q ≤ a * √(sSup (Riemannian.scalarCurvatureAt g '' U)) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (hp0.le.trans hsup)]
        calc Q ≤ a * Riemannian.scalarCurvatureAt g (ψ y₀) := hlow
          _ ≤ a ^ 2 * Riemannian.scalarCurvatureAt g (ψ y₀) := by
            gcongr
            exact le_self_pow₀ ha.le two_ne_zero
          _ ≤ _ := by gcongr
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (hp0.trans_le hsup)) (Real.sqrt_pos.2 hQ)]
      calc C * √Q ≤ C * (a * √(sSup (Riemannian.scalarCurvatureAt g '' U))) := by gcongr
        _ = _ := by ring

end Published3.RicciFlow
