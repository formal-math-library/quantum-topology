/-
A strip between the centres of two half-discs joined by an arc.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.FirstHit

/-!
# Strips between half-discs

Two half-disc charts of a surface such that the axis of the first ends on the axis of the second
have a strip between their centres.

## Main results

* `StatementNotions.OpenModuli.exists_strip_of_halfDiscs`
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The coordinates along a curve, one shearing the half-plane to the parts cut off by parabolas. -/
theorem isLocalDiffeomorphAt_shear {K W : ℝ → ℝ} {u : ℝ}
    (h : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ K v ∧ ContDiffAt ℝ ∞ W v) (hK : deriv K u ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (K p.1 - W p.1 ^ 2 - 2 * W p.1 * p.2, W p.1 + p.2)) (u, 0) := by
  have hs : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (K p.1 - W p.1 ^ 2 - 2 * W p.1 * p.2, W p.1 + p.2)) q := by
    filter_upwards [continuousAt_fst.eventually h] with q hq
    have h1 := hq.1.comp q contDiffAt_fst
    have h2 := hq.2.comp q contDiffAt_fst
    exact ((h1.sub (h2.pow 2)).sub ((contDiffAt_const.mul h2).mul contDiffAt_snd)).prodMk
      (h2.add contDiffAt_snd)
  have hd := hs.self_of_nhds.differentiableAt (by simp)
  refine isLocalDiffeomorphAt_of_injective_fderiv hs (injective_of_det_ne_zero ?_)
  have h1 := (h.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
  have h2 := (h.self_of_nhds.2.differentiableAt (by simp)).hasDerivAt
  have e1 : HasDerivAt (fun u => ((K u - W u ^ 2 - 2 * W u * 0, W u + 0) : ℝ × ℝ))
      (deriv K u - 2 * W u * deriv W u, deriv W u) u :=
    (((h1.sub (h2.pow 2)).sub ((h2.const_mul 2).mul_const 0)).congr_deriv (by simp)).prodMk
      (h2.add_const 0)
  have e2 : HasDerivAt (fun v => ((K u - W u ^ 2 - 2 * W u * v, W u + v) : ℝ × ℝ))
      (-(2 * W u), 1) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * W u)).const_sub _).congr_deriv (by simp)).prodMk
      ((hasDerivAt_id (0 : ℝ)).const_add _)
  rw [fderiv_apply_one_zero hd e1, fderiv_apply_zero_one hd e2]
  convert hK using 1
  ring

theorem isLocalDiffeomorphAt_scale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (a * p.1, b * p.2)) p :=
  ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 a ha)).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 b hb))).toDiffeomorph.isLocalDiffeomorph p

theorem affine_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : affine a b 0 0 = 0 := by
  refine Subtype.ext ((val_affine ha b 0 0).trans ?_)
  ext i
  fin_cases i
  · exact mul_zero a
  · exact (add_zero _).trans (mul_zero b)

theorem depth_flat {x : ℝ × ℝ} (hx : 0 ≤ x.1) : depth (flat x) = x.1 + x.2 ^ 2 := by
  rw [depth, val_flat hx]
  rfl

theorem norm_flat {u : ℝ} (hu : 0 ≤ u) : ‖(flat (u, 0)).1‖ = u := by
  rw [val_flat (x := (u, 0)) hu, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq hu]

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **Strips between half-discs.** -/
theorem exists_strip_of_halfDiscs {s T : EuclideanHalfSpace 2 → S}
    (hs : ∀ y, ‖y.1‖ < 2 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ s y)
    (hsi : InjOn s {y | ‖y.1‖ < 2})
    (hT : ∀ y, ‖y.1‖ < 2 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ T y)
    (hTi : InjOn T {y | ‖y.1‖ < 2}) (h0 : ∀ y, ‖y.1‖ < 2 → T y ≠ s 0)
    (h1 : s (flat (1, 0)) = T (flat (1 / 2, 0))) :
    ∃ c : Strip S, c.arc.1 0 = s 0 ∧ c.arc.1 1 = T 0 := by
  have hF₁ : ∀ u ∈ Ioc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (s ∘ flat) (u, 0) :=
    fun u hu => IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_flat hu.1)
      (hg := hs _ (by rw [norm_flat hu.1.le]; linarith [hu.2]))
  have hflat0 : flat (0, 0) = 0 := flat_coordinates 0
  have hdepth : ∀ y, depth y ≤ 1 → ‖y.1‖ < 2 := fun y hy =>
    (norm_le_one_of_depth_le hy).trans_lt one_lt_two
  have hγ : ContinuousOn (fun u => s (flat (u, 0))) (Icc 0 1) := fun u hu =>
    ContinuousAt.continuousWithinAt <| ContinuousAt.comp
      (hs _ (by rw [norm_flat hu.1]; linarith [hu.2])).contMDiffAt.continuousAt
      ((𝓡∂ 2).continuous_symm.comp (contDiff_vec.continuous.comp
        (Continuous.prodMk_left 0))).continuousAt
  obtain ⟨u₀, hu₀, y₀, he, hd, hmin⟩ := exists_first_hit hγ
    (fun y hy => (hT y (hdepth y hy)).contMDiffAt.continuousAt.continuousWithinAt) h1
    ((depth_flat (by norm_num)).trans (by norm_num))
  have hu0 : 0 < u₀ := hu₀.1.lt_of_ne fun h => h0 y₀ (hdepth y₀ hd.le) (by rw [← he, ← h, hflat0])
  have hy0 : 0 < y₀.1 0 := by
    refine HalfSpace.mem_interior_iff.1 (((hT y₀ (hdepth y₀ hd.le)).isInteriorPoint_iff
      (by simp)).2 ?_)
    rw [← he]
    exact ((hF₁ u₀ ⟨hu0, hu₀.2⟩).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  obtain ⟨z, hz0, hz⟩ := exists_coordinates (hF₁ u₀ ⟨hu0, hu₀.2⟩) (hT y₀ (hdepth y₀ hd.le)) he
  have hk : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ (fun u => depth (z u)) u :=
    hz.mono fun u hu => hu.2.fst.add (hu.2.snd.pow 2)
  have hdk : deriv (fun u => depth (z u)) u₀ < 0 := by
    refine deriv_neg_of_le (hk.self_of_nhds.differentiableAt (by simp)) ?_
    filter_upwards [nhdsWithin_le_nhds (hk.self_of_nhds.continuousAt.eventually
      (gt_mem_nhds (hz0.symm ▸ hd))), nhdsWithin_le_nhds hz, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lt_mem_nhds hu0)] with u h2 h3 h4 h5
    rw [hz0]
    exact hmin u ⟨h5.le, (le_of_lt h4).trans hu₀.2⟩ _ h2.le h3.1.symm
  obtain ⟨K, W, U, C, hU, hC, hKW, hsm, hpos, hend⟩ := exists_tail hk
    (hz.mono fun u hu => hu.2.snd) (by rw [hz0]; exact lt_add_of_pos_left _ hy0) hdk
  have hKU : K U = 0 ∧ W U = 0 := by simpa using hend.self_of_nhds
  have hKa : StrictAntiOn K (Icc u₀ U) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun u hu => (hsm u hu.1).1.self_of_nhds.1.continuousAt.continuousWithinAt)
    fun u hu => (hsm u (interior_subset hu).1).2
  have hK0 : K u₀ = depth y₀ := by rw [hKW.self_of_nhds.1, hz0]
  have hW : ∀ u ∈ Icc u₀ U, 0 ≤ K u - W u ^ 2 := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | h
    · simp [hKU]
    · exact (sub_pos.2 (hpos u ⟨hu.1, h⟩)).le
  have hdW : ∀ u ∈ Icc u₀ U, depth (flat (K u - W u ^ 2, W u)) = K u := fun u hu =>
    (depth_flat (x := (_, _)) (hW u hu)).trans (sub_add_cancel _ _)
  have hK1 : ∀ u ∈ Icc u₀ U, K u ≤ depth y₀ := fun u hu =>
    hK0 ▸ hKa.antitoneOn ⟨le_rfl, hU.le⟩ hu hu.1
  set F₂ : ℝ × ℝ → S := fun p => T (flat (K p.1 - W p.1 ^ 2 - 2 * W p.1 * p.2, W p.1 + p.2))
  have hF₂ : ∀ u ∈ Ico u₀ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F₂ (u, 0) := fun u hu => by
    have e : (K u - W u ^ 2 - 2 * W u * 0, W u + 0) = (K u - W u ^ 2, W u) := by simp
    refine IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_shear (hsm u hu.1).1
      (hsm u hu.1).2.ne) (g := T ∘ flat) (hg := ?_)
    show IsLocalDiffeomorphAt _ _ _ _ (K u - W u ^ 2 - 2 * W u * 0, W u + 0)
    rw [e]
    exact IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_flat (sub_pos.2 (hpos u hu)))
      (hg := hT _ (hdepth _ (by
        rw [hdW u ⟨hu.1, hu.2.le⟩]; exact (hK1 u ⟨hu.1, hu.2.le⟩).trans hd.le)))
  have hF₂0 : ∀ u, F₂ (u, 0) = T (flat (K u - W u ^ 2, W u)) := fun u => by simp [F₂]
  obtain ⟨F, σ, δ, hσ, hδ, hδU, hFl, hFr, hFm⟩ := exists_join (sub_pos.2 hU)
    (hF₁ u₀ ⟨hu0, hu₀.2⟩) (hF₂ u₀ ⟨le_rfl, hU⟩) (by
      filter_upwards [hz, hKW] with u h2 h3
      rw [hF₂0, h3.1, h3.2, depth, add_sub_cancel_right, flat_coordinates, h2.1])
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  have hl : ∀ u ≤ u₀, F (u, 0) = s (flat (u, 0)) := fun u hu => hFl (u, 0) hu
  have hr : ∀ u ∈ Icc u₀ U, F (u, 0) = T (flat (K u - W u ^ 2, W u)) := fun u hu => by
    rcases le_total u (u₀ + δ) with h | h
    · rw [(hFm u ⟨hu.1, h⟩).1, hF₂0]
    · rw [hFr (u, 0) h, mul_zero, hF₂0]
  have hball : ∀ u ∈ Icc u₀ U, ‖(flat (K u - W u ^ 2, W u)).1‖ < 2 := fun u hu =>
    hdepth _ (by rw [hdW u hu]; exact (hK1 u hu).trans hd.le)
  have hinj : InjOn (fun u => F (u, 0)) (Icc 0 U) := by
    intro u hu v hv h
    wlog huv : u ≤ v generalizing u v
    · exact (this hv hu h.symm (le_of_not_ge huv)).symm
    simp only at h
    rcases le_total v u₀ with hv' | hv'
    · rw [hl u (huv.trans hv'), hl v hv'] at h
      have h2 := hsi (by rw [mem_ofPred_eq, norm_flat hu.1]; linarith [hu₀.2])
        (by rw [mem_ofPred_eq, norm_flat hv.1]; linarith [hu₀.2]) h
      rw [← norm_flat hu.1, h2, norm_flat hv.1]
    rw [hr v ⟨hv', hv.2⟩] at h
    rcases le_total u₀ u with hu' | hu'
    · rw [hr u ⟨hu', hu.2⟩] at h
      have h2 := hTi (hball u ⟨hu', hu.2⟩) (hball v ⟨hv', hv.2⟩) h
      refine hKa.injOn ⟨hu', hu.2⟩ ⟨hv', hv.2⟩ ?_
      rw [← hdW u ⟨hu', hu.2⟩, h2, hdW v ⟨hv', hv.2⟩]
    · rw [hl u hu'] at h
      have h2 := hmin u ⟨hu.1, hu'.trans hu₀.2⟩ _
        (by rw [hdW v ⟨hv', hv.2⟩]; exact (hK1 v ⟨hv', hv.2⟩).trans hd.le) h
      rw [hdW v ⟨hv', hv.2⟩] at h2
      have h3 := hK1 v ⟨hv', hv.2⟩
      obtain rfl : u = u₀ := by linarith
      refine hKa.injOn ⟨le_rfl, hU.le⟩ ⟨hv', hv.2⟩ ?_
      linarith
  have hU0 : 0 < U := hu0.trans hU
  have hF : ∀ u ∈ Ioo 0 U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F (u, 0) := fun u hu => by
    rcases lt_or_ge u u₀ with h | h
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hF₁ u ⟨hu.1, h.le.trans hu₀.2⟩) ?_
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with p hp
      exact (hFl p hp.le).symm
    rcases le_or_gt u (u₀ + δ) with h' | h'
    · exact (hFm u ⟨h, h'⟩).2
    · have h2 := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_scale one_ne_zero hσ0 (u, 0))
        (g := F₂) (hg := by simpa using hF₂ u ⟨h, hu.2⟩)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h')] with p hp
      rw [hFr p hp.le, Function.comp_apply, one_mul]
  have hz2 : ‖(0 : EuclideanHalfSpace 2).1‖ < 2 := by
    rw [← hflat0, norm_flat le_rfl]
    exact two_pos
  have hc0 : Continuous fun y : EuclideanHalfSpace 2 => y.1 0 :=
    contMDiff_coordinates.continuous.fst
  have h2 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun y : EuclideanHalfSpace 2 => F (U * y.1 0, 1 * y.1 1)) 0 := by
    have h3 := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_affine hU0 one_ne_zero 0 0)
      (g := s) (hg := by rw [affine_zero hU0.le]; exact hs 0 hz2)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
    have h4 : Tendsto (fun y : EuclideanHalfSpace 2 => U * y.1 0) (𝓝 0) (𝓝 0) :=
      ((continuous_const.mul hc0).tendsto 0).trans_eq (congrArg 𝓝 (mul_zero U))
    filter_upwards [h4.eventually (gt_mem_nhds hu0)] with y hy
    rw [hFl (_, _) hy.le, Function.comp_apply, affine, add_zero, Function.comp_apply]
  have h3 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun y : EuclideanHalfSpace 2 => F (U * (1 - y.1 0), 1 * y.1 1)) 0 := by
    have h3 := IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_affine (mul_pos hC hU0) hσ0 0 0)
      (g := T) (hg := by rw [affine_zero (mul_pos hC hU0).le]; exact hT 0 hz2)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
    have h4 : Tendsto (fun y : EuclideanHalfSpace 2 => U * (1 - y.1 0)) (𝓝 0) (𝓝 U) :=
      ((continuous_const.mul (continuous_const.sub hc0)).tendsto 0).trans_eq
        (congrArg 𝓝 ((congrArg (U * ·) (sub_zero 1)).trans (mul_one U)))
    filter_upwards [h4.eventually hend, h4.eventually (lt_mem_nhds (add_lt_of_lt_sub_left hδU))]
      with y hy hy'
    rw [hFr (_, _) hy'.le]
    simp only [F₂, hy.1, hy.2, affine, Function.comp_apply]
    congr 3
    · ring
    · ring
  have h4 : ∀ u ∈ Icc (0 : ℝ) 1, U * u ∈ Icc 0 U := fun u hu =>
    ⟨mul_nonneg hU0.le hu.1, mul_le_of_le_one_right hU0.le hu.2⟩
  obtain ⟨c, hc, -⟩ := exists_strip_of_core (F := fun p => F (U * p.1, 1 * p.2)) h2 h3
    (fun u hu => IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorphAt_scale hU0.ne' one_ne_zero (u, 0)) (g := F) (hg := by
        simpa using hF (U * u) ⟨mul_pos hU0 hu.1, mul_lt_of_lt_one_right hU0 hu.2⟩))
    (fun u hu v hv h => mul_left_cancel₀ hU0.ne' (hinj (h4 u hu) (h4 v hv) (by simpa using h)))
    isOpen_univ fun _ _ => mem_univ _
  refine ⟨c, ?_, ?_⟩
  · rw [hc]
    simpa [hflat0] using hl 0 hu0.le
  · rw [hc]
    simpa [hKU, hflat0] using hr U ⟨hU.le, le_rfl⟩

end StatementNotions.OpenModuli
