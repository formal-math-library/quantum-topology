/-
The stabilisation model is a stabilisation along an arc.
-/
import Canon.Lemmas.Manifold3.ArcStabilisation.ChartFunctions
import Canon.Lemmas.Manifold3.ArcStabilisation.Proofs.Rounding
import Canon.Lemmas.Manifold3.ArcStabilisation.RoundTube

/-!
# The stabilisation model

In a chart in which the domain `H₁` is the lower half-space, the set `Manifold3.stabilisationModel`
is the half-space with a closed tubular neighbourhood of the upper half circle added and the corners
smoothed.

## Main results

* `Manifold3.ArcStabilisation.isArcTube_of_chart`: the tube of the chart.
* `Manifold3.ArcStabilisation.isSmoothedSum_of_chart`: the smoothed sum of the chart.
-/

open Set Filter Function Metric Topology
open Bridge.HeegaardStable Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The upper half of the unit circle in the plane `y = 0`. -/
def halfCircle : Set E3 := {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 = 1}

/-- The axis of the round tube is the half circle. -/
theorem roundTube_image_axis : roundTube '' (Icc 0 1 ×ˢ {0}) = halfCircle := by
  refine Subset.antisymm ?_ fun q ⟨h1, h2, h3⟩ => ?_
  · rintro _ ⟨⟨t, w⟩, ⟨ht, hw : w = 0⟩, rfl⟩
    subst hw
    have hd : ((t, 0) : ℝ × ℂ) ∈ tubeDomain := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
    refine ⟨by simp [roundTube], ?_, (roundTube_sq (by simp)).trans (by simp)⟩
    have hπ := Real.pi_pos
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith [ht.2]))
  · have h4 : stabilisationTube q = -(1 / 16) := by
      rw [stabilisationTube, h1, h3]
      norm_num
    obtain ⟨⟨t, w⟩, ht, hw, rfl⟩ := exists_roundTube_eq h2 (by rw [h4]; norm_num)
    rw [stabilisationTube_roundTube (show ‖w‖ < 2 by nlinarith [norm_nonneg w])] at h4
    have h5 : ‖w‖ ^ 2 = 0 := by linarith
    exact ⟨(t, w), ⟨ht, by simpa using h5⟩, rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {H₁ : Set M} {φ : E3 → M}

/-- **The tube of a chart.** -/
theorem isArcTube_of_chart (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hH : φ ⁻¹' H₁ = {q | q 2 ≤ 0}) :
    IsArcTube H₁ (φ '' halfCircle) tubeDomain (φ ∘ roundTube) where
  isOpen := isOpen_Ioo.prod isOpen_ball
  subset := prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (closedBall_subset_ball (by norm_num))
  isLocalDiffeomorphAt p hp :=
    (isLocalDiffeomorphAt_roundTube (mem_ball_zero_iff.1 hp.2)).comp _ _ (hφ _)
  injOn := hinj.injOn.comp injOn_roundTube fun _ _ => mem_univ _
  mem_iff p hp := by
    rw [comp_apply, ← mem_preimage, hH, mem_ofPred_eq, roundTube_two_nonpos_iff hp]
  image_axis := by rw [image_comp, roundTube_image_axis]

/-- Where the second function is not small the corner is not seen. -/
private theorem corner_iff {χ : ℝ → ℝ} (hz : ∀ s, 1 / 16 ≤ s → χ s = 0) {u v : ℝ}
    (hv : 1 / 16 ≤ v) : (u ≤ 0 ∨ v ≤ 0 ∨ u * v ≤ χ (u + v)) ↔ u ≤ 0 := by
  refine ⟨fun h => ?_, .inl⟩
  by_contra! hu
  rcases h with h | h | h
  · linarith
  · linarith
  · rw [hz _ (by linarith)] at h
    exact h.not_gt (mul_pos hu (by linarith))

/-- The part of the tube in which the corners are smoothed. -/
private def cornerPart : Set (ℝ × ℂ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ^ 2 ≤ 2 ∧ roundTube p 2 ≤ 1 / 16}

private theorem continuous_roundTube : Continuous roundTube := by
  unfold roundTube tubeRadius
  fun_prop

private theorem isCompact_cornerPart : IsCompact cornerPart := by
  refine (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 2)).of_isClosed_subset ?_
    fun p hp => ⟨hp.1, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg p.2, hp.2.2.1])⟩
  have h2 : Continuous fun p => roundTube p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_roundTube
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd.norm).inter
      ((isClosed_le (continuous_snd.norm.pow 2) continuous_const).inter
        (isClosed_le h2 continuous_const)))

private theorem norm_lt_of_mem {p : ℝ × ℂ} (hp : p ∈ cornerPart) : ‖p.2‖ < 2 := by
  nlinarith [norm_nonneg p.2, hp.2.2.1]

/-- The tube lies in a ball. -/
private theorem roundTube_mem_closedBall {p : ℝ × ℂ} (hp : ‖p.2‖ < 2) :
    roundTube p ∈ closedBall (0 : E3) 3 := by
  have h1 : ‖roundTube p‖ ^ 2 = roundTube p 0 ^ 2 + roundTube p 1 ^ 2 + roundTube p 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h2 := roundTube_sq hp
  have h3 := abs_le.1 (Complex.abs_re_le_norm p.2)
  have h4 := abs_le.1 (Complex.abs_im_le_norm p.2)
  have h5 : roundTube p 1 = p.2.im / 4 := rfl
  rw [h5] at h1
  exact mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (roundTube p)])

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **The smoothed sum of a chart.** -/
theorem isSmoothedSum_of_chart (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hH : φ ⁻¹' H₁ = {q | q 2 ≤ 0}) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hfH : ∀ x, f x ≤ 0 ↔ x ∈ H₁)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hanti : Antitone χ) (h0 : 0 < χ 0)
    (hz : ∀ s, 1 / 16 ≤ s → χ s = 0) :
    IsSmoothedSum H₁ tubeDomain (φ ∘ roundTube) (H₁ ∪ φ '' stabilisationModel χ) := by
  obtain ⟨a, b, ha, hb, ha0, haf, hab, hbfar⟩ := exists_chartFunctions hφ hinj hf hf0 fun q =>
    (hfH _).trans (Set.ext_iff.1 hH q)
  obtain ⟨h, hh, hhχ⟩ := exists_isRamp_of_profile hχ hanti h0 hz
  have hF := contMDiff_rounded hh ha hb
  have haH : ∀ x, a x ≤ 0 ↔ x ∈ H₁ := fun x => (haf x).trans (hfH x)
  have hval : ∀ q ∈ closedBall (0 : E3) 3, a (φ q) = q 2 ∧ b (φ q) = stabilisationTube q :=
    fun q hq => (hab q hq).self_of_nhds
  have hnd : ∀ p : ℝ × ℂ, ‖p.2‖ < 2 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ roundTube) p := fun p hp =>
    ((isLocalDiffeomorphAt_roundTube hp).comp _ _ (hφ _)).contMDiffAt.mdifferentiableAt (by simp)
  have hlow : ∀ q, q 2 ≤ 0 → φ q ∈ H₁ := fun q hq => (Set.ext_iff.1 hH q).2 hq
  have hcorner : ∀ q : E3, 0 ≤ q 2 → 0 ≤ stabilisationTube q → q 2 ≤ 1 / 16 →
      stabilisationTube q ≤ 1 / 16 → φ q ∈ (φ ∘ roundTube) '' cornerPart := fun q h1 h2 h3 h4 => by
    obtain ⟨p, hp, hp', rfl⟩ := exists_roundTube_eq h1 h4
    refine ⟨p, ⟨hp, ?_, hp', h3⟩, rfl⟩
    rw [stabilisationTube_roundTube (by nlinarith [norm_nonneg p.2])] at h2
    nlinarith [norm_nonneg p.2]
  have hmem : ∀ x, rounded h a b x ≤ 0 ↔ x ∈ H₁ ∪ φ '' stabilisationModel χ := fun x => by
    refine (hhχ (a x) (b x)).symm.trans ?_
    by_cases hx : x ∈ φ '' closedBall (0 : E3) 3
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [(hval q hq).1, (hval q hq).2, mem_union, hinj.mem_set_image]
      exact ⟨.inr, fun h => h.elim (fun h => .inl ((Set.ext_iff.1 hH q).1 h)) id⟩
    · rw [corner_iff hz (hbfar x hx), haH]
      refine ⟨.inl, fun h => h.elim id ?_⟩
      rintro ⟨q, hq, rfl⟩
      exact hlow q ((corner_iff hz (le_stabilisationTube (not_le.1 fun h =>
        hx ⟨q, mem_closedBall_zero_iff.2 h, rfl⟩))).1 hq)
  -- the directions
  have htube : ∀ p : ℝ × ℂ, ‖p.2‖ < 2 → ∀ᶠ z in 𝓝 p, a (φ (roundTube z)) = roundTube z 2 ∧
      b (φ (roundTube z)) = (‖z.2‖ ^ 2 - 1) * (1 / 16) := fun p hp => by
    filter_upwards [continuous_roundTube.continuousAt.eventually
      (hab _ (roundTube_mem_closedBall hp)), continuous_snd.norm.continuousAt.eventually
        (gt_mem_nhds hp)] with z h1 h2
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [stabilisationTube_roundTube h2]
    ring
  have hrateb : ∀ p : ℝ × ℂ, ‖p.2‖ < 2 → p.2 ≠ 0 → ∀ c : ℝ, 0 < rate (𝓡 3) b (φ (roundTube p))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ roundTube) p ((c, p.2) : ℝ × ℂ)) := fun p hp hp0 c => by
    have h1 : HasFDerivAt (b ∘ φ ∘ roundTube) _ p :=
      ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := p)).norm_sq.sub_const 1).mul_const
        (1 / 16 : ℝ))).congr_of_eventuallyEq ((htube p hp).mono fun z hz => hz.2)
    refine lt_of_lt_of_eq ?_ (rate_mfderiv (hb.mdifferentiableAt (by simp)) (hnd p hp)
      ((c, p.2) : ℝ × ℂ)).symm
    rw [h1.fderiv]
    have h2 : 0 < inner ℝ p.2 p.2 := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    show 0 < (1 / 16 : ℝ) * ((2 : ℕ) • inner ℝ p.2 p.2)
    rw [two_nsmul]
    positivity
  have hdir : ∀ p ∈ cornerPart, ∃ c : ℝ, 0 < (1 - 2 * p.1) * c ∧
      0 < rate (𝓡 3) (rounded h a b) (φ (roundTube p))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ roundTube) p ((c, p.2) : ℝ × ℂ)) := fun p hp => by
    have hp2 := norm_lt_of_mem hp
    obtain ⟨c, hc, hc'⟩ := exists_leaving_direction hp.1 hp.2.2.1 hp.2.2.2
    refine ⟨c, hc, ?_⟩
    have h1 : 0 < rate (𝓡 3) a (φ (roundTube p))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ roundTube) p ((c, p.2) : ℝ × ℂ)) := by
      refine lt_of_lt_of_eq ?_ (rate_mfderiv (ha.mdifferentiableAt (by simp)) (hnd p hp2)
        ((c, p.2) : ℝ × ℂ)).symm
      have h1 : a ∘ φ ∘ roundTube =ᶠ[𝓝 p] fun z => roundTube z 2 :=
        (htube p hp2).mono fun z hz => hz.1
      rwa [h1.fderiv_eq]
    have h2 := hrateb p hp2 (norm_pos_iff.1 (by linarith [hp.2.1])) c
    rw [rate_rounded hh (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))]
    have h3 := hh.deriv_mem (a (φ (roundTube p)) - b (φ (roundTube p)))
    rcases h3.1.eq_or_lt with h4 | h4
    · rw [← h4]
      linarith
    · nlinarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 h3.2) h1.le]
  refine ⟨rounded h a b, cornerPart, hF, fun x hx => ?_, ext fun x => (hmem x).symm,
    isCompact_cornerPart, fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      mem_ball_zero_iff.2 (norm_lt_of_mem hp)⟩, ?_, fun x hx => ?_, fun p hp => ?_⟩
  · by_cases hxC : x ∈ (φ ∘ roundTube) '' cornerPart
    · obtain ⟨p, hp, rfl⟩ := hxC
      obtain ⟨c, -, hc⟩ := hdir p hp
      exact mfderiv_ne_zero_iff.2 ⟨_, hc.ne'⟩
    have ha1 : 0 ≤ a x := hx.symm.le.trans (sub_ramp_le hh).1
    have hb1 : 0 ≤ b x := hx.symm.le.trans (sub_ramp_le hh).2
    have hx' : a x - h (a x - b x) = 0 := hx
    have hrate := rate_rounded hh (ha.mdifferentiableAt (x := x) (by simp))
      (hb.mdifferentiableAt (x := x) (by simp))
    rcases le_or_gt (1 / 16) (b x) with hb2 | hb2
    · have ha2 : a x = 0 := ((corner_iff hz hb2).1 ((hhχ _ _).2 hx'.le)).antisymm ha1
      obtain ⟨v, hv⟩ := mfderiv_ne_zero_iff.1 (ha0 x ha2)
      refine mfderiv_ne_zero_iff.2 ⟨v, ?_⟩
      rw [hrate, hh.deriv_eq_zero_of_eq_zero (hh.eq_zero _ (by linarith))]
      simpa using hv
    · obtain ⟨q, hq, rfl⟩ : x ∈ φ '' closedBall (0 : E3) 3 := by
        by_contra hxq
        exact hb2.not_ge (hbfar x hxq)
      have ha2 : 1 / 16 < a (φ q) := by
        by_contra! ha2
        rw [(hval q hq).1] at ha1 ha2
        rw [(hval q hq).2] at hb1 hb2
        exact hxC (hcorner q ha1 hb1 ha2 hb2.le)
      have hd : 1 / 16 ≤ a (φ q) - b (φ q) := by
        by_contra! hd
        linarith [hh.le_of_le hd.le]
      have hb3 : stabilisationTube q = 0 := by
        rw [hh.eq_self _ hd] at hx'
        rw [← (hval q hq).2]
        linarith
      obtain ⟨p, hp, hp', rfl⟩ := exists_roundTube_eq (q := q)
        ((hval q hq).1 ▸ ha1) (by rw [hb3]; norm_num)
      have hp2 : ‖p.2‖ < 2 := by nlinarith [norm_nonneg p.2]
      rw [stabilisationTube_roundTube hp2] at hb3
      obtain ⟨v, hv⟩ : ∃ v, 0 < rate (𝓡 3) b (φ (roundTube p)) v :=
        ⟨_, hrateb p hp2 (fun h0 => by rw [h0] at hb3; norm_num at hb3) 0⟩
      refine mfderiv_ne_zero_iff.2 ⟨v, ?_⟩
      rw [hrate, hh.deriv_eq_one_of_eq_self (hh.eq_self _ hd)]
      simpa using hv.ne'
  · rintro ⟨t, w⟩ ⟨ht, hw⟩
    have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have ht' : t ∈ Icc (0 : ℝ) 1 ∧ roundTube (t, w) 2 ≤ 0 := by
      have hd : ∀ t ∈ Icc (0 : ℝ) 1, ((t, w) : ℝ × ℂ) ∈ tubeDomain := fun t ht =>
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_zero_iff.2 (by simp [hw'])⟩
      rcases ht with rfl | rfl
      · exact ⟨by simp, (roundTube_two_nonpos_iff (hd _ (by simp))).2 (.inl le_rfl)⟩
      · exact ⟨by simp, (roundTube_two_nonpos_iff (hd _ (by simp))).2 (.inr le_rfl)⟩
    exact ⟨ht'.1, hw'.ge, by rw [hw']; norm_num, ht'.2.trans (by norm_num)⟩
  · constructor
    · rintro (h | ⟨q, hq, rfl⟩)
      · exact .inl h
      rcases le_or_gt (q 2) 0 with hq2 | hq2
      · exact .inl (hlow q hq2)
      refine .inr ?_
      by_cases hτ : stabilisationTube q ≤ 0
      · obtain ⟨p, hp, hp', rfl⟩ := exists_roundTube_eq hq2.le (hτ.trans (by norm_num))
        rw [stabilisationTube_roundTube (by nlinarith [norm_nonneg p.2])] at hτ
        exact ⟨p, ⟨hp, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg p.2])⟩, rfl⟩
      · rw [not_le] at hτ
        have h1 : q 2 + stabilisationTube q < 1 / 16 := by
          by_contra! h
          have h1 := (hq.resolve_left hq2.not_ge).resolve_left hτ.not_ge
          rw [hz _ h] at h1
          exact h1.not_gt (mul_pos hq2 hτ)
        exact (hx (hcorner q hq2.le hτ.le (by linarith) (by linarith))).elim
    · rintro (h | ⟨p, hp, rfl⟩)
      · exact .inl h
      · have h1 := mem_closedBall_zero_iff.1 hp.2
        refine .inr ⟨roundTube p, .inr (.inl ?_), rfl⟩
        rw [stabilisationTube_roundTube (by linarith)]
        nlinarith [norm_nonneg p.2]
  · obtain ⟨c, hc, hc'⟩ := hdir p hp
    refine ⟨(c, p.2), hc, ?_, ?_⟩
    · rw [real_inner_self_eq_norm_sq]
      have := hp.2.1
      positivity
    · exact hc'.trans_eq (rate_mfderiv (hF.mdifferentiableAt (by simp)) (hnd p (norm_lt_of_mem hp))
        ((c, p.2) : ℝ × ℂ))

end Manifold3.ArcStabilisation
