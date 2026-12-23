/-
Two tubes about one arc.
-/
import Canon.Lemmas.Manifold3.ArcStabilisation.Tube
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two tubes about one arc

Close to the arc the distance from the axis in one tube increases along the radii of another one.

## Main results

* `Manifold3.ArcStabilisation.eventually_rate_pos`: near a point of the arc.
* `Manifold3.ArcStabilisation.exists_thin`: the same for all thin tubes.
-/

open Set Filter Function Metric Topology
open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

/-- A map to the plane that vanishes on a segment, with injective derivative across it, points along
its radial derivative near the segment. -/
private theorem eventually_inner_fderiv_pos {κ : ℝ × ℂ → ℂ} {t₀ : ℝ} (hκ : ContDiffAt ℝ ∞ κ (t₀, 0))
    (h0 : ∀ᶠ t in 𝓝[Icc 0 1] t₀, κ (t, 0) = 0)
    (hinj : ∀ w : ℂ, fderiv ℝ κ (t₀, 0) (0, w) = 0 → w = 0) :
    ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), p.1 ∈ Icc (0 : ℝ) 1 → p.2 ≠ 0 →
      0 < inner ℝ (κ p) (fderiv ℝ κ p (0, p.2)) := by
  set D := fderiv ℝ κ (t₀, 0)
  let l : ℂ →ₗ[ℝ] ℂ := D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  obtain ⟨K, hK, hL⟩ := l.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun w hw => hinj w hw)
  set c : ℝ := (K : ℝ)⁻¹
  have hc : 0 < c := inv_pos.2 hK
  have hcw : ∀ w : ℂ, c * ‖w‖ ≤ ‖D (0, w)‖ := fun w => by
    have h1 := hL.le_mul_dist w 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h1
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hK)]
    exact h1
  have h1 : ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), ‖κ p - κ (p.1, 0) - D (p - (p.1, 0))‖ ≤
      c / 4 * ‖p - (p.1, 0)‖ := by
    have h2 := (hκ.hasStrictFDerivAt (by simp)).isLittleO.def (c := c / 4) (by positivity)
    have h3 : Tendsto (fun p : ℝ × ℂ => (p, ((p.1, 0) : ℝ × ℂ))) (𝓝 (t₀, 0))
        (𝓝 (((t₀, 0), (t₀, 0)) : (ℝ × ℂ) × (ℝ × ℂ))) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    exact h3.eventually h2
  have h2 : ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), ‖fderiv ℝ κ p - D‖ ≤ c / 4 := by
    have h3 : ContinuousAt (fun p => ‖fderiv ℝ κ p - D‖) (t₀, 0) :=
      ((hκ.fderiv_right (m := 0) (by simp)).continuousAt.sub continuousAt_const).norm
    exact (h3.eventually (gt_mem_nhds (by simp [D]; positivity))).mono fun p => le_of_lt
  have h3 : ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), p.1 ∈ Icc (0 : ℝ) 1 → κ (p.1, 0) = 0 :=
    (continuous_fst.tendsto ((t₀, 0) : ℝ × ℂ)).eventually (eventually_nhdsWithin_iff.1 h0)
  filter_upwards [h1, h2, h3] with p h1 h2 h3 hp hp0
  have e : p - (p.1, 0) = (0, p.2) := by simp [Prod.ext_iff]
  have hn : ‖((0, p.2) : ℝ × ℂ)‖ = ‖p.2‖ := by simp [Prod.norm_def]
  rw [h3 hp, sub_zero, e, hn] at h1
  have h4 : ‖fderiv ℝ κ p (0, p.2) - D (0, p.2)‖ ≤ c / 4 * ‖p.2‖ := by
    have h5 := (fderiv ℝ κ p - D).le_of_opNorm_le h2 (0, p.2)
    rwa [hn] at h5
  have h5 := hcw p.2
  have hw : 0 < c * ‖p.2‖ := mul_pos hc (norm_pos_iff.2 hp0)
  set a := κ p
  set b := fderiv ℝ κ p (0, p.2)
  set l := D (0, p.2)
  have h6 : 3 / 4 * (c * ‖p.2‖) ≤ ‖a‖ := by linarith [norm_sub_norm_le l a, norm_sub_rev l a]
  have h7 : 3 / 4 * (c * ‖p.2‖) ≤ ‖b‖ := by linarith [norm_sub_norm_le l b, norm_sub_rev l b]
  have h8 : ‖a - b‖ ≤ 1 / 2 * (c * ‖p.2‖) := by
    linarith [norm_sub_le_norm_sub_add_norm_sub a l b, norm_sub_rev l b]
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  nlinarith [norm_nonneg (a - b)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {H₁ A : Set M} {O O' Q Q' : Set (ℝ × ℂ)} {n n' : ℝ × ℂ → M} {u q u' q' : M → ℝ}

/-- **Two tubes about one arc**: near the arc the distance in the second tube increases along the
radii of the first. -/
theorem eventually_rate_pos (hn : IsArcTube H₁ A O n) (hn' : IsArcTube H₁ A O' n')
    (h' : IsTubeFunctions H₁ n' Q' u' q') {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), p.1 ∈ Icc (0 : ℝ) 1 → p.2 ≠ 0 →
      0 < rate (𝓡 3) q' (n p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p ((0, p.2) : ℝ × ℂ)) := by
  have haxis : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℂ) ∈ tubeCylinder := fun t ht => ⟨ht, by simp⟩
  have hp₀ : ((t₀, 0) : ℝ × ℂ) ∈ O := hn.subset (haxis t₀ ht₀)
  obtain ⟨e, hes, het, rfl, he, he'⟩ :=
    exists_openPartialHomeomorph_of_injOn hn'.isOpen hn'.injOn hn'.isLocalDiffeomorphAt
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, e (s, 0) = n (t, 0) := fun t ht => by
    have h1 : n (t, 0) ∈ A := hn.image_axis ▸ ⟨(t, 0), ⟨ht, rfl⟩, rfl⟩
    rw [← hn'.image_axis] at h1
    obtain ⟨⟨s, w⟩, ⟨hs, rfl⟩, h2⟩ := h1
    exact ⟨s, hs, h2⟩
  obtain ⟨s₀, hs₀, hs⟩ := hA t₀ ht₀
  have hz₀ : ((s₀, 0) : ℝ × ℂ) ∈ O' := hn'.subset (haxis s₀ hs₀)
  have htar : n (t₀, 0) ∈ e.target := hs ▸ e.map_source (hes ▸ hz₀)
  -- the change of coordinates
  set σ : ℝ × ℂ → ℝ × ℂ := e.symm ∘ n with hσdef
  have hσ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ σ (t₀, 0) :=
    (hn.isLocalDiffeomorphAt _ hp₀).comp _ _
      (isLocalDiffeomorphAt_of_symm_contMDiffOn e.symm he' he htar)
  have hσs : ContDiffAt ℝ ∞ σ (t₀, 0) := hσ.contMDiffAt.contDiffAt
  have hσ0 : ∀ t ∈ Icc (0 : ℝ) 1, (σ (t, 0)).2 = 0 := fun t ht => by
    obtain ⟨s, hs, h1⟩ := hA t ht
    rw [hσdef, comp_apply, ← h1, e.left_inv (hes ▸ hn'.subset (haxis s hs))]
  set L := fderiv ℝ σ (t₀, 0) with hLdef
  have hL : Injective L := by
    have h1 := (hσ.mfderivToContinuousLinearEquiv (by simp)).injective
    have h2 := hσ.mfderivToContinuousLinearEquiv_coe (by simp)
    rw [mfderiv_eq_fderiv] at h2
    intro v w hvw
    refine h1 ?_
    exact ((DFunLike.congr_fun h2 v).trans hvw).trans (DFunLike.congr_fun h2 w).symm
  have hd : HasFDerivAt σ L (t₀, 0) := (hσs.differentiableAt (by simp)).hasFDerivAt
  set κ : ℝ × ℂ → ℂ := fun p => (σ p).2 with hκdef
  have hκ : ContDiffAt ℝ ∞ κ (t₀, 0) := contDiffAt_snd.comp (t₀, (0 : ℂ)) hσs
  have hκd : HasFDerivAt κ ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp L) (t₀, 0) :=
    hasFDerivAt_snd.comp _ hd
  have hL0 : (L (1, 0)).2 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t, (0 : ℂ))) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℂ))
    exact (uniqueDiffOn_Icc_zero_one t₀ ht₀).eq_deriv _
      (hκd.comp_hasDerivAt t₀ h1).hasDerivWithinAt
      ((hasDerivWithinAt_const t₀ (Icc 0 1) (0 : ℂ)).congr hσ0 (hσ0 t₀ ht₀))
  have key := eventually_inner_fderiv_pos hκ
    (eventually_nhdsWithin_of_forall hσ0) fun w hw => by
      rw [hκd.fderiv] at hw
      have h1 : (L (0, w)).2 = 0 := hw
      have h2 : L ((L (1, 0)).1 • (0, w) - (L (0, w)).1 • (1, 0)) = L 0 := by
        rw [map_sub, map_smul, map_smul, map_zero]
        refine Prod.ext ?_ ?_
        · simp [mul_comm]
        · simp [h1, hL0]
      have h3 : (L (1, 0)).1 ≠ 0 := fun h => by
        have h5 : L (1, 0) = L 0 := by rw [map_zero]; exact Prod.ext h hL0
        simpa using hL h5
      have h4 := congrArg Prod.snd (hL h2)
      simpa [h3] using h4
  have hσz : σ (t₀, 0) = (s₀, 0) := by
    rw [hσdef, comp_apply, ← hs, e.left_inv (hes ▸ hz₀)]
  have hq : ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), (q' ∘ n) p = ‖κ p‖ ^ 2 := by
    have h1 := h'.eventually_eq (s₀, 0) (h'.subset (haxis s₀ hs₀))
    rw [← hσz] at h1
    filter_upwards [hσs.continuousAt.eventually h1,
      (hn.isLocalDiffeomorphAt _ hp₀).contMDiffAt.continuousAt.eventually
        (e.open_target.mem_nhds htar)] with p h2 h3
    rw [comp_apply, ← e.right_inv h3]
    exact h2.2
  have hκ' : ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), DifferentiableAt ℝ κ p :=
    ((hκ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by simp)
  filter_upwards [key, hq.eventually_nhds, hκ', hn.isOpen.mem_nhds hp₀] with p h1 h2 h3 h4 hp hp0
  rw [rate_mfderiv (h'.contMDiff_snd.mdifferentiableAt (by simp))
    ((hn.isLocalDiffeomorphAt p h4).contMDiffAt.mdifferentiableAt (by simp)),
    (h3.hasFDerivAt.norm_sq.congr_of_eventuallyEq h2).fderiv]
  exact (add_pos (h1 hp hp0) (h1 hp hp0)).trans_eq (two_nsmul _).symm

/-- The axis of a tube consists of the points outside the domain at which the distance vanishes. -/
theorem mem_axis_iff (hn : IsArcTube H₁ A O n) (h : IsTubeFunctions H₁ n Q u q) {x : M} :
    x ∈ A ↔ 0 ≤ u x ∧ q x ≤ 0 := by
  constructor
  · rw [← hn.image_axis]
    rintro ⟨⟨t, w⟩, ⟨ht, hw : w = 0⟩, rfl⟩
    have h1 := (h.eventually_eq (t, w) (h.subset ⟨ht, by simp [hw]⟩)).self_of_nhds
    rw [h1.1, h1.2, hw]
    exact ⟨mul_nonneg ht.1 (sub_nonneg.2 ht.2), by simp⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨t, w⟩, hp, rfl⟩ := h.mem_image x h1 (by linarith)
    rw [(h.eventually_eq (t, w) (h.subset hp)).self_of_nhds.2] at h2
    have h3 : w = 0 := by simpa using h2.antisymm (sq_nonneg _)
    exact hn.image_axis ▸ ⟨(t, w), ⟨hp.1, h3⟩, rfl⟩

variable [CompactSpace M]

/-- **Thin tubes about one arc**: between two thin tubes both distances increase in a common
direction, which is tangent to the surface at its points. -/
theorem exists_thin (hn : IsArcTube H₁ A O n) (h : IsTubeFunctions H₁ n Q u q)
    (hn' : IsArcTube H₁ A O' n') (h' : IsTubeFunctions H₁ n' Q' u' q') :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x, 0 ≤ u x → (q x - r) * (q' x - r) ≤ 0 →
      ∃ w : TangentSpace (𝓡 3) x, 0 < rate (𝓡 3) q x w ∧ 0 < rate (𝓡 3) q' x w ∧
        (u x = 0 → 0 ≤ rate (𝓡 3) u x w ∧ 0 ≤ rate (𝓡 3) u' x w) := by
  set G : Set M := {x | 0 ≤ u x → x ∉ A → ∃ w : TangentSpace (𝓡 3) x,
    0 < rate (𝓡 3) q x w ∧ 0 < rate (𝓡 3) q' x w ∧
      (u x = 0 → 0 ≤ rate (𝓡 3) u x w ∧ 0 ≤ rate (𝓡 3) u' x w)}
  have hsign : ∀ x, u x ≤ 0 ↔ u' x ≤ 0 := fun x => (h.nonpos_iff x).trans (h'.nonpos_iff x).symm
  have hnn : ∀ x, 0 ≤ u x → 0 ≤ u' x := fun x hx => by
    by_contra! hlt
    have h0 : u x = 0 := hx.antisymm' ((hsign x).2 hlt.le)
    exact hlt.ne (eq_zero_of_sign_eq (h.contMDiff_fst.mdifferentiableAt (by simp))
      h'.contMDiff_fst.continuous.continuousAt h0 (h.mfderiv_ne_zero x h0) (.of_forall hsign))
  have hG : A ⊆ interior G := fun x₀ hx₀ => by
    rw [← hn.image_axis] at hx₀
    obtain ⟨⟨t₀, w₀⟩, ⟨ht₀ : t₀ ∈ Icc (0 : ℝ) 1, hw₀ : w₀ = 0⟩, rfl⟩ := hx₀
    subst hw₀
    have hp₀ : ((t₀, 0) : ℝ × ℂ) ∈ tubeCylinder := ⟨ht₀, by simp⟩
    obtain ⟨e, hes, -, rfl, -⟩ :=
      exists_openPartialHomeomorph_of_injOn hn.isOpen hn.injOn hn.isLocalDiffeomorphAt
    rw [mem_interior_iff_mem_nhds, ← e.map_nhds_eq (hes ▸ hn.subset hp₀)]
    refine eventually_map.2 ?_
    filter_upwards [eventually_rate_pos hn hn' h' ht₀, h.eventually_eq _ (h.subset hp₀),
      hn.isOpen.mem_nhds (hn.subset hp₀),
      prod_mem_nhds univ_mem (closedBall_mem_nhds (0 : ℂ) one_pos)] with p h1 h2 h3 h4 hup hpA
    rw [h2.1] at hup
    have h5 : p.1 ∈ Icc (0 : ℝ) 1 := by constructor <;> by_contra! <;> nlinarith
    have h6 : p.2 ≠ 0 := fun h => hpA (hn.image_axis ▸ ⟨p, ⟨h5, h⟩, rfl⟩)
    have h7 : p ∈ Q := h.subset ⟨h5, h4.2⟩
    have h8 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) e p :=
      (hn.isLocalDiffeomorphAt p h3).contMDiffAt.mdifferentiableAt (by simp)
    have h9 : 0 ≤ rate (𝓡 3) u (e p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) e p ((0, p.2) : ℝ × ℂ)) := by
      simp [h.rate_fst h7 h8]
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) e p ((0, p.2) : ℝ × ℂ), ?_, h1 h5 h6, fun h0 => ⟨h9, ?_⟩⟩
    · rw [h.rate_snd h7 h8, real_inner_self_eq_norm_sq]
      positivity
    · exact rate_nonneg_of_sign_eq (h.contMDiff_fst.mdifferentiableAt (by simp))
        (h'.contMDiff_fst.mdifferentiableAt (by simp)) h0 (h.mfderiv_ne_zero _ h0)
        (.of_forall hsign) h9
  obtain ⟨ε, hε, hεG⟩ := ((isClosed_le continuous_const h.contMDiff_fst.continuous).inter
    isOpen_interior.isClosed_compl).isCompact.exists_forall_le' (a := 0)
    (f := fun x => min (q x) (q' x))
    (h.contMDiff_snd.continuous.min h'.contMDiff_snd.continuous).continuousOn
    (s := {x | 0 ≤ u x} ∩ (interior G)ᶜ) fun x ⟨hx, hxG⟩ => by
      refine lt_min (not_le.1 fun h0 => hxG (hG ?_)) (not_le.1 fun h0 => hxG (hG ?_))
      exacts [(mem_axis_iff hn h).2 ⟨hx, h0⟩, (mem_axis_iff hn' h').2 ⟨hnn x hx, h0⟩]
  refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, fun x hx hqx => ?_⟩
  have hr : min (ε / 2) 1 < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr0 : 0 < min (ε / 2) 1 := by positivity
  have hxG : x ∈ interior G := by
    by_contra hxG
    have h1 := le_min_iff.1 (hεG x ⟨hx, hxG⟩)
    exact (mul_pos (sub_pos.2 (hr.trans_le h1.1)) (sub_pos.2 (hr.trans_le h1.2))).not_ge hqx
  refine interior_subset hxG hx fun hxA => ?_
  have h1 := ((mem_axis_iff hn h).1 hxA).2
  have h2 := ((mem_axis_iff hn' h').1 hxA).2
  nlinarith

end Manifold3.ArcStabilisation
