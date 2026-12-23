/-
The image of the unit sphere by a map transverse to the rays is a radial graph.
-/
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Radial graphs

A map of the unit sphere of space into punctured space whose derivative meets the rays only in
`0` has as its image a radial graph `θ ↦ exp (u θ) • θ`: followed by the radial projection it is a
covering of the sphere by the sphere, hence a homeomorphism.

* `Riemannian.Neck.exists_cos_sin_eq`: two unit vectors are joined by an arc of a great circle.
* `Riemannian.Neck.exists_radial_graph`: the statement above.
-/

open Set Filter Metric Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Riemannian.Neck

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Two unit vectors lie on a great circle, at distance at most `π`. -/
theorem exists_cos_sin_eq {y z : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ∃ (e : E) (t : ℝ), ‖e‖ = 1 ∧ ⟪y, e⟫ = 0 ∧ t ∈ Icc 0 Real.pi ∧
      z = Real.cos t • y + Real.sin t • e := by
  set c := ⟪y, z⟫ with hc
  have hc1 : |c| ≤ 1 := by simpa [hy, hz] using abs_real_inner_le_norm y z
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc1
  set d := z - c • y with hd
  have hdy : ⟪y, d⟫ = 0 := by
    rw [hd, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy, ← hc]
    ring
  have hdn : ‖d‖ = √(1 - c ^ 2) := by
    refine (Real.sqrt_sq (norm_nonneg d)).symm.trans (congrArg Real.sqrt ?_)
    rw [hd, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hy, hz,
      real_inner_comm, ← hc, mul_one, sq_abs]
    ring
  obtain ⟨e, he, hye, hde⟩ : ∃ e : E, ‖e‖ = 1 ∧ ⟪y, e⟫ = 0 ∧ d = ‖d‖ • e := by
    rcases eq_or_ne d 0 with h0 | h0
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.ker_ne_bot_of_finrank_lt (f := (innerSL ℝ y : E →L[ℝ] ℝ).toLinearMap)
          (by simp))
      refine ⟨‖u‖⁻¹ • u, ?_, ?_, by simp [h0]⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
      · rw [real_inner_smul_right, show ⟪y, u⟫ = 0 from hu, mul_zero]
    · refine ⟨‖d‖⁻¹ • d, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · rw [real_inner_smul_right, hdy, mul_zero]
      · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
  refine ⟨e, Real.arccos c, he, hye, ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩, ?_⟩
  rw [Real.cos_arccos hc₁ hc₂, Real.sin_arccos, ← hdn, ← hde, hd, add_sub_cancel]

/-- The extension of degree one of a map of the sphere. -/
def homExt (τ : E → E) (z : E) : E := ‖z‖ • τ (‖z‖⁻¹ • z)

theorem homExt_smul (τ : E → E) {k : ℝ} (hk : 0 < k) {y : E} (hy : ‖y‖ = 1) :
    homExt τ (k • y) = k • τ y := by
  rw [homExt, norm_smul, hy, mul_one, Real.norm_of_nonneg hk.le, smul_smul, inv_mul_cancel₀ hk.ne',
    one_smul]

/-- The derivative of the extension at a unit vector. -/
theorem hasFDerivAt_homExt {τ : E → E} {y : E} (hy : ‖y‖ = 1) (hτ : DifferentiableAt ℝ τ y) :
    HasFDerivAt (homExt τ) ((innerSL ℝ y).smulRight (τ y) +
      (fderiv ℝ τ y).comp (ContinuousLinearMap.id ℝ E - (innerSL ℝ y).smulRight y)) y := by
  have hn : HasFDerivAt (fun z : E => ‖z‖) (innerSL ℝ y) y := by
    refine (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by simp [hy])).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Real.sqrt_sq (norm_nonneg z)).symm)).congr_fderiv ?_
    ext v
    simp [hy]
  have hi : HasFDerivAt (fun z : E => ‖z‖⁻¹) (-innerSL ℝ y) y := by
    refine ((hasDerivAt_inv (by simp [hy])).comp_hasFDerivAt (f := fun z : E => ‖z‖) y
      hn).congr_fderiv ?_
    simp [hy]
  have hz : HasFDerivAt (fun z : E => ‖z‖⁻¹ • z)
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ y).smulRight y) y := by
    refine (hi.smul (hasFDerivAt_id y)).congr_fderiv ?_
    ext v
    simp [hy, sub_eq_add_neg]
  have hy1 : ‖y‖⁻¹ • y = y := by simp [hy]
  have ht : HasFDerivAt (fun z : E => τ (‖z‖⁻¹ • z))
      ((fderiv ℝ τ y).comp (ContinuousLinearMap.id ℝ E - (innerSL ℝ y).smulRight y)) y :=
    HasFDerivAt.comp (f := fun z : E => ‖z‖⁻¹ • z) y (hy1.symm ▸ hτ.hasFDerivAt) hz
  refine (hn.smul ht).congr_fderiv ?_
  ext v
  simp [hy, add_comm]

/-- **Radial graphs.** If `τ` is smooth near the unit sphere, does not vanish there and its
derivative takes no non-zero tangent vector of the sphere to a multiple of its value, then it
takes the sphere onto a radial graph. -/
theorem exists_radial_graph {τ : E → E} (hτ : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ ∞ τ y)
    (h0 : ∀ y, ‖y‖ = 1 → τ y ≠ 0)
    (htrans : ∀ y u, ‖y‖ = 1 → ⟪y, u⟫ = 0 → ∀ a : ℝ, fderiv ℝ τ y u = a • τ y → u = 0) :
    ∃ u : sphere (0 : E) 1 → ℝ, Continuous u ∧ range (fun θ : sphere (0 : E) 1 => Real.exp (u θ) • (θ : E)) = τ '' sphere (0 : E) 1 := by
  have hn : ∀ θ : sphere (0 : E) 1, ‖(θ : E)‖ = 1 := fun θ => mem_sphere_zero_iff_norm.1 θ.2
  have hτc : Continuous fun θ : sphere (0 : E) 1 => τ θ := continuous_iff_continuousAt.2 fun θ =>
    ((hτ _ (hn θ)).continuousAt).comp continuous_subtype_val.continuousAt
  have hτ0 : ∀ θ : sphere (0 : E) 1, ‖τ θ‖ ≠ 0 := fun θ => norm_ne_zero_iff.2 (h0 _ (hn θ))
  let f : sphere (0 : E) 1 → sphere (0 : E) 1 := fun θ => ⟨‖τ θ‖⁻¹ • τ θ, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hτ0 θ)])⟩
  have hf : Continuous f := ((hτc.norm.inv₀ hτ0).smul hτc).subtype_mk _
  have hfτ : ∀ θ : sphere (0 : E) 1, ‖τ θ‖ • ((f θ : sphere (0 : E) 1) : E) = τ θ := fun θ => smul_inv_smul₀ (hτ0 θ) _
  -- the extension is a local homeomorphism at unit vectors
  have hP : ∀ θ : sphere (0 : E) 1, ∃ P : OpenPartialHomeomorph E E, (θ : E) ∈ P.source ∧
      ∀ z, P z = homExt τ z := by
    intro θ
    have hθ := hn θ
    have hθ0 : (θ : E) ≠ 0 := fun h => by simp [h] at hθ
    have hH : ContDiffAt ℝ ∞ (homExt τ) θ := by
      have hh : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) θ := contDiffAt_norm ℝ hθ0
      refine hh.smul (ContDiffAt.comp (g := τ) (f := fun z : E => ‖z‖⁻¹ • z) (θ : E) ?_
        ((hh.inv (norm_ne_zero_iff.2 hθ0)).smul contDiffAt_id))
      simpa [hθ] using hτ _ hθ
    have hd := hasFDerivAt_homExt hθ ((hτ _ hθ).differentiableAt (by simp))
    set L := (innerSL ℝ (θ : E)).smulRight (τ θ) + (fderiv ℝ τ θ).comp
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ (θ : E)).smulRight (θ : E)) with hL
    have hinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      have hv' : ⟪(θ : E), v⟫ • τ θ + fderiv ℝ τ θ (v - ⟪(θ : E), v⟫ • (θ : E)) = 0 := hv
      have hu := htrans θ (v - ⟪(θ : E), v⟫ • (θ : E)) hθ (by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ]; ring)
        (-⟪(θ : E), v⟫) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hv')
      rw [hu, map_zero, add_zero] at hv'
      rw [(smul_eq_zero.1 hv').resolve_right (h0 _ hθ), zero_smul, sub_zero] at hu
      exact hu
    have hd' : HasFDerivAt (homExt τ)
        ((LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv : E →L[ℝ] E)
        θ := hd
    exact ⟨hH.toOpenPartialHomeomorph _ hd' (by simp),
      hH.mem_toOpenPartialHomeomorph_source hd' _, fun z => rfl⟩
  have hhom : IsLocalHomeomorph f := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun θ => ?_
    obtain ⟨P, hPs, hPf⟩ := hP θ
    -- injectivity near `θ`
    have hk : ContinuousAt (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 => (‖τ p.1‖ / ‖τ p.2‖) • (p.2 : E)) (θ, θ) :=
      (((hτc.norm.comp continuous_fst).div (hτc.norm.comp continuous_snd) fun p => hτ0 p.2).smul
        (continuous_subtype_val.comp continuous_snd)).continuousAt
    have hk0 : (‖τ θ‖ / ‖τ θ‖) • (θ : E) = θ := by rw [div_self (hτ0 θ), one_smul]
    have := hk.preimage_mem_nhds (hk0.symm ▸ P.open_source.mem_nhds hPs)
    rw [nhds_prod_eq, mem_prod_iff] at this
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := this
    have hU₃ : ∀ᶠ z : sphere (0 : E) 1 in 𝓝 θ, (z : E) ∈ P.source :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hPs)
    obtain ⟨U, hUsub, hUo, hθU⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hU₁ hU₂) hU₃)
    refine ⟨U, hUo.mem_nhds hθU, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hf.comp continuous_subtype_val) ?_ ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : f a = f b := hab
      set k := ‖τ a‖ / ‖τ b‖ with hkdef
      have hkp : 0 < k := div_pos (lt_of_le_of_ne (norm_nonneg _) (hτ0 a).symm)
        (lt_of_le_of_ne (norm_nonneg _) (hτ0 b).symm)
      have e : P (k • (b : E)) = P (a : E) := by
        rw [hPf, hPf, homExt_smul τ hkp (hn b)]
        conv_rhs => rw [← one_smul ℝ (a : E), homExt_smul τ one_pos (hn a), one_smul, ← hfτ a,
          hab']
        conv_lhs => rw [← hfτ b, smul_smul, hkdef, div_mul_cancel₀ _ (hτ0 b)]
      have hba : k • (b : E) = a :=
        P.injOn (hsub (mk_mem_prod (hUsub ha).1.1 (hUsub hb).1.2)) (hUsub ha).2 e
      have hk1 : k = 1 := by
        simpa [norm_smul, hn, abs_of_pos hkp] using congrArg norm hba
      rw [hk1, one_smul] at hba
      exact Subtype.ext (Subtype.ext hba.symm)
    · refine IsOpenMap.domRestrict (isOpenMap_iff_nhds_le.2 fun a s hs => ?_) hUo
      rw [Filter.mem_map] at hs
      obtain ⟨Q, hQs, hQf⟩ := hP a
      obtain ⟨W, hW, hWs⟩ := mem_nhds_subtype _ a (f ⁻¹' s) |>.1 hs
      set O : Set E := (fun z : E => ‖z‖⁻¹ • z) ⁻¹' W ∩ {z | z ≠ 0} with hO
      have ha0 : (a : E) ≠ 0 := fun h => by simpa [h] using hn a
      have hOn : O ∈ 𝓝 (a : E) := by
        refine inter_mem ?_ (isOpen_ne.mem_nhds ha0)
        refine ContinuousAt.preimage_mem_nhds ((continuous_norm.continuousAt.inv₀
          (norm_ne_zero_iff.2 ha0)).smul continuousAt_id) ?_
        simpa [hn a] using hW
      have himg : Q '' O ∈ 𝓝 (τ a) := by
        have := image_mem_map (m := Q) hOn
        rwa [Q.map_nhds_eq hQs, hQf, ← one_smul ℝ (a : E), homExt_smul τ one_pos (hn a),
          one_smul] at this
      have hpre : ∀ᶠ θ' : sphere (0 : E) 1 in 𝓝 (f a), ‖τ a‖ • (θ' : E) ∈ Q '' O :=
        (continuous_subtype_val.const_smul ‖τ a‖).continuousAt.preimage_mem_nhds
          (by show Q '' O ∈ 𝓝 (‖τ a‖ • ((f a : sphere (0 : E) 1) : E)); rw [hfτ]; exact himg)
      filter_upwards [hpre] with θ' ⟨z, ⟨hzW, hz0⟩, hzQ⟩
      have hzn : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      set b : sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 hzn⟩
      have hb : b ∈ f ⁻¹' s := hWs hzW
      suffices f b = θ' from this ▸ hb
      have e : ‖z‖ • τ b = ‖τ a‖ • (θ' : E) := (hQf z).symm.trans hzQ
      refine Subtype.ext ?_
      show ‖τ b‖⁻¹ • τ b = θ'
      have e' := congrArg norm e
      rw [norm_smul, norm_smul, norm_norm, norm_norm, hn θ', mul_one] at e'
      rw [← e', ← smul_smul, smul_right_inj (norm_ne_zero_iff.2 hz0)] at e
      rw [e, norm_smul, norm_norm, hn θ', mul_one, inv_smul_smul₀ (hτ0 b)]
  have hcov : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.1 hhom
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : PathConnectedSpace (sphere (0 : E) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
  have : SimplyConnectedSpace (sphere (0 : E) 1) := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hsurj : Function.Surjective f :=
    range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hf).isClosed,
      hhom.isOpenMap.isOpen_range⟩ (range_nonempty f))
  let F := hf.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hcov.injective_of_simplyConnectedSpace, hsurj⟩)
  refine ⟨fun θ => Real.log ‖τ (F.symm θ)‖,
    (hτc.comp F.symm.continuous).norm.log fun θ => hτ0 _, ?_⟩
  rw [Set.image_eq_range, ← F.symm.surjective.range_comp fun θ : sphere (0 : E) 1 => τ θ]
  refine congrArg range (funext fun θ => ?_)
  have hfθ : f (F.symm θ) = θ := F.apply_symm_apply θ
  show Real.exp (Real.log ‖τ (F.symm θ)‖) • (θ : E) = τ (F.symm θ)
  rw [Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (hτ0 _).symm)]
  conv_rhs => rw [← hfτ (F.symm θ), hfθ]

end Riemannian.Neck
