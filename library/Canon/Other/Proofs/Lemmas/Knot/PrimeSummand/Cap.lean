import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Knot.Alexander.SphereGerm
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Discs of the round sphere made flat

A diffeomorphism of space agrees with the inversion at the south pole near a given disc of the
horizontal plane. So the closed unit disc of an immersed plane that covers the round sphere less a
point is the image of the flat disc by a diffeomorphism of space that takes the plane near it into
the sphere and the space below into the ball. A diffeomorphism of the plane fixed off the open
unit disc takes the origin to any of its points.

## Main results

* `Canon.Alexander.exists_diffeomorph_eq_southInversion`
* `Canon.Alexander.exists_diffeomorph_cap`
* `Canon.Alexander.exists_diffeomorph_recentre`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- A diffeomorphism of space agrees with the inversion at the south pole near a disc of the
horizontal plane. -/
theorem exists_diffeomorph_eq_southInversion (R : ℝ) :
    ∃ Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ∀ᶠ p in 𝓝ˢ (planeDisc R), Ψ p = southInversion p := by
  -- the inversion after scaling by `t`, with the scale and the limit map taken out
  set d : ℝ × (ℂ × ℝ) → ℝ := fun q => ‖q.1 • q.2.1‖ ^ 2 + (q.1 * q.2.2 + 1) ^ 2
  set f : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q =>
    ((d q)⁻¹ • q.2.1 - q.2.1, (q.2.2 + q.1 * sqNorm q.2) / d q - q.2.2)
  have hd : ContDiff ℝ ∞ d :=
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.smul (contDiff_fst.comp contDiff_snd))).add
      (((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).add contDiff_const).pow 2)
  have hW : IsOpen {q | 0 < d q} := isOpen_lt continuous_const hd.continuous
  have hz : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hh : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hf : ContDiffOn ℝ ∞ f {q | 0 < d q} := by
    have h : ∀ q ∈ {q | 0 < d q}, d q ≠ 0 := fun q hq => ne_of_gt hq
    exact (((hd.contDiffOn.inv h).smul hz.contDiffOn).sub hz.contDiffOn).prodMk
      (((hh.add (contDiff_fst.mul (contDiff_sqNorm.comp contDiff_snd))).contDiffOn.div
        hd.contDiffOn h).sub hh.contDiffOn)
  have hstep := exists_diffeomorph_step hW hf (L := planeDisc R) (O := univ) (t₀ := 0)
    ((isCompact_closedBall (0 : ℂ) R).prod isCompact_singleton) isOpen_univ (subset_univ _)
    (fun y _ => show 0 < d (0, y) by simp [d]) (fun y _ => by simp [f, d]) 0
  obtain ⟨t, hstep, ht⟩ := ((hstep.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨H₁, hH₁, -⟩ := hstep fun y _ _ => rfl
  have ht0 : (0 : ℝ) < t := ht
  obtain ⟨H, R', hH, -, hfix⟩ := planeExtends_affine (α := (t : ℂ)) (β := 0) (b := 0) (c := 0)
    (γ := t) (K := planeDisc R) (by simp [ht0.ne']) ht0
    ((isCompact_closedBall (0 : ℂ) R).prod isCompact_singleton) fun y hy => hy.2
  obtain ⟨θ, hθ⟩ := exists_diffeomorph_inversion H hfix
  let A : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun q => ((2 * t) • q.1, 1 - 2 * t * q.2),
      fun q => ((2 * t)⁻¹ • q.1, (1 - q.2) / (2 * t)),
      fun q => by
        refine Prod.ext ?_ ?_
        · simp only [smul_smul, inv_mul_cancel₀ (by positivity : 2 * t ≠ 0), one_smul]
        · simp only; field_simp; ring,
      fun q => by
        refine Prod.ext ?_ ?_
        · simp only [smul_smul, mul_inv_cancel₀ (by positivity : 2 * t ≠ 0), one_smul]
        · simp only; field_simp; ring⟩,
    (((contDiff_fst (𝕜 := ℝ)).const_smul (2 * t)).prodMk
      (contDiff_const.sub (contDiff_const.mul contDiff_snd))).contMDiff,
    (((contDiff_fst (𝕜 := ℝ)).const_smul (2 * t)⁻¹).prodMk
      ((contDiff_const.sub contDiff_snd).div_const _)).contMDiff⟩
  refine ⟨(H₁.trans A).trans θ.symm, ?_⟩
  have hpos : ∀ᶠ p in 𝓝ˢ (planeDisc R), 0 < d (t, p) := by
    refine (isOpen_lt continuous_const
      (hd.continuous.comp (Continuous.prodMk_right t))).mem_nhdsSet.2 fun p hp => ?_
    have hp0 : p.2 = 0 := hp.2
    simp only [d, mem_ofPred_eq, comp_apply, hp0, mul_zero, zero_add]
    positivity
  filter_upwards [hH₁, hH, hpos] with p h₁ h₂ h₃
  have hscale : A (H₁ p) = southInversion (t • p.1, t * p.2) := by
    rw [h₁]
    have hne : ‖t • p.1‖ ^ 2 + (t * p.2 + 1) ^ 2 ≠ 0 := h₃.ne'
    show ((2 * t) • (p.1 + ((d (t, p))⁻¹ • p.1 - p.1)),
      1 - 2 * t * (p.2 + ((p.2 + t * sqNorm p) / d (t, p) - p.2))) = _
    simp only [southInversion, sqNorm_sub_south, add_sub_cancel, d, smul_smul]
    refine Prod.ext ?_ ?_
    · simp only; congr 1; ring
    · simp only [sqNorm]
      rw [mul_div_assoc', one_sub_div hne, div_sub_one hne]
      congr 1
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      ring
  show θ.symm (A (H₁ p)) = southInversion p
  rw [hscale, ← θ.symm_apply_apply (southInversion p), hθ, southInversion_southInversion, h₂]
  congr 2
  simp [Complex.real_smul]

/-- The closed unit disc of an immersed plane covering the sphere less a point is made flat by a
diffeomorphism of space which near it takes the plane into the sphere and the space below into
the ball. -/
theorem exists_diffeomorph_cap {c : ℂ → ℂ × ℝ} (hc : ContDiff ℝ ∞ c) (hinj : Injective c)
    (hd : ∀ w, Injective (fderiv ℝ c w)) {q : ℂ × ℝ} (hq : q ∈ roundSphere)
    (hrange : range c = roundSphere \ {q}) :
    ∃ (Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (U : Set (ℂ × ℝ)), IsOpen U ∧ planeDisc 1 ⊆ U ∧
      (∀ p ∈ U, sqNorm (Φ p) = 1 ↔ p.2 = 0) ∧ (∀ p ∈ U, sqNorm (Φ p) < 1 ↔ p.2 < 0) ∧
      ∀ w, ‖w‖ ≤ 1 → Φ (w, 0) = c w := by
  obtain ⟨T, hT, hTq⟩ := exists_turn_to_south (show sqNorm q = 1 from hq)
  have hTs : ∀ p, sqNorm (T.symm p) = sqNorm p := fun p => by
    rw [← hT (T.symm p), T.apply_symm_apply]
  have hcS : ∀ w, sqNorm (T (c w)) = 1 ∧ T (c w) ≠ south := fun w => by
    obtain ⟨h1, h2⟩ : c w ∈ roundSphere \ {q} := hrange ▸ mem_range_self w
    exact ⟨(hT _).trans h1, fun e => h2 (T.injective (e.trans hTq.symm))⟩
  set φ : ℂ → ℂ := fun w => (southInversion (T (c w))).1
  have hφ : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun w =>
    (ContDiffAt.comp (g := southInversion) w (contDiffAt_southInversion (hcS w).2)
      (T.contDiff.comp hc).contDiffAt).fst
  have hφc : ∀ w, c w = T.symm (southInversion (φ w, 0)) := fun w => by
    have h : (φ w, (0 : ℝ)) = southInversion (T (c w)) :=
      Prod.ext rfl ((southInversion_snd_eq_zero_iff (hcS w).2).2 (hcS w).1).symm
    rw [h, southInversion_southInversion, T.symm_apply_apply]
  have hne : ∀ z : ℂ, ((z, 0) : ℂ × ℝ) ≠ south := fun z e => by
    simpa [south] using congrArg Prod.snd e
  have hφbij : Bijective φ := by
    refine ⟨fun a b hab => hinj (by rw [hφc, hφc b, hab]), fun z => ?_⟩
    have hz : T.symm (southInversion (z, 0)) ∈ roundSphere \ {q} := by
      refine ⟨(hTs _).trans ((southInversion_snd_eq_zero_iff (southInversion_ne_south (hne z))).1
        (by rw [southInversion_southInversion])), fun e => southInversion_ne_south (hne z) ?_⟩
      rw [← T.apply_symm_apply (southInversion (z, 0)), e, hTq]
    obtain ⟨w, hw⟩ := hrange.symm ▸ hz
    refine ⟨w, ?_⟩
    show (southInversion (T (c w))).1 = z
    rw [hw, T.apply_symm_apply, southInversion_southInversion]
  have hφd : ∀ w, Injective (fderiv ℝ φ w) := fun w => by
    have h : ContDiffAt ℝ ∞ (fun z => T.symm (southInversion (z, 0))) (φ w) :=
      T.symm.contDiff.contDiffAt.comp (φ w) ((contDiffAt_southInversion (hne (φ w))).comp (φ w)
        (contDiff_id.prodMk contDiff_const).contDiffAt)
    have h' := hd w
    rw [show c = (fun z => T.symm (southInversion (z, 0))) ∘ φ from funext hφc,
      fderiv_comp w (h.differentiableAt (by simp)) (hφ.differentiable (by simp) w)] at h'
    exact fun a b hab => h' (by simp only [ContinuousLinearMap.comp_apply, hab])
  obtain ⟨G, hG⟩ := exists_diffeomorph_of_bijective hφ hφbij hφd
  obtain ⟨R, hR⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image hφ.continuous).isBounded.subset_closedBall 0
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_eq_southInversion R
  obtain ⟨N, hN, hRN, hNΨ⟩ := eventually_nhdsSet_iff_exists.1 hΨ
  let F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (G p.1, -p.2), fun p => (G.symm p.1, -p.2), fun p => by simp, fun p => by simp⟩,
    ((G.contDiff.comp contDiff_fst).prodMk contDiff_snd.neg).contMDiff,
    ((G.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd.neg).contMDiff⟩
  have hF : ∀ p, F p = (φ p.1, -p.2) := fun p => by
    show (G p.1, -p.2) = _
    rw [hG]
  have hRN' : ∀ w, ‖w‖ ≤ 1 → ((φ w, 0) : ℂ × ℝ) ∈ N := fun w hw =>
    hRN ⟨hR ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩, rfl⟩
  refine ⟨(F.trans Ψ).trans T.symm, F ⁻¹' (N ∩ {p | |p.2| < 1}),
    (hN.inter (isOpen_lt continuous_snd.abs continuous_const)).preimage F.continuous,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun w hw => ?_⟩
  · have hp0 : p.2 = 0 := hp.2
    rw [mem_preimage, hF, hp0, neg_zero]
    exact ⟨hRN' _ (mem_closedBall_zero_iff.1 hp.1), by simp⟩
  · have hS : F p ≠ south := fun e => by
      simpa [e, south] using hp.2
    show sqNorm (T.symm (Ψ (F p))) = 1 ↔ _
    rw [hTs, hNΨ _ hp.1, ← southInversion_snd_eq_zero_iff (southInversion_ne_south hS),
      southInversion_southInversion, hF, neg_eq_zero]
  · have hS : F p ≠ south := fun e => by
      simpa [e, south] using hp.2
    show sqNorm (T.symm (Ψ (F p))) < 1 ↔ _
    rw [hTs, hNΨ _ hp.1, ← southInversion_snd_pos_iff (southInversion_ne_south hS),
      southInversion_southInversion, hF, neg_pos]
  · show T.symm (Ψ (F (w, 0))) = c w
    rw [hφc, hF, neg_zero, hNΨ _ (hRN' w hw)]

/-- A point of the open unit disc is the image of its centre by a diffeomorphism of the plane
fixed off the disc. -/
theorem exists_diffeomorph_recentre {z₀ : ℂ} (hz : ‖z₀‖ < 1) :
    ∃ M : ℂ ≃ₘ[ℝ] ℂ, M 0 = z₀ ∧ ∀ w, 1 ≤ ‖w‖ → M w = w := by
  set r : ℝ := ‖z₀‖
  have hr : 0 ≤ r := norm_nonneg _
  set ρ : ℝ := (1 + r) / 2
  let b : ContDiffBump (0 : ℝ) :=
    ⟨(1 - ρ) / 2, 1 - ρ, by simp only [ρ]; linarith, by simp only [ρ]; linarith⟩
  obtain ⟨Φ, -, -, hΦ, hΦ0⟩ := Canon.exists_diffeomorph_shift (E := ℝ)
    (s := fun y => r * b y) (contDiff_const.mul b.contDiff) (S := r)
    (fun y => by
      rw [abs_mul, abs_of_nonneg hr, abs_of_nonneg b.nonneg]
      exact mul_le_of_le_one_right hr b.le_one)
    (l := -ρ) (a := 0) (b := r) (u := ρ) (by simp only [ρ]; linarith) (by simp only [ρ]; linarith)
  let e : ℂ ≃L[ℝ] ℝ × ℝ :=
    Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  let u : ℂ ≃L[ℝ] ℂ := (rotation (Circle.exp z₀.arg)).toContinuousLinearEquiv
  refine ⟨(((u.symm.trans e).toDiffeomorph.trans Φ).trans e.symm.toDiffeomorph).trans
    u.toDiffeomorph, ?_, fun w hw => ?_⟩
  · show u (e.symm (Φ (e (u.symm 0)))) = z₀
    rw [map_zero, map_zero, show (0 : ℝ × ℝ) = (0, 0) from rfl,
      hΦ 0 0 (left_mem_Icc.2 hr)
        (by rw [zero_add, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), mul_one]
            exact right_mem_Icc.2 hr),
      zero_add, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), mul_one]
    have he : e.symm (0, r) = (r : ℂ) := e.symm_apply_eq.2 rfl
    rw [he]
    show (Circle.exp z₀.arg : ℂ) * r = z₀
    rw [Circle.coe_exp, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z₀
  · show u (e.symm (Φ (e (u.symm w)))) = w
    have hv : ‖u.symm w‖ = ‖w‖ := (rotation (Circle.exp z₀.arg)).symm.norm_map w
    set v := u.symm w with hvdef
    have hfix : Φ (e v) = e v := by
      refine hΦ0 v.im v.re (or_iff_not_imp_left.2 fun hs hmem => ?_)
      have him : |v.im| < 1 - ρ := not_le.1 fun h =>
        hs (by rw [b.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero])
      have hre : |v.re| < ρ := abs_lt.2 hmem
      linarith [Complex.norm_le_abs_re_add_abs_im v]
    rw [hfix, e.symm_apply_apply, hvdef, u.apply_symm_apply]

end Canon.Alexander

end
