import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Embeddings of a ball extend to diffeomorphisms of the space

An embedding of a neighbourhood of the closed unit ball of Euclidean space agrees near the ball
with a diffeomorphism of the space. Composed with a linear map it has differential the identity at
the centre; then a rescaled copy of it extends by a supported diffeotopy, and the rescaling is
undone by a contraction supported in the domain, carried along the embedding.

## Main results

* `Canon.exists_radialContraction`
* `Canon.exists_diffeomorph_eqOn_closedBall`
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology RealInnerProductSpace Manifold

namespace Canon

variable {n : ℕ}

/-- A diffeomorphism of space fixed outside a ball is the homothety of ratio `δ` on a smaller
one. -/
theorem exists_radialContraction {a b δ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ g : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ x ∈ closedBall 0 a, g x = δ • x) ∧ ∀ x ∉ closedBall 0 b, g x = x := by
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set s : ℝ → ℝ := fun u => Real.smoothTransition ((u - a ^ 2) / (b ^ 2 - a ^ 2)) with hsdef
  set c : ℝ → ℝ := fun u => δ + (1 - δ) * s u with hcdef
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hc : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_const.mul hs)
  have hcmono : Monotone c := fun u v huv => by
    have h := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right huv (a ^ 2)) hd.le)
    simp only [hcdef, hsdef]
    nlinarith
  have hcpos : ∀ u, 0 < c u := fun u => by
    have := Real.smoothTransition.nonneg ((u - a ^ 2) / (b ^ 2 - a ^ 2))
    simp only [hcdef, hsdef]
    nlinarith
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => c (‖x‖ ^ 2) • x
    with hfdef
  have hf : ContDiff ℝ ∞ f := (hc.comp (contDiff_norm_sq ℝ)).smul contDiff_id
  have hout : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) b, f x = x := fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    have hb2 : b ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by linarith) hx.le 2
    have : s (‖x‖ ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
    simp [hfdef, hcdef, this]
  have hinj : Injective f := fun x y hxy => by
    have hn : ∀ z, ‖f z‖ = c (‖z‖ ^ 2) * ‖z‖ := fun z => by
      rw [hfdef, norm_smul, Real.norm_of_nonneg (hcpos _).le]
    have hlt : ∀ {p q : EuclideanSpace ℝ (Fin n)}, ‖p‖ < ‖q‖ → ‖f p‖ < ‖f q‖ := fun {p q} h => by
      rw [hn, hn]
      exact (mul_le_mul_of_nonneg_right (hcmono (pow_le_pow_left₀ (norm_nonneg _) h.le 2))
        (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h (hcpos _))
    have hxn : ‖x‖ = ‖y‖ := le_antisymm (not_lt.1 fun h => (hlt h).ne (by rw [hxy]))
      (not_lt.1 fun h => (hlt h).ne (by rw [hxy]))
    simp only [hfdef, hxn] at hxy
    exact smul_right_injective _ (hcpos _).ne' hxy
  have hfd : ∀ x, Injective (fderiv ℝ f x) := fun x => by
    have hd' : HasFDerivAt f (c (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ _ +
        (deriv c (‖x‖ ^ 2) • (2 • innerSL ℝ x)).smulRight x) x :=
      ((hc.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul (hasFDerivAt_id x)
    rw [hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat] at hv
    have hk : 0 ≤ deriv c (‖x‖ ^ 2) := hcmono.deriv_nonneg
    have h1 := congrArg (⟪x, ·⟫) hv
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at h1
    have h2 : ⟪x, v⟫ = 0 := by
      have h3 : ⟪x, v⟫ * (c (‖x‖ ^ 2) + deriv c (‖x‖ ^ 2) * 2 * ‖x‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right
        (add_pos_of_pos_of_nonneg (hcpos _) (by positivity)).ne'
    rw [h2] at hv
    simpa [(hcpos _).ne'] using hv
  obtain ⟨g, hg⟩ := exists_diffeomorph_of_bijective hf
    ⟨hinj, surjective_of_eq_id_outside hf hfd (isCompact_closedBall 0 b) hout⟩ hfd
  refine ⟨g, fun x hx => ?_, fun x hx => by rw [hg, hout x hx]⟩
  rw [mem_closedBall_zero_iff] at hx
  have ha2 : ‖x‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have : s (‖x‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  simp [hg, hfdef, hcdef, this]

/-- An embedding of a neighbourhood of the closed unit ball agrees near it with a diffeomorphism
of space. -/
theorem exists_diffeomorph_eqOn_closedBall {U : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hU : IsOpen U)
    (hBU : closedBall 0 1 ⊆ U) (hs : ContDiffOn ℝ ∞ h U) (hinj : InjOn h U)
    (hd : ∀ x ∈ U, Injective (fderiv ℝ h x)) :
    ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ᶠ x in 𝓝ˢ (closedBall 0 1), H x = h x := by
  obtain ⟨c, hc, hcU⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open hU hBU
  rw [cthickening_closedBall hc.le zero_le_one] at hcU
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := hBU (mem_closedBall_self zero_le_one)
  -- the differential at the centre made the identity
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ h 0).toLinearMap (hd 0 h0U)
    ).toContinuousLinearEquiv
  have hA : ∀ v, A v = fderiv ℝ h 0 v := fun _ => rfl
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => A.symm (h x - h 0) with hfdef
  have hfs : ContDiffOn ℝ ∞ f U := A.symm.contDiff.comp_contDiffOn (hs.sub contDiffOn_const)
  have hfd : ∀ x ∈ U, HasFDerivAt f ((A.symm : _ →L[ℝ] _).comp (fderiv ℝ h x)) x := fun x hx =>
    A.symm.hasFDerivAt.comp x
      (((hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.sub_const _)
  have hfd' : ∀ x ∈ U, Injective (fderiv ℝ f x) := fun x hx => by
    rw [(hfd x hx).fderiv]
    exact A.symm.injective.comp (hd x hx)
  have hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
    have e : (fderiv ℝ f 0).toLinearMap = LinearMap.id := LinearMap.ext fun v => by
      rw [(hfd 0 h0U).fderiv]
      exact (congrArg A.symm (hA v).symm).trans (A.symm_apply_apply v)
    rw [e, LinearMap.det_id]
    exact one_pos
  -- the shrunk copy extends
  obtain ⟨δ, ⟨G, hG, hGe⟩, hδ0, hδ1⟩ := ((LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hU
    h0U hfs (by simp [hfdef]) hdet (show (0 : ℝ) < c + 1 by linarith)).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨g, K, hK, hg, hgK, -, rfl, hgi, hgd⟩ := hG
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Γ, hΓ⟩ := exists_diffeomorph_of_bijective (hgt 1)
    ⟨hgi 1, surjective_of_eq_id_outside (hgt 1) (hgd 1) hK (hgK 1)⟩ (hgd 1)
  -- the contraction carried along the embedding
  obtain ⟨ρ, hρin, hρout⟩ := exists_radialContraction (n := n) (a := c / 2 + 1) (b := c + 1)
    (by linarith) (by linarith) hδ0 hδ1
  have hfinj : InjOn f U := fun x hx y hy e =>
    hinj hx hy (by simpa [hfdef] using congrArg A e)
  have hopen : IsOpenMap (U.domRestrict f) := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap (hfd' x x.2)
      ).toContinuousLinearEquiv
    have he : HasStrictFDerivAt f (e : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x :=
      ((hfs.contDiffAt (hU.mem_nhds x.2)).hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hmap : map (U.domRestrict f) (𝓝 x) = map f (𝓝 (x : EuclideanSpace ℝ (Fin n))) := by
      rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq x, Filter.map_map]
      rfl
    rw [hmap, he.map_nhds_eq_of_equiv]
    exact le_refl _
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hfinj.toPartialEquiv f U)
    hfs.continuousOn hopen hU
  have he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      e.symm e.target := fun y hy => by
    have hx : e.symm y ∈ U := e.map_target hy
    let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f (e.symm y)).toLinearMap (hfd' _ hx)
      ).toContinuousLinearEquiv
    refine (e.contDiffAt_symm hy (f₀' := L) ?_ (hfs.contDiffAt (hU.mem_nhds hx))
      ).contMDiffAt.contMDiffWithinAt
    exact ((hfs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨τ, hτ, -⟩ := exists_diffeomorph_transplant (e := e) hfs.contMDiffOn he' ρ
    (isCompact_closedBall 0 (c + 1)) hcU hρout
  refine ⟨(Γ.trans τ.symm).trans
    ⟨⟨fun y => A y + h 0, fun y => A.symm (y - h 0), fun y => by simp, fun y => by simp⟩,
      (A.contDiff.add contDiff_const).contMDiff,
      (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff⟩, ?_⟩
  refine eventually_nhdsSet_iff_exists.2 ⟨ball 0 (c / 2 + 1), isOpen_ball,
    closedBall_subset_ball (by linarith), fun x hx => ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hxU : x ∈ U := hcU (mem_closedBall_zero_iff.2 (by linarith))
  have h1 : τ (f x) = g 1 x := by
    rw [hGe x (mem_closedBall_zero_iff.2 (by linarith)),
      ← hρin x (mem_closedBall_zero_iff.2 hx.le)]
    exact hτ x hxU
  show A (τ.symm (Γ x)) + h 0 = h x
  rw [hΓ, ← h1, τ.symm_apply_apply]
  simp [hfdef]

end Canon

end
