/-
The variation of a family of forms read in a moving coordinate.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Variation

/-!
# The variation of forms in a moving coordinate

A family of forms which is `F(τ, z) dz` in a family of coordinates `z` has, along a field with
speed `v` of the coordinate, the variation `(∂_τ F + (F v)') dz`.

## Main results

* `FarTopology.ConformalBlocks.formVariation_apply_eq`: this coefficient.
-/

open Set Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The chain rule behind the variation: `Z` is the moving coordinate read in that of time `t`. -/
theorem deriv_variation_eq {F Z : ℝ × ℂ → ℂ} {t : ℝ} {w : ℂ}
    (hF : DifferentiableAt ℝ F (t, w)) (hZ : ContDiffAt ℝ 2 Z (t, w))
    (hZt : ∀ᶠ x in 𝓝 w, Z (t, x) = x) (hFt : DifferentiableAt ℂ (fun x => F (t, x)) w)
    {v : ℂ → ℂ} (hv : DifferentiableAt ℂ v w) :
    deriv (fun τ => F (τ, Z (τ, w)) * fderiv ℝ Z (τ, w) (0, 1)) t +
        fderiv ℝ (fun x => F (t, x) * (v x - fderiv ℝ Z (t, x) (1, 0))) w 1 =
      fderiv ℝ F (t, w) (1, 0) + deriv (fun x => F (t, x) * v x) w := by
  have hzw : Z (t, w) = w := hZt.self_of_nhds
  have hdZ : DifferentiableAt ℝ (fderiv ℝ Z) (t, w) :=
    (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ Z) (t, w) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ Z) (t, w) (0, 1) (1, 0) :=
    hZ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _
  have hlin : ∀ u, fderiv ℝ F (t, w) (0, u) = deriv (fun x => F (t, x)) w * u := fun u => by
    have h1 : HasFDerivAt (fun x => F (t, x))
        ((fderiv ℝ F (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
      hF.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
    have h2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T u)
      (h1.unique (hFt.hasDerivAt.hasFDerivAt.restrictScalars ℝ))
    simpa [mul_comm] using h2
  have hunit : fderiv ℝ Z (t, w) (0, 1) = 1 := by
    have h1 : HasFDerivAt (fun x => Z (t, x))
        ((fderiv ℝ Z (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
      (hZ.differentiableAt two_ne_zero).hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
    simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T 1)
      (h1.unique ((hasFDerivAt_id w).congr_of_eventuallyEq hZt))
  have hγ : HasDerivAt (fun τ => (τ, Z (τ, w))) ((1 : ℝ), fderiv ℝ Z (t, w) (1, 0)) t :=
    (hasDerivAt_id t).prodMk ((hZ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (f := fun τ => (τ, w)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t w)))
  have h1 : HasDerivAt (fun τ => F (τ, Z (τ, w)))
      (fderiv ℝ F (t, w) (1, fderiv ℝ Z (t, w) (1, 0))) t :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq t hγ (by rw [hzw])
  have h2 : HasDerivAt (fun τ => fderiv ℝ Z (τ, w) (0, 1))
      (fderiv ℝ (fderiv ℝ Z) (t, w) (1, 0) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℂ))).hasFDerivAt.comp_hasDerivAt t
      (hdZ.hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, w))
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t w)))
  have hB : HasFDerivAt (fun x => fderiv ℝ Z (t, x) (1, 0))
      (((fderiv ℝ (fderiv ℝ Z) (t, w)).flip (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w := by
    have h : HasFDerivAt (fun q => fderiv ℝ Z q (1, 0))
        ((fderiv ℝ (fderiv ℝ Z) (t, w)).flip (1, 0)) (t, w) := by
      simpa using hdZ.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) _)
    exact h.comp w (hasFDerivAt_prodMk_right t w)
  have h3 := (hFt.restrictScalars ℝ).hasFDerivAt.fun_mul
    ((hv.restrictScalars ℝ).hasFDerivAt.fun_sub hB)
  have hre : ∀ {f : ℂ → ℂ}, DifferentiableAt ℂ f w → fderiv ℝ f w 1 = deriv f w := fun hf => by
    rw [hf.fderiv_restrictScalars ℝ, hf.hasDerivAt.hasFDerivAt.fderiv]
    simp
  have hsplit : fderiv ℝ F (t, w) (1, fderiv ℝ Z (t, w) (1, 0)) = fderiv ℝ F (t, w) (1, 0) +
      deriv (fun x => F (t, x)) w * fderiv ℝ Z (t, w) (1, 0) := by
    rw [← hlin, ← map_add]
    simp
  rw [(h1.fun_mul h2).deriv, h3.fderiv, deriv_fun_mul hFt hv, hunit, hzw, hsplit]
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hre hFt, hre hv]
  linear_combination F (t, w) * hsymm

variable {T : MarkedSurface} {V : ∀ y : T.surface.carrier, TangentSpace (𝓡 2) y}

/-- **The coefficient of the variation in a moving coordinate.** -/
theorem formVariation_apply_eq {Ω : ℝ → CovectorField T.surface.carrier}
    {z : ℝ → T.surface.carrier → ℂ} {e : OpenPartialHomeomorph T.surface.carrier ℂ}
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hb : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y))
    {t : ℝ} {w : ℂ} (hw : w ∈ e.target)
    (hz : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × T.surface.carrier => z q.1 q.2) (t, e.symm w))
    (hzt : ∀ᶠ y in 𝓝 (e.symm w), z t y = e y) {F : ℝ × ℂ → ℂ}
    (hF : DifferentiableAt ℝ F (t, w)) (hFt : DifferentiableAt ℂ (fun x => F (t, x)) w)
    (hΩ : ∀ᶠ q in 𝓝 (t, e.symm w), ∀ u, Ω q.1 q.2 u =
      F (q.1, z q.1 q.2) * coordinateDifferential (z q.1) q.2 u)
    {v : ℂ → ℂ} (hv : DifferentiableAt ℂ v w)
    (hvz : v =ᶠ[𝓝 w] fun x => PointedCurve.flowSpeed z t V (e.symm x)) :
    formVariation Ω t V (e.symm w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w (1 : ℂ)) =
      fderiv ℝ F (t, w) (1, 0) + deriv (fun x => F (t, x) * v x) w := by
  set y := e.symm w
  have hy : y ∈ e.source := e.map_target hw
  have hey : e y = w := e.right_inv hw
  have hsym := contMDiffOn_symm_of_bijective he hb
  set Z : ℝ × ℂ → ℂ := fun p => z p.1 (e.symm p.2)
  set j : ℝ × ℂ → ℝ × T.surface.carrier := fun p => (p.1, e.symm p.2)
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hsym.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
  have hjc : ∀ {x : ℝ × ℂ}, x.2 ∈ e.target →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j x :=
    fun hx => hj.contMDiffAt ((isOpen_univ.prod e.open_target).mem_nhds ⟨trivial, hx⟩)
  have hjw : ContinuousAt j (t, w) := (hjc hw).continuousAt
  -- near `(t, y)`
  have hz2 : ∀ᶠ q in 𝓝 (t, y), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) 2
      (fun q : ℝ × T.surface.carrier => z q.1 q.2) q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hz.of_le (WithTop.coe_le_coe.2 le_top))
  have hes : ∀ᶠ q in 𝓝 (t, y), q.2 ∈ e.source :=
    continuousAt_snd.eventually (e.open_source.mem_nhds hy)
  obtain ⟨O, hO, hOo, hOy⟩ := eventually_nhds_iff.1 ((hΩ.and hz2).and hes)
  have hZd : ∀ p : ℝ × ℂ, p.2 ∈ e.target → j p ∈ O → ContDiffAt ℝ 2 Z p := fun p hp hpO =>
    contMDiffAt_iff_contDiffAt.1
      ((hO _ hpO).1.2.comp p ((hjc hp).of_le (WithTop.coe_le_coe.2 le_top)))
  have hslice : ∀ (τ : ℝ) (y' : T.surface.carrier), (τ, y') ∈ O → ∀ u,
      coordinateDifferential (z τ) y' u =
        fderiv ℝ Z (τ, e y') (0, coordinateDifferential e y' u) := by
    intro τ y' hq u
    have hy' : y' ∈ e.source := (hO _ hq).2
    have hd := (hZd (τ, e y') (e.map_source hy') (by
      show (τ, e.symm (e y')) ∈ O
      rwa [e.left_inv hy'])).differentiableAt two_ne_zero
    have h1 : HasFDerivAt (fun x => Z (τ, x))
        ((fderiv ℝ Z (τ, e y')).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) (e y') :=
      hd.hasFDerivAt.comp (e y') (hasFDerivAt_prodMk_right τ (e y'))
    rw [coordinateDifferential_eq_fderiv he hy' h1.differentiableAt
      (eventually_of_mem (e.open_source.mem_nhds hy') fun x hx => by
        show z τ x = z τ (e.symm (e x))
        rw [e.left_inv hx]), h1.fderiv]
    rfl
  have hZtx : ∀ᶠ x in 𝓝 w, Z (t, x) = x ∧ x ∈ e.target ∧ (t, e.symm x) ∈ O :=
    (((e.continuousAt_symm hw).eventually hzt).and
      (Filter.Eventually.and (e.open_target.mem_nhds hw)
        ((continuousAt_const.prodMk (e.continuousAt_symm hw)).eventually
          (hOo.mem_nhds hOy)))).mono fun x ⟨h1, h2, h3⟩ => ⟨h1.trans (e.right_inv h2), h2, h3⟩
  have hZ2 : ContDiffAt ℝ 2 Z (t, w) := hZd _ hw hOy
  have hdtime : ∀ x, x ∈ e.target → (t, e.symm x) ∈ O →
      deriv (fun τ => z τ (e.symm x)) t = fderiv ℝ Z (t, x) (1, 0) := fun x hx hxO =>
    ((hZd (t, x) hx hxO).differentiableAt two_ne_zero |>.hasFDerivAt.comp_hasDerivAt t
      (f := fun τ => (τ, x)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  -- the forms at `y`, in time
  set d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := coordinateDifferential e y
  let u₁ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w (1 : ℂ)
  have hu : d u₁ = 1 := (mfderiv_symm_coordinateDifferential he hb hw).1 (1 : ℂ)
  set G : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := fun τ => F (τ, Z (τ, w)) •
    ((fderiv ℝ Z (τ, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).comp d
  let ΩE : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := fun τ => Ω τ y
  have hG : ΩE =ᶠ[𝓝 t] G := by
    filter_upwards [(Continuous.prodMk_left (Y := T.surface.carrier)
      y).continuousAt.preimage_mem_nhds (hOo.mem_nhds hOy)] with τ hτ
    refine ContinuousLinearMap.ext fun u => ?_
    show Ω τ y u = _
    rw [(hO _ hτ).1.1 u, hslice τ y hτ u, hey]
    rfl
  have hγd : DifferentiableAt ℝ (fun τ : ℝ => (τ, w)) t :=
    differentiableAt_id.prodMk (differentiableAt_const w)
  have hA : DifferentiableAt ℝ (fun τ => fderiv ℝ Z (τ, w)) t :=
    ((hZ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp t hγd
  have hGd : DifferentiableAt ℝ G t := by
    refine DifferentiableAt.fun_smul ?_ ((hA.clm_comp (differentiableAt_const _)).clm_comp
      (differentiableAt_const _))
    refine DifferentiableAt.comp (g := F) t ?_ (differentiableAt_id.prodMk
      (DifferentiableAt.comp (g := Z) t (hZ2.differentiableAt two_ne_zero) hγd))
    rwa [show Z (t, w) = w from hZtx.self_of_nhds.1]
  have h1 : deriv ΩE t u₁ =
      deriv (fun τ => F (τ, Z (τ, w)) * fderiv ℝ Z (τ, w) (0, 1)) t := by
    rw [hG.deriv_eq]
    have h := (ContinuousLinearMap.apply ℝ ℂ u₁).hasFDerivAt.comp_hasDerivAt t hGd.hasDerivAt
    refine h.deriv.symm.trans (congrArg (fun f => deriv f t) (funext fun τ => ?_))
    show F (τ, Z (τ, w)) * fderiv ℝ Z (τ, w) (0, d u₁) = _
    rw [hu]
  -- the value on the field
  set H : ℂ → ℂ := fun x => F (t, x) * (v x - fderiv ℝ Z (t, x) (1, 0))
  have hgH : ∀ᶠ y' in 𝓝 y, Ω t y' (V y') = H (e y') := by
    filter_upwards [e.open_source.mem_nhds hy, hzt.eventually_nhds,
      (e.continuousAt hy).eventually (hey.symm ▸ Filter.Eventually.and hvz hZtx)]
      with y' hy' hzy hvy'
    obtain ⟨hvy, -, -, hyO⟩ := hvy'
    rw [e.left_inv hy'] at hyO hvy
    have hzd : coordinateDifferential (z t) y' = coordinateDifferential e y' := by
      unfold coordinateDifferential
      exact Filter.EventuallyEq.mfderiv_eq (f₁ := z t) (f := e) hzy
    have hs : coordinateDifferential e y' (V y') = v (e y') - fderiv ℝ Z (t, e y') (1, 0) := by
      have ht := hdtime (e y') (e.map_source hy') (by rwa [e.left_inv hy'])
      rw [e.left_inv hy'] at ht
      rw [hvy, PointedCurve.flowSpeed, ← ht, ← hzd]
      exact (add_sub_cancel_left _ _).symm
    rw [(hO _ hyO).1.1 (V y'), hzy.self_of_nhds, hzd, hs]
  have hHd : DifferentiableAt ℝ H w := by
    refine (hFt.restrictScalars ℝ).mul ((hv.restrictScalars ℝ).sub ?_)
    exact DifferentiableAt.comp w (g := fun p => fderiv ℝ Z p (1, 0)) (f := fun x => (t, x))
      (((hZ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)) ((differentiableAt_const t).prodMk differentiableAt_id)
  show deriv ΩE t u₁ + coordinateDifferential (fun y' => Ω t y' (V y')) y u₁ = _
  rw [coordinateDifferential_eq_fderiv he hy (hey.symm ▸ hHd) hgH, hey,
    show coordinateDifferential e y (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w (1 : ℂ)) = 1 from hu]
  exact (congrArg (· + _) h1).trans
    (deriv_variation_eq hF hZ2 (hZtx.mono fun x h => h.1) hFt hv)

end FarTopology.ConformalBlocks

end
