/-
The leading form of a form on pairs of points with the singularity of an angular form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamImmersion
import Canon.Lemmas.StatementNotions.SeamAgreement.SolidAngle
import Canon.Lemmas.StatementNotions.SeamAgreement.SymmetricForm

/-!
# The leading form at a point

Let two points of a manifold approach a point `b` along straight lines of a chart.  The angular form
of an embedded manifold, pulled back by two maps that agree at `b`, grows like a power of the
distance, and the coefficient is the solid angle form of the tangent plane; a smooth form does not
grow.

## Main definitions

* `StatementNotions.angleForm e σ`: the solid angle form of the tangent plane at `σ`.

## Main results

* `StatementNotions.tendsto_scaled_pairPullback`: the leading form of a pull-back.
* `StatementNotions.tendsto_scaled_singularity`: that of a form with a given singularity.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open AngularForm BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

variable {n N : ℕ} {P Q : PolarisedManifold n}

/-- A smooth form does not grow at a point. -/
theorem tendsto_scaled_smooth (hn : 0 < n) {γ : P.PairForm n}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) {σ : P.M}
    {z : ℝ → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ) (σ, σ))))
    (hzt : ∀ᶠ ρ in 𝓝[>] 0, z ρ ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ)).target)
    {v : ℝ → Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    {v₀ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀)) :
    Tendsto (fun ρ : ℝ => ρ ^ n *
        Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ) γ (z ρ) (v ρ))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := ((hγ (σ, σ)).continuousOn _ (mem_extChartAt_target (σ, σ))).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hz, hzt⟩)
  have h2 := (((continuous_pow n).tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul (h1.eval hv)
  rwa [zero_pow hn.ne', zero_mul] at h2

/-- **The leading form** at `σ` of the angular form of a manifold immersed by `e`: the solid angle
form of the tangent plane, for two points that approach `σ` with difference `d`. -/
def angleForm (e : P.M → EuclideanSpace ℝ (Fin N)) (σ : P.M) (d : EuclideanSpace ℝ (Fin (n + 1)))
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  chartSign P σ * (solidAngle (differentialAt e σ) d *
    detForm (AngularForm.stdBasis (n + 1)) (Fin.cons d ξ))

variable (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- **The leading form** of the angular form. -/
theorem tendsto_scaled_symmetricAngularForm (hn : 0 < n) (ho : A.orientation = P.orientation)
    (hs : ∀ x, A.s x = 0) (hr : ∀ x y, ‖x‖ = ‖y‖ → A.g x = A.g y) {σ : P.M}
    (hσ : (𝓡∂ (n + 1)).IsInteriorPoint σ)
    {z : ℝ → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ) (σ, σ))))
    (hzt : ∀ᶠ ρ in 𝓝[>] 0, z ρ ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ)).target)
    {d : EuclideanSpace ℝ (Fin (n + 1))} (hd : d ≠ 0)
    (hzd : Tendsto (fun ρ : ℝ => ρ⁻¹ • ((z ρ).1 - (z ρ).2)) (𝓝[>] 0) (𝓝 d))
    {v : ℝ → Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    {v₀ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀)) :
    Tendsto (fun ρ : ℝ => ρ ^ n * Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ)
        (symmetricAngularForm A.e) (z ρ) (v ρ))
      (𝓝[>] 0) (𝓝 (angleForm A.e σ d fun i => (v₀ i).1 - (v₀ i).2)) := by
  obtain ⟨γ, hγ, he⟩ := exists_symmetricAngularForm_eq A ho hs hr
  have hsign : A.chartSign σ = chartSign P σ := by
    rw [AngularForm.Data.chartSign, ho]
    rfl
  have h := tendsto_scaled_meanPullback A hσ (hs σ) hr (eventually_mem_nhdsWithin (a := (0 : ℝ)))
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ((continuous_fst.tendsto _).comp hz)
    ((continuous_snd.tendsto _).comp hz) hd hzd hv
  rw [polar_zero_eq A hs hr hd, hsign] at h
  have h1 := h.add (tendsto_scaled_smooth hn hγ hz hzt hv)
  rw [add_zero] at h1
  refine h1.congr fun ρ => ?_
  rw [he]
  exact (mul_add _ _ _).symm

/-- **The leading form of a pull-back** by two maps that agree at a point `b`, in the chart at
`b`. -/
theorem tendsto_scaled_pairPullback (hn : 0 < n) (ho : A.orientation = P.orientation)
    (hs : ∀ x, A.s x = 0) (hr : ∀ x y, ‖x‖ = ‖y‖ → A.g x = A.g y) {g h : Q.M → P.M} {b : Q.M}
    (hg : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) 1 g b)
    (hh : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) 1 h b) {σ : P.M} (hgb : g b = σ) (hhb : h b = σ)
    (hσ : (𝓡∂ (n + 1)).IsInteriorPoint σ)
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (b, b) (b, b) + ρ • p ∈
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (b, b)).target)
    {L M : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hL : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g b = L)
    (hM : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) h b = M)
    (hd : L p.1 ≠ M p.2)
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Tendsto (fun ρ : ℝ => ρ ^ n * Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (b, b)
        (pairPullback g h (symmetricAngularForm A.e))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (b, b) (b, b) + ρ • p) v)
      (𝓝[>] 0) (𝓝 (angleForm A.e σ (L p.1 - M p.2) fun i => L (v i).1 - M (v i).2)) := by
  set I := 𝓡∂ (n + 1)
  set II := I.prod I
  set φ := extChartAt II (b, b)
  set χ := extChartAt II (σ, σ)
  set F : Q.M × Q.M → P.M × P.M := Prod.map g h with hF
  set Ψ := χ ∘ F ∘ φ.symm with hΨ
  set z₀ := φ (b, b) with hz₀
  have hFb : F (b, b) = (σ, σ) := Prod.ext hgb hhb
  have hFs : ContMDiffAt II II 1 F (b, b) := hg.prodMap hh
  have hΨs : ContDiffWithinAt ℝ 1 Ψ (range II) z₀ := by
    have h1 := (contMDiffAt_iff.1 hFs).2
    rwa [hFb] at h1
  have hFm : MDifferentiableAt II II F (b, b) := hFs.mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) := mfderiv II II F (b, b)
  have hD : HasFDerivWithinAt Ψ D (range II) z₀ := by
    have h1 : HasFDerivWithinAt (extChartAt II (F (b, b)) ∘ F ∘ φ.symm) D (range II) z₀ :=
      hFm.hasMFDerivAt.2
    rwa [hFb] at h1
  have hDv : ∀ u, D u = (L u.1, M u.2) := fun u => by
    subst hL hM
    exact DFunLike.congr_fun (mfderiv_prodMap (p := (b, b)) (hg.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))) u
  have hz₀r : z₀ ∈ range II := mem_range_self _
  have h0 : Tendsto (fun ρ : ℝ => ρ • p) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun ρ : ℝ => ρ • p := by fun_prop
    simpa using (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hl : Tendsto (fun ρ : ℝ => z₀ + ρ • p) (𝓝[>] 0) (𝓝[range II] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.const_add z₀,
      hp.mono fun ρ h => extChartAt_target_subset_range _ h⟩
  have hΨ₀ : Ψ z₀ = χ (σ, σ) := by
    simp only [hΨ, hz₀, Function.comp_apply, extChartAt_to_inv, φ, hFb]
  have hz : Tendsto (fun ρ : ℝ => Ψ (z₀ + ρ • p)) (𝓝[>] 0) (𝓝 (χ (σ, σ))) :=
    hΨ₀ ▸ hΨs.continuousWithinAt.tendsto.comp hl
  have hsrc : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), F (φ.symm (z₀ + ρ • p)) ∈ χ.source ∧
      MDifferentiableAt II II F (φ.symm (z₀ + ρ • p)) := by
    have h1 : Tendsto (fun ρ : ℝ => φ.symm (z₀ + ρ • p)) (𝓝[>] 0) (𝓝 (b, b)) := by
      have h2 := (continuousAt_extChartAt_symm (I := II) (b, b)).tendsto.comp
        (hl.mono_right nhdsWithin_le_nhds)
      rwa [extChartAt_to_inv] at h2
    exact (h1.eventually (hFs.continuousAt.eventually
      (hFb ▸ extChartAt_source_mem_nhds (I := II) (σ, σ)))).and
        (h1.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hFs).mono fun q hq =>
          hq.mdifferentiableAt (by simp)))
  have hslope : Tendsto (fun ρ : ℝ => ρ⁻¹ • ((Ψ (z₀ + ρ • p)).1 - (Ψ (z₀ + ρ • p)).2)) (𝓝[>] 0)
      (𝓝 (L p.1 - M p.2)) := by
    have h2 : Tendsto (fun ρ : ℝ => ρ⁻¹ • ρ • p) (𝓝[>] 0) (𝓝 p) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        rw [inv_smul_smul₀ (ne_of_gt hρ)])
    have h1 := hD.lim h0 (hl.eventually eventually_mem_nhdsWithin) h2
    rw [hDv, hΨ₀] at h1
    refine (((continuous_fst.tendsto _).comp h1).sub ((continuous_snd.tendsto _).comp h1)).congr
      fun ρ => ?_
    show ρ⁻¹ • ((Ψ (z₀ + ρ • p)).1 - (χ (σ, σ)).1) - ρ⁻¹ • ((Ψ (z₀ + ρ • p)).2 - (χ (σ, σ)).2) = _
    rw [← smul_sub]
    refine congrArg _ ?_
    rw [show (χ (σ, σ)).1 = (χ (σ, σ)).2 from rfl]
    abel
  have hfd : Tendsto (fun ρ : ℝ => fderivWithin ℝ Ψ (range II) (z₀ + ρ • p)) (𝓝[>] 0) (𝓝 D) := by
    have h1 := (hΨs.fderivWithin_right (m := 0) II.uniqueDiffOn (by simp)
      hz₀r).continuousWithinAt.tendsto.comp hl
    rwa [hD.fderivWithin (II.uniqueDiffOn _ hz₀r)] at h1
  have h := tendsto_scaled_symmetricAngularForm A hn ho hs hr hσ hz
    (hsrc.mono fun ρ hρ => χ.map_source hρ.1) (sub_ne_zero.2 hd) hslope
    (tendsto_pi_nhds.2 fun i => (hfd.eval_const (v i)) :
      Tendsto (fun ρ i => fderivWithin ℝ Ψ (range II) (z₀ + ρ • p) (v i)) _ (𝓝 fun i => D (v i)))
  simp only [hDv] at h
  refine h.congr' ?_
  filter_upwards [hp, hsrc] with ρ h1 h2
  exact congrArg (ρ ^ n * ·) (DFunLike.congr_fun
    (formInChartB_pullback_apply_eq h1 h2.1 h2.2 (symmetricAngularForm A.e)) v).symm

/-- A ray into the half-space stays in the chart for a short time. -/
theorem eventually_add_smul_mem_target (b : Q.M) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : 0 ≤ x 0) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), extChartAt (𝓡∂ (n + 1)) b b + ρ • x ∈
      (extChartAt (𝓡∂ (n + 1)) b).target := by
  have h1 : Tendsto (fun ρ : ℝ => extChartAt (𝓡∂ (n + 1)) b b + ρ • x) (𝓝[>] 0)
      (𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) b b)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun ρ : ℝ => extChartAt (𝓡∂ (n + 1)) b b + ρ • x := by fun_prop
      simpa using (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact add_nonneg (Manifold.zero_le_extChartAt_apply_zero (m := n + 1) b b)
        (mul_nonneg (le_of_lt hρ) hx)
  exact h1.eventually (extChartAt_target_mem_nhdsWithin b)

/-- An immersion with a radial bump gives an angular form. -/
theorem exists_angularData {e : P.M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hde : ∀ x, Function.Injective (differentialAt e x)) :
    ∃ A : AngularForm.Data (𝓡∂ (n + 1)) P.M N, A.e = e ∧ A.orientation = P.orientation ∧
      (∀ x, A.s x = 0) ∧ ∀ x y, ‖x‖ = ‖y‖ → A.g x = A.g y := by
  obtain ⟨g, ε, hg, hgs, hgi, hgr⟩ := exists_radialBump N
  exact ⟨⟨e, fun _ => 0, he, contMDiff_const, hde, P.orientation, g, hg, ε, hgs, hgi⟩, rfl, rfl,
    fun _ => rfl, hgr⟩

/-- **The leading form of a form with a given singularity**: that of two pull-backs of the angular
form. -/
theorem tendsto_scaled_singularity (hn : 0 < n) {e : P.M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hde : ∀ x, Function.Injective (differentialAt e x)) {f g h : Q.M → P.M} {b : Q.M}
    (hf : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) 1 f b)
    (hg : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) 1 g b)
    (hh : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) 1 h b) {σ : P.M} (hfb : f b = σ) (hgb : g b = σ)
    (hhb : h b = σ) (hσ : (𝓡∂ (n + 1)).IsInteriorPoint σ)
    {D L M : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hD : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f b = D)
    (hL : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g b = L)
    (hM : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) h b = M) {κ : ℝ} {η γ : Q.PairForm n}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hη : ∀ᶠ q in 𝓝 (b, b), q.1 ≠ q.2 → η q = (pairPullback f f (symmetricAngularForm e) +
      κ • pairPullback g h (symmetricAngularForm e)) q + γ q)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) (hxy : D x ≠ D y)
    (hxy' : L x ≠ M y)
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Tendsto (fun ρ : ℝ => ρ ^ n * Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (b, b) η
        (extChartAt (𝓡∂ (n + 1)) b b + ρ • x, extChartAt (𝓡∂ (n + 1)) b b + ρ • y) v)
      (𝓝[>] 0) (𝓝 (angleForm e σ (D x - D y) (fun i => D (v i).1 - D (v i).2) +
        κ * angleForm e σ (L x - M y) fun i => L (v i).1 - M (v i).2)) := by
  obtain ⟨A, rfl, ho, hs, hr⟩ := exists_angularData he hde
  set I := 𝓡∂ (n + 1)
  set II := I.prod I
  set φ := extChartAt II (b, b) with hφ
  have hpt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), φ (b, b) + ρ • (x, y) ∈ φ.target := by
    filter_upwards [eventually_add_smul_mem_target b hx, eventually_add_smul_mem_target b hy]
      with ρ h1 h2
    rw [hφ, extChartAt_prod]
    exact ⟨h1, h2⟩
  have h0 : Tendsto (fun ρ : ℝ => φ (b, b) + ρ • (x, y)) (𝓝[>] 0) (𝓝 (φ (b, b))) := by
    have h1 : Continuous fun ρ : ℝ => φ (b, b) + ρ • (x, y) := by fun_prop
    simpa using (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h1 := tendsto_scaled_pairPullback A hn ho hs hr hf hf hfb hfb hσ hpt hD hD hxy v
  have h2 := tendsto_scaled_pairPullback A hn ho hs hr hg hh hgb hhb hσ hpt hL hM hxy' v
  have h3 := tendsto_scaled_smooth hn hγ h0 hpt (tendsto_const_nhds (x := v))
  have h4 := (h1.add (h2.const_mul κ)).add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  have h5 : Tendsto (fun ρ : ℝ => φ.symm (φ (b, b) + ρ • (x, y))) (𝓝[>] 0) (𝓝 (b, b)) := by
    have h := (continuousAt_extChartAt_symm (I := II) (b, b)).tendsto.comp h0
    rwa [extChartAt_to_inv] at h
  filter_upwards [hpt, h5.eventually hη, self_mem_nhdsWithin] with ρ hρ hηρ hρ0
  have hne : (φ.symm (φ (b, b) + ρ • (x, y))).1 ≠ (φ.symm (φ (b, b) + ρ • (x, y))).2 := fun h => by
    rw [hφ, extChartAt_prod] at h hρ
    have h7 := (extChartAt I b).symm.injOn hρ.1 hρ.2 h
    exact hxy (congrArg D (smul_right_injective _ (ne_of_gt hρ0) (add_left_cancel h7)))
  have h6 : Manifold.formInChartB II (b, b) η (φ (b, b) + ρ • (x, y)) =
      Manifold.formInChartB II (b, b) (pairPullback f f (symmetricAngularForm A.e))
        (φ (b, b) + ρ • (x, y)) + κ • Manifold.formInChartB II (b, b)
          (pairPullback g h (symmetricAngularForm A.e)) (φ (b, b) + ρ • (x, y)) +
        Manifold.formInChartB II (b, b) γ (φ (b, b) + ρ • (x, y)) := by
    rw [Manifold.formInChartB, hηρ hne]
    rfl
  have h7 : Manifold.formInChartB II (b, b) η (φ (b, b) + ρ • (x, y)) v = _ :=
    DFunLike.congr_fun h6 v
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h7
  refine Eq.trans ?_ (congrArg (ρ ^ n * ·) h7).symm
  ring

end StatementNotions
