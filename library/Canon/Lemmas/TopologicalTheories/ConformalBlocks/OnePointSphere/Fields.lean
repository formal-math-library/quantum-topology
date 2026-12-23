/-
The motions of the sphere with one point whose coordinate is dilated.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.VectorField

/-!
# Vector fields on the sphere with one pole allowed

A vector field on the sphere holomorphic off the origin is `g d/ds` with `g s = -s² h (1 / s)`
for an entire `h`, so its series at the origin has no term of degree above two.  Hence the same
holds for every motion of the sphere with one point whose coordinate is dilated.

## Main results

* `FarTopology.ConformalBlocks.OnePointSphere.coeff_eq_zero_of_entire_at_infinity`.
* `FarTopology.ConformalBlocks.OnePointSphere.coeff_motion_eq_zero`.
-/

open Set Filter Metric BordismB FarTopology.RoundSphere HahnSeries
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.OnePointSphere

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace

/-- The expansion at `0` of `-s² h (1 / s)` for an entire `h` has no term of degree above two. -/
theorem coeff_eq_zero_of_entire_at_infinity {c : LaurentSeries ℂ} {g h : ℂ → ℂ}
    (hc : c.IsExpansionAtZero g) (hh : Differentiable ℂ h)
    (hgh : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = -(s ^ 2) * h s⁻¹) {k : ℤ} (hk : 2 < k) : c.coeff k = 0 := by
  classical
  obtain ⟨lo, hlo⟩ := LaurentSeries.exists_mem_orderFrom c
  set I := Finset.Icc lo (2 : ℤ)
  set T : LaurentSeries ℂ := ∑ j ∈ I, single j (c.coeff j)
  set P : ℂ → ℂ := fun s => ∑ j ∈ I, c.coeff j * s ^ j
  have hT : T.IsExpansionAtZero P := by
    refine Eventually.of_forall fun s => ?_
    have hsum : ∀ j ∈ I, HasSum (fun n : ℤ => (single j (c.coeff j)).coeff n * s ^ n)
        (c.coeff j * s ^ j) := fun j _ => by
      convert hasSum_single (f := fun n : ℤ => (single j (c.coeff j)).coeff n * s ^ n) j ?_ using 1
      · simp
      · exact fun n hn => by rw [coeff_single_of_ne hn, zero_mul]
    simpa [T, P, HahnSeries.coeff_sum, Finset.sum_mul] using hasSum_sum hsum
  have hTcoeff : ∀ n : ℤ, T.coeff n = if n ∈ I then c.coeff n else 0 := fun n => by
    simp only [T, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    convert Finset.sum_ite_eq I n fun j => c.coeff j

  have hdiff : (c - T).IsExpansionAtZero (g - P) := by
    filter_upwards [hc, hT] with s hs hs'
    simpa [sub_mul] using hs.sub hs'
  have hord : ∀ n < (3 : ℤ), (c - T).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sub, hTcoeff]
    by_cases h' : n ∈ I
    · simp [h']
    · rw [if_neg h', sub_zero]
      exact hlo n (by simp [I] at h'; omega)
  obtain ⟨A, hA, hAF, -⟩ := hdiff.exists_eq_zpow_mul hord
  set H : ℂ → ℂ := fun w => h w + ∑ j ∈ I, c.coeff j * w ^ (2 - j).toNat
  have hH : Differentiable ℂ H :=
    hh.add (Differentiable.fun_sum fun j _ => (differentiable_id.pow _).const_mul _)
  have hrel : ∀ s : ℂ, s ≠ 0 → P s = s ^ 2 * ∑ j ∈ I, c.coeff j * s⁻¹ ^ (2 - j).toNat :=
    fun s hs => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : ((2 - j).toNat : ℤ) = 2 - j := Int.toNat_of_nonneg (by simp [I] at hj; omega)
      have e : s ^ j = s ^ (2 : ℤ) * (s ^ ((2 - j).toNat : ℤ))⁻¹ := by
        rw [hj2, ← zpow_neg, ← zpow_add₀ hs]
        congr 1
        ring
      rw [e, zpow_natCast, inv_pow, show s ^ (2 : ℤ) = s ^ 2 from zpow_natCast s 2]
      ring
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), H s⁻¹ = -(s * A s) := by
    filter_upwards [hgh, hAF, self_mem_nhdsWithin] with s h₁ h₂ hs
    have hs' : s ≠ 0 := hs
    simp only [Pi.sub_apply, h₁, hrel s hs'] at h₂
    have h2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs'
    refine mul_left_cancel₀ h2 ?_
    rw [show s ^ (3 : ℤ) = s ^ 3 from zpow_natCast s 3] at h₂
    simp only [H]
    linear_combination -h₂
  have hlim : Tendsto H (cocompact ℂ) (𝓝 0) := by
    have hi : Tendsto (fun u : ℂ => u⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨Filter.tendsto_inv₀_cobounded.mono_left Metric.cobounded_eq_cocompact.ge, ?_⟩
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with u hu
      exact inv_ne_zero hu
    have h0 : Tendsto (fun s => -(s * A s)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have := ((continuous_id.tendsto (0 : ℂ)).mul hA.continuousAt.tendsto).neg
      simpa using this.mono_left nhdsWithin_le_nhds
    refine (h0.comp hi).congr' ?_
    filter_upwards [hi.eventually hev] with u hu
    simpa using hu.symm
  have hzero : ∀ w, H w = 0 := fun w => congrFun (hH.eq_const_of_tendsto_cocompact hlim) w
  have hgP : g =ᶠ[𝓝[≠] (0 : ℂ)] P := by
    filter_upwards [hgh, self_mem_nhdsWithin] with s h₁ hs
    rw [h₁, hrel s hs]
    have := hzero s⁻¹
    simp only [H] at this
    linear_combination (-(s ^ 2)) * this
  have hcT : c = T := hc.eq_series (hT.of_eventuallyEq hgP.symm)
  rw [hcT, hTcoeff, if_neg]
  simp [I]
  omega

/-- The pole lies outside the coordinate at the other pole. -/
theorem pole_notMem_source : pole ∉ (poleChart neg).source := fun h => h (by
  simp [pole, poleInverse, polePoint, neg, pos])

/-- **Motions of the dilated sphere with one point** have series without terms of degree above
two. -/
theorem coeff_motion_eq_zero (a : PointIndex surface 0 → ℝ) {t : ℝ}
    {V : ∀ y : surface.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ : PointIndex surface 0 → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion (curve.dilation a) t V ℓ) (i : PointIndex surface 0) {k : ℤ}
    (hk : 2 < k) : (ℓ i).coeff k = 0 := by
  set lam : ℂ := PointedCurve.dilationFactor (a i) t
  have hl : lam ≠ 0 := PointedCurve.dilationFactor_ne_zero _ _
  let e : OpenPartialHomeomorph surface.surface.carrier ℂ := scaledChart pos hl
  let e' : OpenPartialHomeomorph surface.surface.carrier ℂ := scaledChart neg (inv_ne_zero hl)
  have hsm : ∀ (σ : Sign) (b : ℂ) (hb : b ≠ 0),
      ContMDiff (M' := surface.surface.carrier) 𝓘(ℝ, ℂ) (𝓡 2) ∞ (scaledChart σ hb).symm :=
    fun σ b hb => (contMDiff_poleInverse σ).comp
      (contDiff_const.mul contDiff_id).contMDiff
  have hsm' : ∀ (σ : Sign) (b : ℂ) (hb : b ≠ 0), ContMDiffOn (M := surface.surface.carrier) (𝓡 2)
      𝓘(ℝ, ℂ) ∞ (scaledChart σ hb) (scaledChart σ hb).source :=
    fun σ b hb => (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
      (contMDiffOn_poleChart σ)
  let g : ℂ → ℂ := fun s => (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e (e.symm s) (V (e.symm s)) : ℂ)
  let h : ℂ → ℂ := fun s => (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e' (e'.symm s) (V (e'.symm s)) : ℂ)
  have hh : Differentiable ℂ h := fun w => by
    refine PointedCurve.differentiableAt_mfderiv_of_isMotion_const (c := curve) (t := t) hV.1
      (scaledChart_mem_maximalAtlas neg _) (hsm neg _ _).contMDiffOn (hsm' neg _ _) trivial ?_
    rintro ⟨j, hj⟩
    exact pole_notMem_source ((show pole = e'.symm w from hj) ▸ (e'.map_target trivial :))
  have hgh : ∀ s : ℂ, s ≠ 0 → g s = -(s ^ 2) * h s⁻¹ := fun s hs => by
    set y := e.symm s
    have hy : poleInverse pos (lam⁻¹ * s) = y := rfl
    have hys : y ∈ (poleChart neg).source := by
      rw [← hy]
      exact (mem_change_source (mul_ne_zero (inv_ne_zero hl) hs)).2
    have hyp : y ∈ (poleChart pos).source := (poleChart pos).map_target trivial
    have hey : e y = s := e.right_inv trivial
    have hev : (e' : surface.surface.carrier → ℂ) =ᶠ[𝓝 y] fun q => (e q)⁻¹ := by
      filter_upwards [(poleChart neg).open_source.mem_nhds hys,
        (poleChart pos).open_source.mem_nhds hyp] with q hq hq'
      show lam⁻¹ * poleCoordinate neg q.1 = (lam * poleCoordinate pos q.1)⁻¹
      rw [mul_inv, eq_inv_of_mul_eq_one_right (poleCoordinate_mul q hq' hq)]
    have he'y : e' y = s⁻¹ := by exact hev.self_of_nhds.trans (congrArg (·⁻¹) hey)
    have hinv : e'.symm s⁻¹ = y := by rw [← he'y]; exact e'.left_inv hys
    have hd : HasDerivAt (fun u : ℂ => u⁻¹) (-(s ^ 2)⁻¹) (e y) := by
      rw [hey]
      exact hasDerivAt_inv hs
    have key : ∀ v : TangentSpace (𝓡 2) y,
        (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e' y v) =
          -(s ^ 2)⁻¹ * (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e y v) := fun v => by
      rw [hev.mfderiv_eq]
      exact DFunLike.congr_fun ((hd.complexToReal_fderiv.hasMFDerivAt).comp _
        (((hsm' pos _ hl).contMDiffAt (e.open_source.mem_nhds hyp)).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv v
    have hhs : h s⁻¹ = -(s ^ 2)⁻¹ * g s := by
      show (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e' (e'.symm s⁻¹) (V (e'.symm s⁻¹))) = _
      rw [hinv]
      exact key (V y)
    rw [hhs]
    field_simp
  have hF : LaurentSeries.IsExpansionAtZero (ℓ i) fun s => (a i : ℂ) * s + g s := by
    refine (hV.2 i).of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have hr : lam * poleCoordinate pos (e.symm s).1 = s := e.right_inv trivial
    have hd : HasDerivAt (fun τ : ℝ => PointedCurve.dilationFactor (a i) τ)
        ((a i : ℂ) * lam) t := by
      refine (((hasDerivAt_id t).const_mul (a i)).exp).ofReal_comp.congr_deriv ?_
      simp [lam, PointedCurve.dilationFactor, mul_comm]
    show (deriv (fun τ : ℝ => PointedCurve.dilationFactor (a i) τ *
        poleCoordinate pos (e.symm s).1) t) + g s = _
    rw [(hd.mul_const _).deriv, mul_assoc, hr]
  refine coeff_eq_zero_of_entire_at_infinity hF (h := fun w => h w - (a i : ℂ) * w)
    (hh.sub (differentiable_id.const_mul _)) ?_ hk
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  rw [hgh s hs]
  field_simp
  ring

end FarTopology.ConformalBlocks.OnePointSphere

end
