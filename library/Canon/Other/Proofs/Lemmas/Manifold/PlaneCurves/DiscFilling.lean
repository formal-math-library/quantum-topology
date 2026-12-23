import Canon.Other.Proofs.Lemmas.Analysis.CircleCollar
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Filling in a collar by a disc

An orientation preserving collar whose outer end leaves every compact subset of the plane is the
outer part of a parametrisation of the whole plane by an open disc. Equivalently, a proper
injective local diffeomorphism of the exterior of a disc agrees near infinity with a
diffeomorphism of the plane.

## Main results

* `Canon.exists_collar_filling`: the parametrisation of the plane that extends the collar.
* `Canon.exists_diffeomorph_eqOn_exterior`: the form at infinity.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Topology ContDiff Manifold

namespace Canon

/-- The points whose modulus runs through an interval form a preconnected set. -/
theorem isPreconnected_setOf_norm_mem {J : Set ℝ} (hJ : IsPreconnected J)
    (hJ0 : ∀ r ∈ J, 0 ≤ r) : IsPreconnected {z : ℂ | ‖z‖ ∈ J} := by
  have h : {z : ℂ | ‖z‖ ∈ J} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (J ×ˢ univ) := by
    ext z
    constructor
    · exact fun hz => ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      simpa [norm_exp_ofReal_mul_I, abs_of_nonneg (hJ0 r hr)] using hr
  rw [h]
  exact (hJ.prod isPreconnected_univ).image _ (by fun_prop)

/-- A preconnected set off the unit circle with a point outside the disc lies outside it. -/
theorem one_lt_norm_of_mem {S : Set ℂ} (hS : IsPreconnected S) (h1 : ∀ w ∈ S, ‖w‖ ≠ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ S) (h : 1 < ‖w₀‖) {w : ℂ} (hw : w ∈ S) : 1 < ‖w‖ := by
  by_contra hle
  obtain ⟨u, hu, hu1⟩ := (hS.image _ continuous_norm.continuousOn).Icc_subset
    (mem_image_of_mem _ hw) (mem_image_of_mem _ hw₀) ⟨not_lt.1 hle, h.le⟩
  exact h1 u hu hu1

/-- A preconnected set off the unit circle with a point inside the disc lies inside it. -/
theorem norm_lt_one_of_mem {S : Set ℂ} (hS : IsPreconnected S) (h1 : ∀ w ∈ S, ‖w‖ ≠ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ S) (h : ‖w₀‖ < 1) {w : ℂ} (hw : w ∈ S) : ‖w‖ < 1 := by
  by_contra hle
  obtain ⟨u, hu, hu1⟩ := (hS.image _ continuous_norm.continuousOn).Icc_subset
    (mem_image_of_mem _ hw₀) (mem_image_of_mem _ hw) ⟨h.le, not_lt.1 hle⟩
  exact h1 u hu hu1

/-- The determinant of a composite of real linear maps of the plane. -/
theorem det_clm_comp (L M : ℂ →L[ℝ] ℂ) : (L.comp M).det = L.det * M.det := by
  simp [ContinuousLinearMap.det, LinearMap.det_comp]

/-- Scaling the plane by `c` multiplies areas by `c ^ 2`. -/
theorem det_smul_id (c : ℝ) : (c • ContinuousLinearMap.id ℝ ℂ).det = c ^ 2 := by
  simp [det_clm_complex, pow_two]

/-- A map fixing the unit circle which carries the radial direction outwards has non-negative
Jacobian: with `z * I` fixed, the determinant is the radial component of the image of `z`. -/
theorem det_eq_of_fix_tangent {L : ℂ →L[ℝ] ℂ} {z : ℂ} (hz : ‖z‖ = 1) (hL : L (z * I) = z * I) :
    L.det = z.re * (L z).re + z.im * (L z).im := by
  have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this
    linarith
  have e1 : (1 : ℂ) = z.re • z - z.im • (z * I) := by
    apply Complex.ext <;> simp <;> linarith
  have e2 : I = z.im • z + z.re • (z * I) := by
    apply Complex.ext <;> simp <;> linarith
  have a1 : L 1 = z.re • L z - z.im • (z * I) := by
    conv_lhs => rw [e1]
    rw [map_sub, map_smul, map_smul, hL]
  have a2 : L I = z.im • L z + z.re • (z * I) := by
    conv_lhs => rw [e2]
    rw [map_add, map_smul, map_smul, hL]
  rw [det_clm_complex, a1, a2]
  simp
  linear_combination (z.re * (L z).re + z.im * (L z).im) * h2

variable {γ : ℂ → ℂ} {a ρ b : ℝ}

/-- An orientation preserving injective local diffeomorphism of an annulus, whose outer end leaves
every compact set and one of whose circles is carried from the round one by a diffeomorphism of
the plane, agrees outside that circle with a diffeomorphism of the open disc onto the plane. -/
theorem exists_filling_of_circle (ha : 0 ≤ a) (haρ : a < ρ) (hρb : ρ < b)
    (hγ : ContDiffOn ℝ ∞ γ {z | a < ‖z‖ ∧ ‖z‖ < b}) (hinj : InjOn γ {z | a < ‖z‖ ∧ ‖z‖ < b})
    (hdet : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → 0 < (fderiv ℝ γ z).det)
    (hend : ∀ K : Set ℂ, IsCompact K → ∃ r < b, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < b → γ z ∉ K)
    (T : ℂ ≃ₘ[ℝ] ℂ) (hT : ∀ u : ℂ, ‖u‖ = 1 → T u = γ (ρ • u)) :
    ∃ Φ Ψ : ℂ → ℂ, ContDiffOn ℝ ∞ Φ (ball 0 b) ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ z ∈ ball (0 : ℂ) b, Ψ (Φ z) = z) ∧ (∀ w, Ψ w ∈ ball (0 : ℂ) b ∧ Φ (Ψ w) = w) ∧
      (∀ z ∈ ball (0 : ℂ) b, 0 < (fderiv ℝ Φ z).det) ∧
      ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ < b → Φ z = γ z := by
  have hρ : 0 < ρ := ha.trans_lt haρ
  set A := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} with hAdef
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hnorm : ∀ w : ℂ, ‖ρ • w‖ = ρ * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hTd : ∀ w, HasFDerivAt T (fderiv ℝ T w) w := fun w =>
    (T.contMDiff.contDiff.differentiable (by simp) w).hasFDerivAt
  have hSd : ∀ w, HasFDerivAt T.symm (fderiv ℝ T.symm w) w := fun w =>
    (T.symm.contMDiff.contDiff.differentiable (by simp) w).hasFDerivAt
  have hTS : ∀ w, (fderiv ℝ T w).det * (fderiv ℝ T.symm (T w)).det = 1 := fun w => by
    have h := ((hSd (T w)).comp w (hTd w)).congr_of_eventuallyEq
      (f₁ := id) (.of_forall fun x => (T.symm_apply_apply x).symm)
    rw [mul_comm, ← det_clm_comp, h.unique (hasFDerivAt_id w)]
    simp [ContinuousLinearMap.det]
  -- the collar read through the diffeomorphism
  set U := {w : ℂ | ρ • w ∈ A}
  have hUo : IsOpen U := hAo.preimage (continuous_const_smul ρ)
  have hUmem : ∀ w : ℂ, ‖w‖ = 1 → w ∈ U := fun w hw => by
    show a < ‖ρ • w‖ ∧ ‖ρ • w‖ < b
    rw [hnorm, hw, mul_one]
    exact ⟨haρ, hρb⟩
  set g : ℂ → ℂ := fun w => T.symm (γ (ρ • w)) with hgdef
  have hgs : ContDiffOn ℝ ∞ g U :=
    T.symm.contMDiff.contDiff.comp_contDiffOn (hγ.comp (contDiff_const_smul ρ).contDiffOn
      fun w hw => hw)
  have hgfix : ∀ w : ℂ, ‖w‖ = 1 → g w = w := fun w hw => by
    show T.symm (γ (ρ • w)) = w
    rw [← hT w hw, T.symm_apply_apply]
  have hginj : InjOn g U := fun v hv w hw h =>
    smul_right_injective ℂ hρ.ne' (hinj hv hw (T.symm.injective h))
  have hgd : ∀ w ∈ U, (fderiv ℝ g w).det =
      (fderiv ℝ T.symm (γ (ρ • w))).det * (fderiv ℝ γ (ρ • w)).det * ρ ^ 2 := fun w hw => by
    have h : HasFDerivAt g _ w := (hSd (γ (ρ • w))).comp w
      ((((hγ.contDiffAt (hAo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt).comp w
        ((hasFDerivAt_id w).const_smul ρ))
    rw [h.fderiv, det_clm_comp, det_clm_comp, det_smul_id, mul_assoc]
  -- the outer part of the collar lies outside
  set E := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < b / ρ}
  have hEU : E ⊆ U := fun w hw => by
    show a < ‖ρ • w‖ ∧ ‖ρ • w‖ < b
    rw [hnorm]
    exact ⟨haρ.trans (lt_mul_of_one_lt_right hρ hw.1), by
      rw [← mul_div_cancel₀ b hρ.ne']; exact mul_lt_mul_of_pos_left hw.2 hρ⟩
  have hgE : IsPreconnected (g '' E) :=
    (isPreconnected_setOf_norm_mem (J := Ioo 1 (b / ρ)) isPreconnected_Ioo
      fun r hr => zero_le_one.trans hr.1.le).image g (hgs.continuousOn.mono hEU)
  have hout1 : IsPreconnected {w : ℂ | 1 < ‖w‖} :=
    isPreconnected_setOf_norm_mem (J := Ioi 1) isPreconnected_Ioi fun r hr =>
      zero_le_one.trans (le_of_lt hr)
  have hbρ : 1 < b / ρ := by rwa [one_lt_div hρ]
  have hout : ∀ w ∈ E, 1 < ‖g w‖ := by
    obtain ⟨w₀, hw₀, hfar⟩ : ∃ w ∈ E, 1 < ‖g w‖ := by
      obtain ⟨r, hr, hK⟩ := hend (T '' closedBall 0 1)
        ((isCompact_closedBall _ _).image T.continuous)
      obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hr hρb)
      have hs0 : 0 < s := hρ.trans ((le_max_right r ρ).trans_lt hs)
      have hn : ‖((s / ρ : ℝ) : ℂ)‖ = s / ρ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_pos hs0 hρ).le]
      refine ⟨((s / ρ : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
      · rw [hn, one_lt_div hρ]
        exact (le_max_right r ρ).trans_lt hs
      · rw [hn]
        exact (div_lt_div_iff_of_pos_right hρ).2 hs'
      · by_contra hle
        have hns : ‖ρ • ((s / ρ : ℝ) : ℂ)‖ = s := by
          rw [hnorm, hn, mul_div_cancel₀ _ hρ.ne']
        refine hK _ (hns.symm ▸ (le_max_left r ρ).trans_lt hs) (hns.symm ▸ hs')
          ⟨g ((s / ρ : ℝ) : ℂ), mem_closedBall_zero_iff.2 (not_lt.1 hle), T.apply_symm_apply _⟩
    intro w hw
    refine one_lt_norm_of_mem hgE ?_ (mem_image_of_mem g hw₀) hfar (mem_image_of_mem g hw)
    rintro _ ⟨v, hv, rfl⟩ h1
    rw [hginj (hEU hv) (hUmem _ h1) (hgfix _ h1).symm] at hv
    exact hv.1.ne' h1
  -- so the germ keeps the orientation
  have hgpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (fderiv ℝ g z).det := fun z hz => by
    have hne : (fderiv ℝ g z).det ≠ 0 := by
      rw [hgd z (hUmem z hz)]
      refine mul_ne_zero (mul_ne_zero (fun h => ?_) (hdet _ ?_ ?_).ne') (pow_ne_zero _ hρ.ne')
      · have := hTS (g z)
        rw [show T (g z) = γ (ρ • z) from T.apply_symm_apply _, h, mul_zero] at this
        exact zero_ne_one this
      · exact (hUmem z hz).1
      · exact (hUmem z hz).2
    refine lt_of_le_of_ne ?_ hne.symm
    have hd : DifferentiableAt ℝ g z :=
      (hgs.contDiffAt (hUo.mem_nhds (hUmem z hz))).differentiableAt (by simp)
    rw [det_eq_of_fix_tangent hz (fderiv_apply_mul_I_of_fix hz hd hgfix)]
    set P := fderiv ℝ g z z
    have hc : HasDerivAt (fun s : ℝ => (1 + s) • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const z
    have h0 : (1 + 0 : ℝ) • z = z := by simp
    have hg1 : HasDerivAt (fun s : ℝ => g ((1 + s) • z)) P 0 := by
      have hd' : HasFDerivAt g (fderiv ℝ g z) ((1 + 0 : ℝ) • z) := h0.symm ▸ hd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := g) (f := fun s : ℝ => (1 + s) • z) (0 : ℝ) hd' hc
    have hn : HasDerivAt (fun s : ℝ => ‖g ((1 + s) • z)‖ ^ 2)
        (2 * (z.re * P.re + z.im * P.im)) 0 := by
      have := hg1.norm_sq
      rw [h0, hgfix z hz] at this
      convert this using 1
      simp [Complex.inner, mul_comm]
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        0 ≤ slope (fun s : ℝ => ‖g ((1 + s) • z)‖ ^ 2) 0 s := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds
          (eventually_lt_nhds (show (0 : ℝ) < b / ρ - 1 by linarith))] with s hs hs'
      have hs0 : (0 : ℝ) < s := hs
      have hn1 : ‖(1 + s) • z‖ = 1 + s := by
        rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by linarith)]
      have h1 := hout _ (show (1 + s) • z ∈ E from
        ⟨by rw [hn1]; linarith, by rw [hn1]; linarith⟩)
      rw [slope_def_field, h0, hgfix z hz, hz]
      exact div_nonneg (by nlinarith) (by linarith)
    have := ge_of_tendsto ((hn.tendsto_slope).mono_left
      (nhdsWithin_mono _ fun s (hs : s ∈ Ioi (0 : ℝ)) => ne_of_gt (mem_Ioi.1 hs))) hev
    linarith
  obtain ⟨G, η, hη, hGg, hGid, hGpos⟩ :=
    exists_diffeomorph_eqOn_of_fix_circle hUo (fun w hw => hUmem w (mem_sphere_zero_iff_norm.1 hw))
      hgs hgfix hgpos
  have hGfix : ∀ w : ℂ, ‖w‖ = 1 → G w = w := fun w hw => by
    rw [hGg w (by simpa [hw] using hη), hgfix w hw]
  have hG0 : G 0 = 0 := hGid 0 (by norm_num)
  have hGne : ∀ w : ℂ, ‖w‖ ≠ 1 → ‖G w‖ ≠ 1 := fun w hw h =>
    hw (by rwa [show G w = w from G.injective (hGfix _ h)] at h)
  have hGball : ∀ w : ℂ, ‖w‖ < 1 → ‖G w‖ < 1 := fun w hw =>
    norm_lt_one_of_mem ((convex_ball (0 : ℂ) 1).isPreconnected.image G G.continuous.continuousOn)
      (forall_mem_image.2 fun v hv => hGne v (mem_ball_zero_iff.1 hv).ne)
      (mem_image_of_mem G (mem_ball_self one_pos)) (by simp [hG0])
      (mem_image_of_mem G (mem_ball_zero_iff.2 hw))
  have hTpos : ∀ w, 0 < (fderiv ℝ T w).det := by
    have hne : ∀ w, (fderiv ℝ T w).det ≠ 0 := fun w h => by
      simpa [h] using hTS w
    have hcont : Continuous fun w => (fderiv ℝ T w).det :=
      ContinuousLinearMap.continuous_det.comp
        (T.contMDiff.contDiff.continuous_fderiv (by simp))
    have h1 : 0 < (fderiv ℝ T 1).det := by
      have hz : ‖(1 : ℂ)‖ = 1 := norm_one
      have hp := hgpos 1 hz
      rw [hgd 1 (hUmem 1 hz), ← hT 1 hz] at hp
      have hS : 0 < (fderiv ℝ T.symm (T 1)).det := by
        by_contra hle
        have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle)
          (hdet _ (hUmem 1 hz).1 (hUmem 1 hz).2).le) (sq_nonneg ρ)
        linarith
      by_contra hle
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hS.le
      linarith [hTS 1]
    intro w
    by_contra hle
    obtain ⟨u, hu⟩ := (isPreconnected_univ (α := ℂ)).intermediate_value (mem_univ w) (mem_univ 1)
      hcont.continuousOn ⟨not_lt.1 hle, h1.le⟩
    exact hne u hu.2
  -- the filling
  set Φ : ℂ → ℂ := fun z => if ‖z‖ < ρ then T (G (ρ⁻¹ • z)) else γ z with hΦdef
  have hsc : ∀ z : ℂ, ρ • ρ⁻¹ • z = z := fun z => smul_inv_smul₀ hρ.ne' z
  have hnear : ∀ z : ℂ, |‖z‖ / ρ - 1| < η → T (G (ρ⁻¹ • z)) = γ z := fun z hz => by
    rw [hGg _ (by rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), ← div_eq_inv_mul]),
      hgdef]
    simp only [hsc, T.apply_symm_apply]
  have hin : ContDiff ℝ ∞ fun z : ℂ => T (G (ρ⁻¹ • z)) :=
    T.contMDiff.contDiff.comp (G.contMDiff.contDiff.comp (contDiff_const_smul _))
  have hΦin : ∀ z : ℂ, ‖z‖ < ρ → Φ =ᶠ[𝓝 z] fun z => T (G (ρ⁻¹ • z)) := fun z hz =>
    eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
      fun v hv => if_pos hv
  have hΦout : ∀ z : ℂ, ρ ≤ ‖z‖ → Φ =ᶠ[𝓝 z] γ := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h)
        fun v (hv : ρ < ‖v‖) => if_neg hv.not_gt
    · have hc : Continuous fun v : ℂ => |‖v‖ / ρ - 1| :=
        ((continuous_norm.div_const ρ).sub continuous_const).abs
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show |‖z‖ / ρ - 1| < η by simpa [← h, hρ.ne'] using hη)] with v hv
      show (if ‖v‖ < ρ then _ else _) = _
      split_ifs
      · exact hnear v hv
      · rfl
  have hΦeq : ∀ z : ℂ, ρ ≤ ‖z‖ → Φ z = γ z := fun z hz => if_neg hz.not_gt
  have hmemA : ∀ z ∈ ball (0 : ℂ) b, ρ ≤ ‖z‖ → z ∈ A := fun z hz h =>
    ⟨haρ.trans_le h, mem_ball_zero_iff.1 hz⟩
  have hΦs : ∀ z ∈ ball (0 : ℂ) b, ContDiffAt ℝ ∞ Φ z := fun z hz => by
    rcases lt_or_ge ‖z‖ ρ with h | h
    · exact hin.contDiffAt.congr_of_eventuallyEq (hΦin z h)
    · exact (hγ.contDiffAt (hAo.mem_nhds (hmemA z hz h))).congr_of_eventuallyEq (hΦout z h)
  have hΦpos : ∀ z ∈ ball (0 : ℂ) b, 0 < (fderiv ℝ Φ z).det := fun z hz => by
    rcases lt_or_ge ‖z‖ ρ with h | h
    · have hd : HasFDerivAt (fun z : ℂ => T (G (ρ⁻¹ • z))) _ z :=
        (hTd _).comp z ((G.contMDiff.contDiff.differentiable (by simp) (ρ⁻¹ • z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul ρ⁻¹))
      rw [(hΦin z h).fderiv_eq, hd.fderiv, det_clm_comp, det_clm_comp, det_smul_id]
      exact mul_pos (hTpos _) (mul_pos (hGpos _) (by positivity))
    · rw [(hΦout z h).fderiv_eq]
      exact hdet z (hmemA z hz h).1 (hmemA z hz h).2
  have hside : ∀ z ∈ ball (0 : ℂ) b, (‖T.symm (Φ z)‖ < 1 ↔ ‖z‖ < ρ) := fun z hz => by
    rcases lt_or_ge ‖z‖ ρ with h | h
    · rw [show Φ z = T (G (ρ⁻¹ • z)) from if_pos h, T.symm_apply_apply]
      exact iff_of_true (hGball _ (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), ← div_eq_inv_mul]
        exact (div_lt_one hρ).2 h)) h
    · refine iff_of_false ?_ h.not_gt
      rw [hΦeq z h, show T.symm (γ z) = g (ρ⁻¹ • z) by simp only [hgdef, hsc]]
      have hn : ‖ρ⁻¹ • z‖ = ‖z‖ / ρ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), ← div_eq_inv_mul]
      rcases h.lt_or_eq with h' | h'
      · exact (hout _ ⟨hn.symm ▸ (one_lt_div hρ).2 h',
          hn.symm ▸ (div_lt_div_iff_of_pos_right hρ).2 (mem_ball_zero_iff.1 hz)⟩).not_gt
      · have h1 : ‖ρ⁻¹ • z‖ = 1 := by rw [hn, ← h', div_self hρ.ne']
        rw [hgfix _ h1, h1]
        exact lt_irrefl 1
  have hΦinj : InjOn Φ (ball 0 b) := fun z hz w hw h => by
    have hiff : ‖z‖ < ρ ↔ ‖w‖ < ρ := by rw [← hside z hz, h, hside w hw]
    rcases lt_or_ge ‖z‖ ρ with hzρ | hzρ
    · simp only [hΦdef, if_pos hzρ, if_pos (hiff.1 hzρ)] at h
      exact smul_right_injective ℂ (inv_ne_zero hρ.ne') (G.injective (T.injective h))
    · have hwρ : ρ ≤ ‖w‖ := not_lt.1 fun h' => hzρ.not_gt (hiff.2 h')
      rw [hΦeq z hzρ, hΦeq w hwρ] at h
      exact hinj (hmemA z hz hzρ) (hmemA w hw hwρ) h
  -- it reaches every point
  have hall : {w : ℂ | 1 < ‖w‖} ⊆ g '' E := by
    have hgopen : IsOpen (g '' E) := isOpen_iff_mem_nhds.2 fun y ⟨w, hw, hy⟩ => by
      have hne : Injective (fderiv ℝ g w) := LinearMap.ker_eq_bot.1 (by_contra fun h => by
        refine (?_ : (fderiv ℝ g w).det ≠ 0) (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
        rw [hgd w (hEU hw)]
        refine mul_ne_zero (mul_ne_zero (fun h' => ?_) (hdet _ (hEU hw).1 (hEU hw).2).ne')
          (pow_ne_zero _ hρ.ne')
        have := hTS (g w)
        rw [show T (g w) = γ (ρ • w) from T.apply_symm_apply _, h', mul_zero] at this
        exact zero_ne_one this)
      rw [← hy, ← ((hgs.contDiffAt (hUo.mem_nhds (hEU hw))).hasStrictFDerivAt
        (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
          (LinearMap.surjective_of_injective hne))]
      exact image_mem_map (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hw)
    refine hout1.subset_of_closure_inter_subset hgopen ?_ ?_
    · have hm : (((1 + b / ρ) / 2 : ℝ) : ℂ) ∈ E := by
        show 1 < ‖_‖ ∧ ‖_‖ < b / ρ
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        constructor <;> linarith
      exact ⟨_, hout _ hm, mem_image_of_mem g hm⟩
    rintro y ⟨hy, hy1⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hy
    choose w hw hwu using hu
    obtain ⟨v, hv, φ, hφ, hφv⟩ := (isCompact_closedBall (0 : ℂ) (b / ρ)).tendsto_subseq (x := w)
      fun n => mem_closedBall_zero_iff.2 (hw n).2.le
    have hv1 : 1 ≤ ‖v‖ := ge_of_tendsto ((continuous_norm.tendsto v).comp hφv)
      (.of_forall fun n => (hw (φ n)).1.le)
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hvb | hvb
    swap
    · exfalso
      obtain ⟨r, hr, hK⟩ := hend (T '' closedBall y 1)
        ((isCompact_closedBall _ _).image T.continuous)
      have e1 : ∀ᶠ n in atTop, r < ‖ρ • w (φ n)‖ := by
        simp only [hnorm]
        refine ((((continuous_norm.tendsto v).comp hφv).const_mul ρ).eventually
          (lt_mem_nhds ?_))
        rwa [hvb, mul_div_cancel₀ _ hρ.ne']
      have e2 : ∀ᶠ n in atTop, u (φ n) ∈ closedBall y 1 :=
        (hlim.comp hφ.tendsto_atTop).eventually_mem (closedBall_mem_nhds _ one_pos)
      obtain ⟨n, hn, hn'⟩ := (e1.and e2).exists
      exact hK _ hn (hEU (hw (φ n))).2
        ⟨u (φ n), hn', by rw [← hwu, hgdef]; exact T.apply_symm_apply _⟩
    have hvU : v ∈ U := by
      rcases hv1.lt_or_eq with h | h
      · exact hEU ⟨h, hvb⟩
      · exact hUmem v h.symm
    have hyv : g v = y := tendsto_nhds_unique
      (((hgs.contDiffAt (hUo.mem_nhds hvU)).continuousAt.tendsto).comp hφv)
      ((hlim.comp hφ.tendsto_atTop).congr fun n => (hwu (φ n)).symm)
    rcases hv1.lt_or_eq with h | h
    · exact ⟨v, ⟨h, hvb⟩, hyv⟩
    · rw [hgfix v h.symm] at hyv
      exact absurd (hyv ▸ hy1 : 1 < ‖v‖) h.not_lt
  have hsurj : ∀ y, ∃ z ∈ ball (0 : ℂ) b, Φ z = y := fun y => by
    rcases lt_trichotomy ‖T.symm y‖ 1 with h | h | h
    · obtain ⟨w, hw⟩ : ∃ w, G w = T.symm y := ⟨G.symm (T.symm y), G.apply_symm_apply _⟩
      have hw1 : ‖w‖ < 1 := by
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with h' | h'
        · have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by simp
          have := one_lt_norm_of_mem (hout1.image G G.continuous.continuousOn)
            (forall_mem_image.2 fun v (hv : 1 < ‖v‖) => hGne v hv.ne')
            (mem_image_of_mem G h2) (by rw [hGid 2 (by norm_num)]; exact h2)
            (mem_image_of_mem G h')
          rw [hw] at this
          linarith
        · rw [← hw, hGfix w h'.symm] at h
          linarith
      have hn : ‖ρ • w‖ < ρ := by
        rw [hnorm]; exact mul_lt_of_lt_one_right hρ hw1
      refine ⟨ρ • w, mem_ball_zero_iff.2 (hn.trans hρb), ?_⟩
      rw [show Φ (ρ • w) = T (G (ρ⁻¹ • ρ • w)) from if_pos hn, inv_smul_smul₀ hρ.ne', hw,
        T.apply_symm_apply]
    · refine ⟨ρ • T.symm y, mem_ball_zero_iff.2 (by rw [hnorm, h, mul_one]; exact hρb), ?_⟩
      rw [hΦeq _ (by rw [hnorm, h, mul_one]), ← hT _ h, T.apply_symm_apply]
    · obtain ⟨w, hw, hwy⟩ := hall h
      refine ⟨ρ • w, mem_ball_zero_iff.2 (hEU hw).2, ?_⟩
      rw [hΦeq _ (by rw [hnorm]; exact le_mul_of_one_le_right hρ.le hw.1.le)]
      exact T.symm.injective hwy
  set Ψ := invFunOn Φ (ball 0 b)
  have hΨ : ∀ w, Ψ w ∈ ball (0 : ℂ) b ∧ Φ (Ψ w) = w := fun w =>
    ⟨invFunOn_mem (hsurj w), invFunOn_eq (hsurj w)⟩
  have hΨΦ : ∀ z ∈ ball (0 : ℂ) b, Ψ (Φ z) = z := fun z hz => hΦinj.leftInvOn_invFunOn hz
  refine ⟨Φ, Ψ, fun z hz => (hΦs z hz).contDiffWithinAt, ?_, hΨΦ, hΨ, hΦpos,
    fun z h _ => hΦeq z h⟩
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  obtain ⟨hz, hzy⟩ := hΨ y
  have hker : Injective (fderiv ℝ Φ (Ψ y)) := LinearMap.ker_eq_bot.1 (by_contra fun h =>
    (hΦpos _ hz).ne' (by
      rw [ContinuousLinearMap.det]; exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
  let e := (LinearEquiv.ofBijective (fderiv ℝ Φ (Ψ y)).toLinearMap
    ⟨hker, LinearMap.surjective_of_injective hker⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt Φ (e : ℂ →L[ℝ] ℂ) (Ψ y) :=
    ((hΦs _ hz).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  set l := (hΦs _ hz).localInverse hd (by simp)
  have hl : ContDiffAt ℝ ∞ l (Φ (Ψ y)) := (hΦs _ hz).to_localInverse hd (by simp)
  have hl0 : l (Φ (Ψ y)) = Ψ y := (hΦs _ hz).localInverse_apply_image hd (by simp)
  have hs := (hΦs _ hz).hasStrictFDerivAt' hd (by simp)
  rw [hzy] at hl hl0
  refine hl.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ w in 𝓝 y, Φ (l w) = w := by
    have := hs.eventually_right_inverse
    rwa [hzy] at this
  filter_upwards [h1, hl.continuousAt.eventually_mem
    (isOpen_ball.mem_nhds (hl0.symm ▸ hz))] with w hw hwb
  conv_lhs => rw [← hw, hΨΦ _ hwb]

/-- An orientation preserving injective local diffeomorphism of an annulus whose outer end leaves
every compact set agrees outside any of its circles with a diffeomorphism of the open disc onto
the plane. -/
theorem exists_collar_filling (ha : 0 ≤ a) (haρ : a < ρ) (hρb : ρ < b)
    (hγ : ContDiffOn ℝ ∞ γ {z | a < ‖z‖ ∧ ‖z‖ < b}) (hinj : InjOn γ {z | a < ‖z‖ ∧ ‖z‖ < b})
    (hdet : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → 0 < (fderiv ℝ γ z).det)
    (hend : ∀ K : Set ℂ, IsCompact K → ∃ r < b, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < b → γ z ∉ K) :
    ∃ Φ Ψ : ℂ → ℂ, ContDiffOn ℝ ∞ Φ (ball 0 b) ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ z ∈ ball (0 : ℂ) b, Ψ (Φ z) = z) ∧ (∀ w, Ψ w ∈ ball (0 : ℂ) b ∧ Φ (Ψ w) = w) ∧
      (∀ z ∈ ball (0 : ℂ) b, 0 < (fderiv ℝ Φ z).det) ∧
      ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ < b → Φ z = γ z := by
  have hρ : 0 < ρ := ha.trans_lt haρ
  set A := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  set e : ℝ → ℂ := fun t => circleMap 0 1 (2 * Real.pi * t) with he
  have he1 : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, norm_circleMap_zero]
  have heA : ∀ t, ρ • e t ∈ A := fun t => by
    show a < ‖ρ • e t‖ ∧ ‖ρ • e t‖ < b
    rw [norm_smul, Real.norm_of_nonneg hρ.le, he1, mul_one]
    exact ⟨haρ, hρb⟩
  have hes : ContDiff ℝ ∞ fun t => ρ • e t := PlaneCurves.isLoop_circle.contDiff.const_smul ρ
  have hloop : PlaneCurves.IsLoop fun t => γ (ρ • e t) :=
    { contDiff := hγ.comp_contDiff hes heA
      periodic := fun t => congrArg (fun u => γ (ρ • u)) (PlaneCurves.isLoop_circle.periodic t)
      inj := fun s t h => PlaneCurves.isLoop_circle.inj s t
        (smul_right_injective ℂ hρ.ne' (hinj (heA s) (heA t) h))
      deriv_ne := fun t h => by
        have hd : HasDerivAt (fun t => γ (ρ • e t))
            (fderiv ℝ γ (ρ • e t) (deriv (fun t => ρ • e t) t)) t :=
          HasFDerivAt.comp_hasDerivAt t
            (((hγ.contDiffAt (hAo.mem_nhds (heA t))).differentiableAt (by simp)).hasFDerivAt)
            ((hes.differentiable (by simp) t).hasDerivAt)
        rw [hd.deriv] at h
        have hne : Injective (fderiv ℝ γ (ρ • e t)) :=
          LinearMap.ker_eq_bot.1 (by_contra fun hk =>
            (hdet _ (heA t).1 (heA t).2).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk))
        have h1 := hne (h.trans (map_zero _).symm)
        have h2 : HasDerivAt (fun t => ρ • e t) (ρ • deriv e t) t :=
          ((PlaneCurves.isLoop_circle.contDiff.differentiable (by simp) t).hasDerivAt).const_smul ρ
        rw [h2.deriv, smul_eq_zero] at h1
        exact h1.elim hρ.ne' (PlaneCurves.isLoop_circle.deriv_ne t) }
  obtain ⟨M, -, hM⟩ := hloop.exists_motion_circle
  let T₁ : ℂ ≃ₘ[ℝ] ℂ :=
    { toEquiv := ⟨M.toFun 1, M.invFun 1, M.left_inv 1, M.right_inv 1⟩
      contMDiff_toFun := M.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := M.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id) }
  have hpar : ∀ u : ℂ, ‖u‖ = 1 → ∃ t, e t = u := fun u hu =>
    ⟨u.arg / (2 * Real.pi), by
      have h1 : 2 * Real.pi * (u.arg / (2 * Real.pi)) = u.arg := by field_simp
      have := norm_mul_exp_arg_mul_I u
      show circleMap 0 1 (2 * Real.pi * (u.arg / (2 * Real.pi))) = u
      rw [h1]
      simpa [circleMap, hu] using this⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ ≃ₘ[ℝ] ℂ, ∀ u : ℂ, ‖u‖ = 1 → T u = γ (ρ • u) := by
    rcases hM with hM | hM
    · refine ⟨T₁, fun u hu => ?_⟩
      obtain ⟨t, rfl⟩ := hpar u hu
      exact hM t
    · refine ⟨conjCLE.toDiffeomorph.trans T₁, fun u hu => ?_⟩
      obtain ⟨t, rfl⟩ := hpar u hu
      have h1 : conjCLE (e t) = circleMap 0 1 (-(2 * Real.pi * t)) := by
        simp [he, circleMap, ← Complex.exp_conj, map_ofNat]
      show M.toFun 1 (conjCLE (e t)) = _
      rw [h1]
      exact hM t
  exact exists_filling_of_circle ha haρ hρb hγ hinj hdet hend T hT

/-- An injective local diffeomorphism of the exterior of a disc which is proper at infinity agrees
near infinity with a diffeomorphism of the plane. -/
theorem exists_diffeomorph_eqOn_exterior_complex {g : ℂ → ℂ} {r : ℝ}
    (hg : ContDiffOn ℝ ∞ g {z | r < ‖z‖}) (hd : ∀ z : ℂ, r < ‖z‖ → (fderiv ℝ g z).det ≠ 0)
    (hinj : InjOn g {z | r < ‖z‖}) (htop : Tendsto g (cocompact ℂ) (cocompact ℂ)) :
    ∃ (h : ℂ ≃ₘ[ℝ] ℂ) (R : ℝ), r ≤ R ∧ ∀ z, R < ‖z‖ → h z = g z := by
  set u := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univUnitBall
  have hps : ContDiffOn ℝ ∞ u.symm (ball 0 1) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  have hup : ∀ z ∈ ball (0 : ℂ) 1, u (u.symm z) = z := fun z hz => u.right_inv hz
  have hfar : ∀ R : ℝ, ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ z : ℂ, a < ‖z‖ → ‖z‖ < 1 → R < ‖u.symm z‖ := fun R => by
    obtain ⟨a, ha1, ha2⟩ := exists_pos_lt_subset_ball (x := (0 : ℂ)) one_pos
      (((isCompact_closedBall (0 : ℂ) R).image hus.continuous).isClosed)
      (image_subset_iff.2 fun x _ => u.map_source (mem_univ x))
    refine ⟨a, ha1.1, ha1.2, fun z hz hz1 => not_le.1 fun hle => ?_⟩
    have := ha2 (mem_image_of_mem u (mem_closedBall_zero_iff.2 hle))
    rw [hup z (mem_ball_zero_iff.2 hz1), mem_ball_zero_iff] at this
    linarith
  obtain ⟨a, ha0, ha1, ha⟩ := hfar r
  set A := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < 1}
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmem : ∀ z ∈ A, u.symm z ∈ {z : ℂ | r < ‖z‖} := fun z hz => ha z hz.1 hz.2
  have hAball : A ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 hz.2
  set γ : ℂ → ℂ := g ∘ u.symm
  have hγ : ContDiffOn ℝ ∞ γ A := hg.comp (hps.mono hAball) hmem
  have hγinj : InjOn γ A := fun x hx y hy h => by
    rw [← hup x (hAball hx), ← hup y (hAball hy), hinj (hmem x hx) (hmem y hy) h]
  have hne : ∀ z ∈ A, (fderiv ℝ γ z).det ≠ 0 := fun z hz => by
    have hgo : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hp : HasFDerivAt u.symm (fderiv ℝ u.symm z) z :=
      ((hps.contDiffAt (isOpen_ball.mem_nhds (hAball hz))).differentiableAt (by simp)).hasFDerivAt
    have hu' : HasFDerivAt u (fderiv ℝ u (u.symm z)) (u.symm z) :=
      (hus.differentiable (by simp) _).hasFDerivAt
    have h1 := (hu'.comp z hp).congr_of_eventuallyEq (f₁ := id)
      (eventually_of_mem (isOpen_ball.mem_nhds (hAball hz)) fun x hx => (hup x hx).symm)
    have h2 : (fderiv ℝ u (u.symm z)).det * (fderiv ℝ u.symm z).det = 1 := by
      rw [← det_clm_comp, h1.unique (hasFDerivAt_id z)]
      simp [ContinuousLinearMap.det]
    have h3 : HasFDerivAt γ ((fderiv ℝ g (u.symm z)).comp (fderiv ℝ u.symm z)) z :=
      (((hg.contDiffAt (hgo.mem_nhds (hmem z hz))).differentiableAt (by simp)).hasFDerivAt).comp z
        hp
    rw [h3.fderiv, det_clm_comp]
    exact mul_ne_zero (hd _ (hmem z hz)) (right_ne_zero_of_mul (h2.trans_ne one_ne_zero))
  have hend : ∀ K : Set ℂ, IsCompact K → ∃ s < (1 : ℝ),
      ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → γ z ∉ K := fun K hK => by
    obtain ⟨C, hC, hCK⟩ := mem_cocompact.1 (htop hK.compl_mem_cocompact)
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    obtain ⟨s, -, hs1, hs⟩ := hfar R
    exact ⟨s, hs1, fun z h h' => hCK fun hz =>
      (hs z h h').not_ge (mem_closedBall_zero_iff.1 (hR hz))⟩
  -- the filling, in either orientation
  obtain ⟨ρ, haρ, hρ1⟩ := exists_between ha1
  obtain ⟨Φ, Ψ, hΦ, hΨ, hl, hr, heq⟩ : ∃ Φ Ψ : ℂ → ℂ, ContDiffOn ℝ ∞ Φ (ball 0 1) ∧
      ContDiff ℝ ∞ Ψ ∧ (∀ z ∈ ball (0 : ℂ) 1, Ψ (Φ z) = z) ∧
      (∀ w, Ψ w ∈ ball (0 : ℂ) 1 ∧ Φ (Ψ w) = w) ∧
      ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ < 1 → Φ z = γ z := by
    have hcont : ContinuousOn (fun z => (fderiv ℝ γ z).det) A :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (hγ.continuousOn_fderiv_of_isOpen hAo (by simp))
    have hA : IsPreconnected A :=
      isPreconnected_setOf_norm_mem (J := Ioo a 1) isPreconnected_Ioo fun s hs =>
        ha0.le.trans hs.1.le
    by_cases hp : ∀ z ∈ A, 0 < (fderiv ℝ γ z).det
    · obtain ⟨Φ, Ψ, h1, h2, h3, h4, -, h5⟩ :=
        exists_collar_filling ha0.le haρ hρ1 hγ hγinj (fun z h h' => hp z ⟨h, h'⟩) hend
      exact ⟨Φ, Ψ, h1, h2, h3, h4, h5⟩
    have hneg : ∀ z ∈ A, (fderiv ℝ γ z).det < 0 := fun z hz => by
      by_contra hge
      obtain ⟨w, hw, hw0⟩ := not_forall₂.1 hp
      obtain ⟨v, hv, hv0⟩ := hA.intermediate_value hw hz hcont ⟨not_lt.1 hw0, not_lt.1 hge⟩
      exact hne v hv hv0
    have hcd : ∀ z ∈ A, 0 < (fderiv ℝ (conjCLE ∘ γ) z).det := fun z hz => by
      have h1 : HasFDerivAt (conjCLE ∘ γ) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ γ z)) z :=
        conjCLE.hasFDerivAt.comp z
          ((hγ.contDiffAt (hAo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      rw [h1.fderiv, det_clm_comp]
      have : conjCLE.toContinuousLinearMap.det = -1 := by
        simp [det_clm_complex]
      rw [this]
      linarith [hneg z hz]
    obtain ⟨Φ, Ψ, h1, h2, h3, h4, -, h5⟩ :=
      exists_collar_filling (γ := conjCLE ∘ γ) ha0.le haρ hρ1 (conjCLE.contDiff.comp_contDiffOn hγ)
        (conjCLE.injective.comp_injOn hγinj) (fun z h h' => hcd z ⟨h, h'⟩) fun K hK => by
          obtain ⟨s, hs, h⟩ := hend _ (hK.image conjCLE.continuous)
          exact ⟨s, hs, fun z h' h'' hz => h z h' h'' ⟨_, hz, by simp⟩⟩
    refine ⟨conjCLE ∘ Φ, Ψ ∘ conjCLE, conjCLE.contDiff.comp_contDiffOn h1,
      h2.comp conjCLE.contDiff, fun z hz => ?_, fun w => ⟨(h4 _).1, ?_⟩, fun z hz hz1 => ?_⟩
    · simp [h3 z hz]
    · simp [(h4 _).2]
    · simp [h5 z hz hz1]
  let h : ℂ ≃ₘ[ℝ] ℂ :=
    { toEquiv :=
        { toFun := fun z => Φ (u z)
          invFun := fun w => u.symm (Ψ w)
          left_inv := fun z => by
            show u.symm (Ψ (Φ (u z))) = z
            rw [hl _ (u.map_source (mem_univ z)), u.left_inv (mem_univ z)]
          right_inv := fun w => by
            show Φ (u (u.symm (Ψ w))) = w
            rw [hup _ (hr w).1, (hr w).2] }
      contMDiff_toFun := (hΦ.comp_contDiff hus fun z => u.map_source (mem_univ z)).contMDiff
      contMDiff_invFun := (hps.comp_contDiff hΨ fun w => (hr w).1).contMDiff }
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (hps.continuousOn.mono (closedBall_subset_ball hρ1))).isBounded.subset_closedBall 0
  refine ⟨h, max R r, le_max_right _ _, fun z hz => ?_⟩
  have h1 : u z ∈ ball (0 : ℂ) 1 := u.map_source (mem_univ z)
  have h2 : ρ ≤ ‖u z‖ := le_of_not_gt fun hlt => by
    have := hR ⟨u z, mem_closedBall_zero_iff.2 hlt.le, rfl⟩
    rw [u.left_inv (mem_univ z), mem_closedBall_zero_iff] at this
    exact ((le_max_left R r).trans_lt hz).not_ge this
  show Φ (u z) = g z
  rw [heq _ h2 (mem_ball_zero_iff.1 h1)]
  show g (u.symm (u z)) = g z
  rw [u.left_inv (mem_univ z)]

/-- An injective local diffeomorphism of the exterior of a disc of the Euclidean plane which is
proper at infinity agrees near infinity with a diffeomorphism of the plane. -/
theorem exists_diffeomorph_eqOn_exterior
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hg : ∀ z, r < ‖z‖ → IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ g z)
    (hinj : InjOn g {z | r < ‖z‖})
    (htop : Tendsto g (cocompact _) (cocompact _)) :
    ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      r ≤ R ∧ ∀ z, R < ‖z‖ → h z = g z := by
  set e := Complex.orthonormalBasisOneI.repr
  set L := e.toContinuousLinearEquiv
  set g' : ℂ → ℂ := fun z => L.symm (g (L z))
  have hn : ∀ z : ℂ, ‖L z‖ = ‖z‖ := fun z => e.norm_map z
  have hsm : ∀ z : ℂ, r < ‖z‖ → ContDiffAt ℝ ∞ g' z := fun z hz =>
    L.symm.contDiff.contDiffAt.comp z
      (((hg (L z) (by rwa [hn])).contMDiffAt.contDiffAt).comp z L.contDiff.contDiffAt)
  have hd : ∀ z : ℂ, r < ‖z‖ → (fderiv ℝ g' z).det ≠ 0 := fun z hz => by
    have hz' : r < ‖L z‖ := by rwa [hn]
    let d := (hg (L z) hz').mfderivToContinuousLinearEquiv (by simp)
    have hgd : HasFDerivAt g (fderiv ℝ g (L z)) (L z) :=
      ((hg (L z) hz').contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt g' _ z :=
      L.symm.hasFDerivAt.comp z (hgd.comp z L.hasFDerivAt)
    rw [h1.fderiv]
    refine fun h0 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 ?_)
    refine L.symm.injective.comp (Injective.comp (g := fderiv ℝ g (L z)) ?_ L.injective)
    have hinjd : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (L z)) := d.injective
    rwa [mfderiv_eq_fderiv] at hinjd
  obtain ⟨h, R, hR, heq⟩ := exists_diffeomorph_eqOn_exterior_complex
    (fun z (hz : r < ‖z‖) => (hsm z hz).contDiffWithinAt) hd
    (fun x (hx : r < ‖x‖) y (hy : r < ‖y‖) hxy => L.injective (hinj
      (show r < ‖L x‖ by rwa [hn]) (show r < ‖L y‖ by rwa [hn]) (L.symm.injective hxy)))
    ((L.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp htop).comp
      L.toHomeomorph.isClosedEmbedding.tendsto_cocompact)
  refine ⟨(L.symm.toDiffeomorph.trans h).trans L.toDiffeomorph, R, hR, fun z hz => ?_⟩
  have h2 : R < ‖L.symm z‖ := by rwa [← hn, L.apply_symm_apply]
  show L (h (L.symm z)) = g z
  rw [heq _ h2]
  show L (L.symm (g (L (L.symm z)))) = g z
  rw [L.apply_symm_apply, L.apply_symm_apply]

end Canon

end
