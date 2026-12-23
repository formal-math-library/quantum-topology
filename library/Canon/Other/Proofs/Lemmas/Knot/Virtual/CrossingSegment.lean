import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A curve across a segment at a lowest point

In coordinates of the plane a curve is the line of zeros of the first coordinate, which is positive
on a horizontal segment before its end on the curve. When that end minimises `x + C * y ^ 2` on
the curve, the curve crosses the segment upwards there if it is run through downwards in those
coordinates.

## Main results

* `Canon.exists_crossingCurve`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- The determinant of a linear map of the plane. -/
def pairDet (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ :=
  (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1

/-- A linear map of the plane with non-zero determinant is bijective. -/
theorem bijective_of_pairDet_ne_zero {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} (h : pairDet D ≠ 0) :
    Bijective D := by
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have hu' : D (u.1 • (1, 0) + u.2 • (0, 1)) = 0 := by simpa using hu
    simp only [map_add, map_smul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hu'
    have h₁ : u.1 * pairDet D = 0 := by
      simp only [pairDet]
      linear_combination (D (0, 1)).2 * hu'.1 - (D (0, 1)).1 * hu'.2
    have h₂ : u.2 * pairDet D = 0 := by
      simp only [pairDet]
      linear_combination (D (1, 0)).1 * hu'.2 - (D (1, 0)).2 * hu'.1
    exact Prod.ext ((mul_eq_zero.1 h₁).resolve_right h) ((mul_eq_zero.1 h₂).resolve_right h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- The curve of zeros of the first coordinate of a map, at a point that is lowest on it for
`x + C * y ^ 2` and that is approached along the horizontal from positive values. -/
theorem exists_crossingCurve {k : ℝ × ℝ → ℝ × ℝ} {W : Set (ℝ × ℝ)} {z : ℝ × ℝ} {ζ C : ℝ}
    (hW : IsOpen W) (hz : z ∈ W) (hk : ContDiffOn ℝ ∞ k W) (hdet : 0 < pairDet (fderiv ℝ k z))
    (hkz : k z = (0, ζ)) (hleft : ∀ᶠ x in 𝓝[<] z.1, 0 < (k (x, z.2)).1)
    (hmin : ∀ᶠ w in 𝓝 z, (k w).1 = 0 → z.1 + C * z.2 ^ 2 ≤ w.1 + C * w.2 ^ 2) :
    ∃ τ₀ > 0, ∃ c : ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ c (Ioo (-τ₀) τ₀) ∧ c 0 = z ∧ 0 < (deriv c 0).2 ∧
      (∀ t, |t| < τ₀ → c t ∈ W ∧ k (c t) = (0, ζ - t)) ∧
      ∀ τ > 0, ∀ᶠ w in 𝓝 z, (k w).1 = 0 → ∃ t, |t| < τ ∧ c t = w := by
  have hdetc : ContinuousOn (fun w => pairDet (fderiv ℝ k w)) W := by
    have := hk.continuousOn_fderiv_of_isOpen hW (by simp)
    exact ((this.clm_apply continuousOn_const).fst.mul (this.clm_apply continuousOn_const).snd).sub
      ((this.clm_apply continuousOn_const).snd.mul (this.clm_apply continuousOn_const).fst)
  obtain ⟨V, hV, hVinj⟩ := exists_injOn_nhds_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓘(ℝ, ℝ × ℝ)) ((hk.contDiffAt (hW.mem_nhds hz)).contMDiffAt.of_le (by simp))
    (by rw [mfderiv_eq_fderiv]; exact bijective_of_pairDet_ne_zero hdet.ne')
  obtain ⟨W', hW'sub, hW', hzW'⟩ := mem_nhds_iff.1
    (inter_mem hV ((hdetc.isOpen_inter_preimage hW isOpen_Ioi).mem_nhds ⟨hz, hdet⟩))
  have hsub : W' ⊆ W := fun w hw => (hW'sub hw).2.1
  have hinj : InjOn k W' := hVinj.mono fun w hw => (hW'sub hw).1
  have hat : ∀ w ∈ W', map k (𝓝 w) = 𝓝 (k w) ∧ ContDiffAt ℝ ∞ (invFunOn k W') (k w) :=
    fun w hw => by
      have := map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ)) hW'
        (hk.mono hsub).contMDiffOn hinj hw
        (by rw [mfderiv_eq_fderiv]; exact bijective_of_pairDet_ne_zero (hW'sub hw).2.2.ne')
      exact ⟨this.1, contMDiffAt_iff_contDiffAt.1 this.2⟩
  have himg : k '' W' ∈ 𝓝 ((0 : ℝ), ζ) := by
    rw [← hkz, ← (hat z hzW').1]
    exact image_mem_map (hW'.mem_nhds hzW')
  obtain ⟨τ₀, hτ₀, hline⟩ := Metric.eventually_nhds_iff.1
    (((continuous_const.prodMk (continuous_const.sub continuous_id) :
      Continuous fun t : ℝ => ((0 : ℝ), ζ - t)).tendsto' (0 : ℝ) ((0 : ℝ), ζ) (by simp)).eventually
        himg)
  set c : ℝ → ℝ × ℝ := fun t => invFunOn k W' (0, ζ - t) with hc
  have hcW : ∀ t, |t| < τ₀ → c t ∈ W' ∧ k (c t) = (0, ζ - t) := fun t ht =>
    have hex := hline (y := t) (by simpa [Real.dist_eq] using ht)
    ⟨invFunOn_mem hex, invFunOn_eq hex⟩
  have hc0 : c 0 = z := by
    simp only [hc, sub_zero, ← hkz]
    exact hinj.leftInvOn_invFunOn hzW'
  have hcs : ∀ t, |t| < τ₀ → ContDiffAt ℝ ∞ c t := fun t ht => by
    have h := (hat _ (hcW t ht).1).2
    rw [(hcW t ht).2] at h
    exact h.comp (f := fun s : ℝ => ((0 : ℝ), ζ - s)) t
      (contDiffAt_const.prodMk (contDiffAt_const.sub contDiffAt_id))
  refine ⟨τ₀, hτ₀, c, fun t ht => (hcs t (abs_lt.2 ht)).contDiffWithinAt, hc0, ?_,
    fun t ht => ⟨hsub (hcW t ht).1, (hcW t ht).2⟩, fun τ hτ => ?_⟩
  · have h0 : |(0 : ℝ)| < τ₀ := by simpa using hτ₀
    have hd : HasDerivAt c (deriv c 0) 0 := ((hcs 0 h0).differentiableAt (by simp)).hasDerivAt
    have hkd : HasFDerivAt k (fderiv ℝ k z) z :=
      ((hk.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    set D := fderiv ℝ k z
    set v := deriv c 0
    have hev : (k ∘ c) =ᶠ[𝓝 0] fun t => ((0 : ℝ), ζ - t) :=
      (Metric.eventually_nhds_iff.2 ⟨τ₀, hτ₀, fun t ht => (hcW t (by
        simpa [Real.dist_eq] using ht)).2⟩)
    have hDv : D v = (0, -1) :=
      (((hkd.comp_hasDerivAt_of_eq 0 hd hc0.symm).congr_of_eventuallyEq hev.symm).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id' (0 : ℝ)).const_sub ζ)))
    -- the first coordinate falls along the horizontal
    have ha : (D (1, 0)).1 ≤ 0 := by
      have hh : HasDerivAt (fun x => (k (x, z.2)).1) (D (1, 0)).1 z.1 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.1
          (hkd.comp_hasDerivAt_of_eq z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)) rfl)
      refine le_of_tendsto (x := 𝓝[<] z.1) ((hasDerivAt_iff_tendsto_slope.1 hh).mono_left
        (nhdsWithin_mono _ fun x hx => ne_of_lt hx)) ?_
      filter_upwards [hleft, self_mem_nhdsWithin] with x hx hlt
      rw [slope_def_field, hkz, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.2 (le_of_lt hlt))
    -- the end is a critical point along the curve
    have hcrit : v.1 + C * (2 * z.2 * v.2) = 0 := by
      have hf : HasDerivAt (fun t => (c t).1 + C * (c t).2 ^ 2) (v.1 + C * (2 * z.2 * v.2)) 0 := by
        have h₁ : HasDerivAt (fun t => (c t).1) v.1 0 :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
        have h₂ : HasDerivAt (fun t => (c t).2) v.2 0 :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
        exact (h₁.add ((h₂.fun_pow 2).const_mul C)).congr_deriv (by simp [hc0])
      refine IsLocalMin.hasDerivAt_eq_zero ?_ hf
      filter_upwards [(hc0 ▸ hd.continuousAt.tendsto).eventually hmin, hev] with t ht hkt
      rw [hc0]
      exact ht (by simp [show k (c t) = _ from hkt])
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hDv
    have hlin : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    simp only [hlin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at e₁ e₂
    have hq : v.2 * pairDet D = -(D (1, 0)).1 := by
      simp only [pairDet]
      linear_combination (D (1, 0)).1 * e₂ - (D (1, 0)).2 * e₁
    rcases ha.lt_or_eq with ha | ha
    · exact pos_of_mul_pos_left (hq ▸ neg_pos.2 ha) hdet.le
    · rw [ha, neg_zero, mul_eq_zero, or_iff_left hdet.ne'] at hq
      rw [hq, mul_zero, mul_zero, add_zero] at hcrit
      simp [hq, hcrit] at e₂
  · have hlim : Tendsto (fun w => ζ - (k w).2) (𝓝 z) (𝓝 0) := by
      simpa [hkz] using (tendsto_const_nhds (x := ζ)).sub
        ((hk.contDiffAt (hW.mem_nhds hz)).continuousAt.snd)
    filter_upwards [hW'.mem_nhds hzW',
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).comp hlim |>.eventually_lt_const hτ]
      with w hw hwτ
    intro h
    refine ⟨ζ - (k w).2, hwτ, ?_⟩
    simp only [hc, sub_sub_cancel]
    rw [show ((0 : ℝ), (k w).2) = k w from Prod.ext h.symm rfl]
    exact hinj.leftInvOn_invFunOn hw

end Canon
