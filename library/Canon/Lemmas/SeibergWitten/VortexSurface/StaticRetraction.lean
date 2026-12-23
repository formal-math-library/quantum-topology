/-
Retractions onto the zeros of a section that does not move.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.SecondOrder

/-!
# Retractions that keep the time

The zeros of a section over `ℝ × Y` that does not depend on the time are the product of the line and
a link in `Y`. A neighbourhood can be retracted to them at each time.

## Main results

* `SeibergWitten.VortexSurface.IsRetraction.exists_static`: each retraction gives one that keeps the
  time.
* `SeibergWitten.VortexSurface.IsTransverseSection.exists_isRetraction_static`: such retractions
  exist.
-/

open Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {x : Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The part of tangent vectors of the product along the three-manifold. -/
private def spatial : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := .id ℝ ℍ[ℝ] - innerSMul 1 1

private theorem spatial_apply (h : ℍ[ℝ]) : spatial h = h.im := by
  rw [spatial, sub_apply, innerSMul_apply, ContinuousLinearMap.id_apply]
  ext <;> simp [Quaternion.inner_def]

/-- The linear map `L`, without the components of the time. -/
private def staticMap (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  innerSMul 1 1 + spatial ∘L L ∘L spatial

private theorem staticMap_apply (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (h : ℍ[ℝ]) :
    staticMap L h = h.re + (L h.im).im := by
  rw [staticMap, add_apply, innerSMul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, spatial_apply, spatial_apply]
  congr 1
  ext <;> simp [Quaternion.inner_def]

/-- Derivatives of functions that do not depend on the time. -/
private theorem pathDeriv_static (t s : ℝ) (y : Y) (h : ℍ[ℝ]) :
    pathDeriv e (fun _ => x) t y h = pathDeriv e (fun _ => x) s y h.im := by
  simp [pathDeriv]

/-- Their normal vectors are those of the three-manifold. -/
private theorem re_normalVector_static (t : ℝ) (y : Y) (w : ℍ[ℝ]) :
    (normalVector e (fun _ => x) t y w).re = 0 := by
  rw [← (inner_unit_left _).1, ← inner_pathDeriv, pathDeriv_unit_zero, deriv_const, inner_zero_left]

/-- The differential of the retraction that keeps the time. -/
private theorem mfderiv_static (hR : IsRetraction e (fun _ => x) d foot R) (hx : Continuous x)
    {p : ℝ × Y} (hp : ‖x p.2‖ < d) (h : ℍ[ℝ]) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun p : ℝ × Y => (p.1, (foot (0, p.2)).2)) p (tangentVector e p h) =
      tangentVector e (p.1, (foot (0, p.2)).2) (staticMap (R 0 p.2) h) := by
  have hU : IsOpen {p : ℝ × Y | ‖x p.2‖ < d} :=
    isOpen_lt (hx.comp continuous_snd).norm continuous_const
  have h1 := (hR.contMDiffOn.contMDiffAt (hU.mem_nhds (x := (0, p.2)) hp)).mdifferentiableAt
    (by simp)
  have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) p).prodMk
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p)
  have h3 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p).prodMk
    ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) _).comp p (h1.hasMFDerivAt.comp p h2))
  have h4 : (tangentVector e (foot (0, p.2)) (R 0 p.2 h.im)).2 =
      (tangentVector e (p.1, (foot (0, p.2)).2) (staticMap (R 0 p.2) h)).2 := by
    rw [staticMap_apply]
    simp only [tangentVector, Quaternion.imI_add, Quaternion.imI_coe, Quaternion.imI_im, zero_add,
      Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_im, Quaternion.imK_add,
      Quaternion.imK_coe, Quaternion.imK_im]
    rfl
  have h5 : h.re = (tangentVector e (p.1, (foot (0, p.2)).2) (staticMap (R 0 p.2) h)).1 := by
    rw [staticMap_apply]
    simp [tangentVector]
  exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
    L (tangentVector e p h)) h3.mfderiv).trans
      (Prod.ext h5 ((congrArg Prod.snd (hR.mfderiv_apply (0, p.2) hp h.im)).trans h4))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v₀ : Y → Fin 3 → ℝ}

/-- At the zeros the retraction does not change the time to first order. -/
private theorem re_apply_of_eq_zero (hR : IsRetraction e (fun _ => x) d foot R)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : HasBoundedDerivs e fun _ => v₀)
    (hσ : IsTransverseSection he u (fun _ => v₀) fun _ => x) {t : ℝ} {y : Y} (h0 : x y = 0)
    (a : ℍ[ℝ]) : (R t y a).re = a.re := by
  have hU : IsOpen {p : ℝ × Y | ‖x p.2‖ < d} :=
    isOpen_lt hσ.contMDiff.continuous.norm continuous_const
  have hp : ‖x y‖ < d := by simpa [h0] using hR.pos
  have h1 := (hR.contMDiffOn.contMDiffAt (hU.mem_nhds (x := (t, y)) hp)).mdifferentiableAt
    (by simp)
  have h2 := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) _).comp (t, y) h1.hasMFDerivAt).sub
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (t, y))
  have h3 (a : ℍ[ℝ]) : pathDeriv e (fun t y => (foot (t, y)).1 - t) t y a = (R t y a).re - a.re :=
    (pathDeriv_eq_mfderiv (e := e) (f := fun t y => (foot (t, y)).1 - t) h2 a).trans
      (congrArg (· - a.re) (congrArg Prod.fst (hR.mfderiv_apply (t, y) hp a)))
  have h4 := hσ.pathDeriv_eq_zero hn hv hR (g := fun t y => (foot (t, y)).1 - t)
    h2.mdifferentiableAt h0 (.of_forall fun q hq => by simp [hR.eq_self q hq]) (fun w _ => by
      rw [h3, hR.apply_normalVector t y w h0, re_normalVector_static, Quaternion.re_zero,
        sub_zero]) a
  rw [h3] at h4
  exact sub_eq_zero.1 h4

/-- Near the zeros the retraction hardly changes the time to first order. -/
private theorem exists_abs_re_le [CompactSpace Y] (hR : IsRetraction e (fun _ => x) d foot R)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : HasBoundedDerivs e fun _ => v₀)
    (hσ : IsTransverseSection he u (fun _ => v₀) fun _ => x) {ε : ℝ} (hε : 0 < ε) :
    ∃ d' > 0, ∀ y, ‖x y‖ < d' → ∀ a : ℍ[ℝ], |(R 0 y a.im).re| ≤ ε * ‖a‖ := by
  have hx : Continuous x := hσ.contMDiff.continuous.comp (.prodMk_right 0)
  let G (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := innerSMul 1 1 ∘L R 0 y ∘L spatial
  have hG (y : Y) (a : ℍ[ℝ]) : ‖G y a‖ = |(R 0 y a.im).re| := by
    have h1 : G y a = ⟪(1 : ℍ[ℝ]), R 0 y (spatial a)⟫ • 1 := rfl
    rw [h1, norm_smul, norm_one, mul_one, spatial_apply]
    exact congrArg _ (inner_unit_left _).1
  have hd := hR.pos
  have h1 : ContinuousOn (fun y => ‖G y‖) {y | ‖x y‖ ≤ d / 2} := fun y hy => by
    have h2 := (hR.contMDiffAt he hσ.contMDiff.continuous (p := (0, y))
      (lt_of_le_of_lt hy (half_lt_self hd))).continuousAt.comp (f := fun y => ((0 : ℝ), y))
        (x := y) (by fun_prop)
    exact (continuousAt_const.clm_comp (h2.clm_comp continuousAt_const)).norm.continuousWithinAt
  have h2 : IsClosed {y | ‖x y‖ ≤ d / 2} := isClosed_le hx.norm continuous_const
  obtain ⟨m, hm, h3⟩ := (h1.preimage_isClosed_of_isClosed h2 (isClosed_Ici (a := ε))).isCompact
    |>.exists_forall_le' (f := fun y => ‖x y‖) (a := 0) hx.norm.continuousOn fun y hy =>
      norm_pos_iff.2 fun h0 => hε.not_ge (hy.2.trans ((G y).opNorm_le_bound le_rfl fun a => by
        rw [hG, re_apply_of_eq_zero hR hn hv hσ h0, Quaternion.re_im, abs_zero, zero_mul]))
  refine ⟨min (d / 2) m, by positivity, fun y hy a => ?_⟩
  obtain ⟨h4, h5⟩ := lt_min_iff.1 hy
  rw [← hG]
  refine (G y).le_of_opNorm_le (le_of_not_ge fun h6 => ?_) a
  exact absurd (h3 y ⟨h4.le, h6⟩) h5.not_ge

include he in
/-- Functions that are smooth near the zeros have bounded derivatives there. -/
private theorem exists_norm_pathDerivs_le [CompactSpace Y] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x) (hd : 0 < d) {F : Y → W}
    (hF : ∀ y, ‖x y‖ < d → ContMDiffAt (𝓡 3) 𝓘(ℝ, W) ∞ F y) (l : List (Fin 4)) :
    ∃ C, ∀ t y, ‖x y‖ < d / 3 → ‖pathDerivs e (fun _ => F) l t y‖ ≤ C := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => tubeCutoff (fun _ => x) d 0 y :=
    (contDiff_smoothTransition_norm hd).comp_contMDiff hx
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ fun y => tubeCutoff (fun _ => x) d 0 y • F y := fun y => by
    by_cases hy : ‖x y‖ < d
    · exact (h0 y).smul (hF y hy)
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hx.continuous.norm.continuousAt.eventually_const_lt
        (show 2 * d / 3 < ‖x y‖ by linarith)] with z hz
      rw [tubeCutoff_eq_zero hd hz.le, zero_smul]
  obtain ⟨C, hC⟩ := (hasBoundedDerivs_const (e := e) he h1).exists_norm_le l
  refine ⟨C, fun t y hy => le_trans (le_of_eq (congrArg norm ?_)) (hC t y)⟩
  refine (pathDerivs_congr (p := (t, y)) ?_ l).self_of_nhds
  filter_upwards [(hx.continuous.comp continuous_snd).norm.continuousAt.eventually_lt_const hy]
    with z hz
  rw [tubeCutoff_eq_one hd hz.le, one_smul]

/-- **A retraction at one time** to the zeros of a section that does not move gives a retraction
that keeps the time. -/
theorem IsRetraction.exists_static [CompactSpace Y] (hR : IsRetraction e (fun _ => x) d foot R)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : HasBoundedDerivs e fun _ => v₀)
    (hσ : IsTransverseSection he u (fun _ => v₀) fun _ => x) :
    ∃ d' ∈ Ioc 0 d, ∃ R' : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ],
      IsRetraction e (fun _ => x) d' (fun p => (p.1, (foot (0, p.2)).2)) R' := by
  obtain ⟨C, hC⟩ := hR.exists_norm_le
  obtain ⟨d', hd', h1⟩ := exists_abs_re_le hR hn hv hσ (ε := 1 / (2 * (|C| + 1))) (by positivity)
  have hd := hR.pos
  have hx' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x :=
    hσ.contMDiff.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hx := hx'.continuous
  have h2 {r : ℝ} (hr : r < min (d / 3) d') : r < d ∧ r < d' ∧ r < d / 3 := by
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hr
    exact ⟨by linarith, h4, h3⟩
  refine ⟨min (d / 3) d', ⟨by positivity, (min_le_left _ _).trans (by linarith)⟩,
    fun _ y => staticMap (R 0 y), ?_, ?_, fun p hp => hR.eq_zero (0, p.2) (h2 hp).1,
    fun p hp => ?_, fun p hp h => mfderiv_static hR hx (h2 hp).1 h, fun t y w h0 => ?_,
    fun l => ?_, ?_⟩
  · positivity
  · exact contMDiffOn_fst.prodMk (contMDiff_snd.comp_contMDiffOn (hR.contMDiffOn.comp
      (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun p hp => (h2 hp).1))
  · have h3 := congrArg Prod.snd (hR.eq_self (0, p.2) hp)
    exact Prod.ext rfl h3
  · have h3 : normalVector e (fun _ => x) t y w = normalVector e (fun _ => x) 0 y w :=
      Finset.sum_congr rfl fun k _ => by rw [pathDeriv_static t 0, ← pathDeriv_static 0 0]
    have h4 := Quaternion.re_add_im (normalVector e (fun _ => x) 0 y w)
    rw [re_normalVector_static, Quaternion.coe_zero, zero_add] at h4
    rw [staticMap_apply, h3, re_normalVector_static, h4, hR.apply_normalVector 0 y w h0,
      Quaternion.im_zero, Quaternion.coe_zero, add_zero]
  · obtain ⟨K, hK⟩ := exists_norm_pathDerivs_le (he := he) hx' hd (F := fun y => staticMap (R 0 y))
      (fun y hy => contMDiffAt_const.add (contMDiffAt_const.clm_comp
        (((hR.contMDiffAt he hσ.contMDiff.continuous (p := (0, y)) hy).comp y
          (contMDiffAt_const.prodMk contMDiffAt_id)).clm_comp contMDiffAt_const))) l
    exact ⟨K, fun t y hy => hK t y (h2 hy).2.2⟩
  · refine ⟨4 * (|C| + 1), fun t y hy h => ?_⟩
    have h3 := hC 0 y (h2 hy).1 h.im
    have h4 := h1 y (h2 hy).2.1 h
    rw [← pathDeriv_static t] at h3
    set q := staticMap (R 0 y) h with hq
    rw [staticMap_apply] at hq
    have h5 : |h.re| ≤ ‖q‖ := by
      have h6 := abs_real_inner_le_norm (unit 0) q
      rwa [(inner_unit_left q).1, norm_unit, one_mul, hq, Quaternion.re_add, Quaternion.re_coe,
        Quaternion.re_im, add_zero, ← hq] at h6
    have h6 : ‖R 0 y h.im‖ ≤ |(R 0 y h.im).re| + (‖q‖ + |h.re|) := by
      conv_lhs => rw [← Quaternion.re_add_im (R 0 y h.im), ← sub_eq_iff_eq_add'.2 hq]
      exact (norm_add_le _ _).trans (add_le_add (Quaternion.norm_coe _).le
        ((norm_sub_le _ _).trans_eq (congrArg _ (Quaternion.norm_coe _))))
    have h7 : ‖h‖ ≤ |h.re| + ‖h.im‖ := by
      conv_lhs => rw [← Quaternion.re_add_im h]
      exact (norm_add_le _ _).trans_eq (congrArg (· + _) (Quaternion.norm_coe _))
    have h8 : (|C| + 1) * |(R 0 y h.im).re| ≤ ‖h‖ / 2 := by
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
      field_simp
    have h9 := h3.trans (mul_le_mul (le_abs_self C) (add_le_add_left h6 _) (by positivity)
      (abs_nonneg C))
    have h10 := mul_le_mul_of_nonneg_left h5 (abs_nonneg C)
    have h11 := norm_nonneg (pathDeriv e (fun _ => x) t y h)
    linarith [abs_nonneg (R 0 y h.im).re, norm_nonneg q, mul_nonneg (abs_nonneg C) h11]

/-- **The zeros of a section that does not move** have a retraction that keeps the time. -/
theorem IsTransverseSection.exists_isRetraction_static [CompactSpace Y] [T2Space Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : HasBoundedDerivs e fun _ => v₀) (hv1 : ∀ y, v₀ y ⬝ᵥ v₀ y = 1)
    (hσ : IsTransverseSection he u (fun _ => v₀) fun _ => x) :
    ∃ (d : ℝ) (foot : Y → Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      IsRetraction e (fun _ => x) d (fun p => (p.1, foot p.2)) R := by
  obtain ⟨d, foot, R, hR⟩ := hσ.exists_isRetraction hn hn1 hv fun _ => hv1
  obtain ⟨d', -, R', hR'⟩ := hR.exists_static hn hv hσ
  exact ⟨d', fun y => (foot (0, y)).2, R', hR'⟩

end SeibergWitten.VortexSurface
