/-
The second coordinate of a smooth family of plane curves near a cusp.
-/
import Canon.Lemmas.Reidemeister.Smooth.CuspFinger

/-!
# The second coordinate at a cusp

Near a nondegenerate cusp of a smooth family of plane curves `c u`, read the plane in the linear
coordinates `ξ x = ⟪v₂, x⟫` and `η x = planeDet v₂ x`, where `v₂` is the acceleration at the cusp.
The velocity of the second coordinate along the curve `c u`, times the determinant
`B = planeDet v₂ v₃` of the acceleration and the third derivative, is a smooth function `g u s` of
the time and the parameter which vanishes at the cusp together with its derivative in the
parameter, has positive second derivative in the parameter and nonzero derivative in the time.
So on one side of the time of the cusp the second coordinate is strictly monotone in a window of
the parameter, and at all times near the cusp it is strictly monotone away from the cusp and
almost monotone near it.

## Main results

* `Reidemeister.Smooth.exists_forall_pos_of_hasDerivAt_pos`: a function vanishing with its
  derivative at a point where its second derivative is positive is positive at the other points
  near it.
* `Reidemeister.Smooth.exists_cusp_monotone`: the second coordinate at a cusp.
-/

open scoped Topology ContDiff
open Set Filter
open Diagram (planeDet)

namespace Reidemeister.Smooth

/-- A function on the line which vanishes at a point together with its derivative, and whose
second derivative is positive there and continuous, is positive at the other points near it. -/
theorem exists_forall_pos_of_hasDerivAt_pos {φ φ₁ φ₂ : ℝ → ℝ} {t₀ : ℝ}
    (h1 : ∀ s, HasDerivAt φ (φ₁ s) s) (h2 : ∀ s, HasDerivAt φ₁ (φ₂ s) s)
    (hc : ContinuousAt φ₂ t₀) (h0 : φ t₀ = 0) (h10 : φ₁ t₀ = 0) (h20 : 0 < φ₂ t₀) :
    ∃ r > 0, ∀ s, |s - t₀| < r → s ≠ t₀ → 0 < φ s := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h20))
  have hpos2 : ∀ s ∈ Ioo (t₀ - r) (t₀ + r), 0 < φ₂ s := fun s hs =>
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hmono1 : StrictMonoOn φ₁ (Ioo (t₀ - r) (t₀ + r)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s _ => (h2 s).continuousAt.continuousWithinAt) fun s hs => by
        rw [interior_Ioo] at hs
        rw [(h2 s).deriv]
        exact hpos2 s hs
  have ht₀ : t₀ ∈ Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  have hright : StrictMonoOn φ (Ico t₀ (t₀ + r)) :=
    strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s hs => by
        rw [interior_Ico] at hs
        rw [(h1 s).deriv, ← h10]
        exact hmono1 ht₀ ⟨by linarith [hs.1], hs.2⟩ hs.1
  have hleft : StrictAntiOn φ (Ioc (t₀ - r) t₀) :=
    strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s hs => by
        rw [interior_Ioc] at hs
        rw [(h1 s).deriv, ← h10]
        exact hmono1 ⟨hs.1, by linarith [hs.2]⟩ ht₀ hs.2
  refine ⟨r, hr, fun s hs hne => ?_⟩
  rw [abs_lt] at hs
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← h0]
    exact hleft ⟨by linarith, h.le⟩ ⟨by linarith, le_rfl⟩ h
  · rw [← h0]
    exact hright ⟨le_rfl, by linarith⟩ ⟨h.le, by linarith⟩ h

/-- The derivative of a constant times the determinant of a fixed vector and a moving vector. -/
theorem hasDerivAt_const_mul_planeDet {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (B : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t => B * planeDet v (f t)) (B * planeDet v f') s := by
  have h := ((planeDetL v).hasFDerivAt.comp_hasDerivAt s hf).const_mul B
  simpa only [Function.comp_def, planeDetL_apply] using h

/-- (MONO) **The second coordinate at a cusp.**  Let `c u` be a jointly smooth family of plane
curves such that the velocity of `c e` vanishes at `t₀`, with `S = planeDet w v₂ ≠ 0` and
`B = planeDet v₂ v₃ ≠ 0` (`v₂` the acceleration, `v₃` the third derivative of `c e` at `t₀`, `w`
the time derivative of the velocity), and let `g u s = B * planeDet v₂ (deriv (c u) s)`, the
velocity of the second coordinate `η = planeDet v₂ ·` times `B`.  Then in a window
`|s - t₀| ≤ ρ₁` and for the times `u` near `e`: `g` is positive at the times with
`S * B * (u - e) ≤ 0`, except at the cusp itself; away from `t₀` it is bounded below by a
positive constant at all times near `e`; and it is bounded below by any negative constant at all
times near enough to `e`. -/
theorem exists_cusp_monotone {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ} (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∃ ρ₁ > 0, ∃ δ₁ > 0,
      (∀ u s, |u - e| < δ₁ → |s - t₀| ≤ ρ₁ →
        planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u - e) ≤ 0 →
        ¬ (u = e ∧ s = t₀) →
        0 < planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (deriv (c u) s)) ∧
      (∀ r > 0, ∃ δ > 0, ∃ m > 0, ∀ u s, |u - e| < δ → r ≤ |s - t₀| → |s - t₀| ≤ ρ₁ →
        m ≤ planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (deriv (c u) s)) ∧
      ∀ κ > 0, ∃ δ > 0, ∀ u s, |u - e| < δ → |s - t₀| ≤ ρ₁ →
        -κ < planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (deriv (c u) s) := by
  obtain ⟨L, hL, hLab⟩ := hasFDerivAt_deriv_family hc e t₀
  set v₂ := iteratedDeriv 2 (c e) t₀ with hv₂
  set v₃ := iteratedDeriv 3 (c e) t₀ with hv₃
  set w := deriv (fun u => deriv (c u) t₀) e with hw
  set S := planeDet w v₂ with hS
  set B := planeDet v₂ v₃ with hB
  have hcc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 := hc
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (c p.1) p.2 := contDiff_deriv_snd hcc
  have hce : ContDiff ℝ ∞ (c e) := hcc.comp (contDiff_const.prodMk contDiff_id)
  -- the function of the time and the parameter
  set G : ℝ × ℝ → ℝ := fun p => B * planeDet v₂ (deriv (c p.1) p.2) with hGdef
  have hGL : G = fun p => B * planeDetL v₂ (deriv (c p.1) p.2) := by
    funext p
    rw [planeDetL_apply]
  have hG : ContDiff ℝ ∞ G := by
    rw [hGL]
    exact contDiff_const.mul ((planeDetL v₂).contDiff.comp hV)
  -- its derivative in the time at the cusp
  set k : ℝ := -(S * B) with hk
  have hk0 : k ≠ 0 := neg_ne_zero.2 (mul_ne_zero hnd hcusp)
  have hGD : fderiv ℝ G (e, t₀) (1, 0) = k := by
    have h1 : HasFDerivAt G (B • (planeDetL v₂).comp L) (e, t₀) := by
      rw [hGL]
      exact ((planeDetL v₂).hasFDerivAt.comp _ hL).const_mul B
    rw [h1.fderiv, smul_apply, ContinuousLinearMap.comp_apply, hLab,
      planeDetL_apply, hk, hS, hB]
    simp only [planeDet, one_smul, zero_smul, add_zero, smul_eq_mul]
    ring
  -- the function on the curve of the cusp
  have hφ1 : ∀ s, HasDerivAt (fun s => G (e, s)) (B * planeDet v₂ (iteratedDeriv 2 (c e) s)) s := by
    intro s
    have h1 : HasDerivAt (fun t => deriv (c e) t) (iteratedDeriv 2 (c e) s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h2 : ContDiff ℝ ∞ fun t => deriv (c e) t :=
        hV.comp (contDiff_const.prodMk contDiff_id)
      exact (h2.differentiable (by simp) s).hasDerivAt
    exact hasDerivAt_const_mul_planeDet B v₂ h1
  have hφ2 : ∀ s, HasDerivAt (fun s => B * planeDet v₂ (iteratedDeriv 2 (c e) s))
      (B * planeDet v₂ (iteratedDeriv 3 (c e) s)) s := by
    intro s
    have h1 : HasDerivAt (iteratedDeriv 2 (c e)) (iteratedDeriv 3 (c e) s) s := by
      have h3 : iteratedDeriv 3 (c e) = deriv (iteratedDeriv 2 (c e)) := iteratedDeriv_succ
      rw [h3]
      exact (hce.differentiable_iteratedDeriv 2 (by norm_cast) s).hasDerivAt
    exact hasDerivAt_const_mul_planeDet B v₂ h1
  have hφ2c : ContinuousAt (fun s => B * planeDet v₂ (iteratedDeriv 3 (c e) s)) t₀ := by
    have h1 : (fun s => B * planeDet v₂ (iteratedDeriv 3 (c e) s)) =
        fun s => B * planeDetL v₂ (iteratedDeriv 3 (c e) s) := by
      funext s
      rw [planeDetL_apply]
    rw [h1]
    exact (continuous_const.mul ((planeDetL v₂).continuous.comp
      (hce.continuous_iteratedDeriv 3 (by norm_cast)))).continuousAt
  have hG0 : G (e, t₀) = 0 := by
    simp only [hGdef, h0]
    simp [planeDet]
  have hG10 : B * planeDet v₂ (iteratedDeriv 2 (c e) t₀) = 0 := by
    rw [← hv₂]
    simp [planeDet, mul_comm]
  have hG20 : 0 < B * planeDet v₂ (iteratedDeriv 3 (c e) t₀) := by
    rw [← hv₃, ← hB]
    exact mul_self_pos.2 hcusp
  obtain ⟨r₀, hr₀, hline⟩ := exists_forall_pos_of_hasDerivAt_pos hφ1 hφ2 hφ2c hG0 hG10 hG20
  have hline0 : ∀ s, |s - t₀| < r₀ → 0 ≤ G (e, s) := by
    intro s hs
    by_cases hst : s = t₀
    · rw [hst, hG0]
    · exact (hline s hs hst).le
  -- the derivative in the time near the cusp
  have hDc : Continuous fun p : ℝ × ℝ => k * fderiv ℝ G p (1, 0) :=
    continuous_const.mul ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hDev : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ), 0 < k * fderiv ℝ G p (1, 0) := by
    refine hDc.continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < k * fderiv ℝ G (e, t₀) (1, 0)
    rw [hGD]
    exact mul_self_pos.2 hk0
  obtain ⟨r₁, hr₁, hD⟩ := exists_forall_abs_lt_of_eventually hDev
  -- the mean value theorem in the time
  have hmvt : ∀ u s, ∃ z : ℝ × ℝ, |z.1 - e| ≤ |u - e| ∧ z.2 = s ∧
      G (u, s) - G (e, s) = (u - e) * fderiv ℝ G z (1, 0) := by
    intro u s
    obtain ⟨z, hz, hzeq⟩ := domain_mvt (f := G) (f' := fderiv ℝ G) (s := univ) (x := (e, s))
      (y := (u, s))
      (fun x _ => ((hG.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt) convex_univ
      (mem_univ _) (mem_univ _)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine ⟨a • ((e, s) : ℝ × ℝ) + b • ((u, s) : ℝ × ℝ), ?_, ?_, ?_⟩
    · have h1 : (a • ((e, s) : ℝ × ℝ) + b • ((u, s) : ℝ × ℝ)).1 - e = b * (u - e) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        have : a = 1 - b := by linarith
        rw [this]
        ring
      rw [h1, abs_mul, abs_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      exact mul_le_of_le_one_left (abs_nonneg _) hb1
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
    · rw [hzeq]
      have h2 : ((u, s) : ℝ × ℝ) - (e, s) = (u - e) • ((1 : ℝ), (0 : ℝ)) := by
        simp
      rw [h2, map_smul, smul_eq_mul]
  -- the window
  set r := min r₀ r₁ with hr
  have hrpos : 0 < r := lt_min hr₀ hr₁
  have hline' : ∀ s, |s - t₀| ≤ r / 2 → 0 ≤ G (e, s) := fun s hs =>
    hline0 s (lt_of_le_of_lt hs (by linarith [min_le_left r₀ r₁]))
  -- uniform continuity on the window
  have hU : ∀ ε > 0, ∃ δ > 0, ∀ u s, |u - e| < δ → |s - t₀| ≤ r / 2 →
      |G (u, s) - G (e, s)| < ε := by
    intro ε hε
    have hK : IsCompact (Icc (e - 1) (e + 1) ×ˢ Icc (t₀ - r / 2) (t₀ + r / 2)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hG.continuous.continuousOn) ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun u s hu hs => ?_⟩
    have hs' : s ∈ Icc (t₀ - r / 2) (t₀ + r / 2) := by
      rw [abs_le] at hs
      constructor <;> linarith
    have hu1 := (lt_min_iff.1 hu).2
    have hu' : u ∈ Icc (e - 1) (e + 1) := by
      rw [abs_lt] at hu1
      constructor <;> linarith
    have he' : e ∈ Icc (e - 1) (e + 1) := ⟨by linarith, by linarith⟩
    have hdist : dist ((u, s) : ℝ × ℝ) (e, s) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self]
      exact max_lt (lt_min_iff.1 hu).1 hδ
    have h3 := h (u, s) ⟨hu', hs'⟩ (e, s) ⟨he', hs'⟩ hdist
    rwa [Real.dist_eq] at h3
  refine ⟨r / 2, by positivity, r, hrpos, ?_, ?_, ?_⟩
  · -- positivity on one side of the time of the cusp
    intro u s hu hs hSB hne
    obtain ⟨z, hz1, hz2, hzeq⟩ := hmvt u s
    have hsr : |s - t₀| < r := lt_of_le_of_lt hs (by linarith)
    have hkD : 0 < k * fderiv ℝ G z (1, 0) := by
      refine hD z.1 z.2 (lt_of_le_of_lt hz1 (lt_of_lt_of_le hu (min_le_right _ _))) ?_
      rw [hz2]
      exact lt_of_lt_of_le hsr (min_le_right _ _)
    have hkue : 0 ≤ k * (u - e) := by
      rw [hk]
      linarith
    show 0 < G (u, s)
    by_cases hst : s = t₀
    · have hue : u ≠ e := fun h => hne ⟨h, hst⟩
      have hkue' : 0 < k * (u - e) :=
        lt_of_le_of_ne hkue (Ne.symm (mul_ne_zero hk0 (sub_ne_zero.2 hue)))
      have h5 := mul_pos hkue' hkD
      have h6 : 0 < (u - e) * fderiv ℝ G z (1, 0) := by
        by_contra hcon
        have h7 := mul_nonneg (sq_nonneg k) (not_lt.1 hcon |> neg_nonneg.2)
        nlinarith
      have h8 : G (e, s) = 0 := by rw [hst, hG0]
      linarith
    · have h5 := mul_nonneg hkue hkD.le
      have h6 : 0 ≤ (u - e) * fderiv ℝ G z (1, 0) := by
        by_contra hcon
        have h7 := mul_pos (sq_pos_of_pos (abs_pos.2 hk0)) (neg_pos.2 (not_le.1 hcon))
        rw [sq_abs] at h7
        nlinarith
      have h8 : 0 < G (e, s) := hline s (lt_of_lt_of_le hsr (min_le_left _ _)) hst
      linarith
  · -- a positive lower bound away from the cusp
    intro r' hr'
    by_cases hne : ∃ s, r' ≤ |s - t₀| ∧ |s - t₀| ≤ r / 2
    · have hKc : IsCompact {s : ℝ | r' ≤ |s - t₀| ∧ |s - t₀| ≤ r / 2} := by
        refine (isCompact_Icc (a := t₀ - r / 2) (b := t₀ + r / 2)).of_isClosed_subset ?_ ?_
        · exact (isClosed_le continuous_const
            (continuous_abs.comp (continuous_id.sub continuous_const))).inter
              (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
                continuous_const)
        · intro s hs
          have := abs_le.1 hs.2
          constructor <;> linarith [this.1, this.2]
      obtain ⟨s₀, hs₀, hmin⟩ := hKc.exists_isMinOn hne
        (f := fun s => G (e, s)) (fun s _ => (hφ1 s).continuousAt.continuousWithinAt)
      have hs₀t : s₀ ≠ t₀ := by
        intro h
        have := hs₀.1
        rw [h, sub_self, abs_zero] at this
        linarith
      have hm₀ : 0 < G (e, s₀) :=
        hline s₀ (lt_of_le_of_lt hs₀.2 (by linarith [min_le_left r₀ r₁])) hs₀t
      obtain ⟨δ, hδ, h⟩ := hU (G (e, s₀) / 2) (by positivity)
      refine ⟨δ, hδ, G (e, s₀) / 2, by positivity, fun u s hu hrs hs => ?_⟩
      have h1 := abs_lt.1 (h u s hu hs)
      have h2 : G (e, s₀) ≤ G (e, s) := hmin (show s ∈ {s : ℝ | r' ≤ |s - t₀| ∧ |s - t₀| ≤ r / 2}
        from ⟨hrs, hs⟩)
      show G (e, s₀) / 2 ≤ G (u, s)
      linarith [h1.1]
    · exact ⟨1, one_pos, 1, one_pos, fun u s _ hrs hs => absurd ⟨s, hrs, hs⟩ hne⟩
  · -- almost positivity near the cusp
    intro κ hκ
    obtain ⟨δ, hδ, h⟩ := hU κ hκ
    refine ⟨δ, hδ, fun u s hu hs => ?_⟩
    have h1 := abs_lt.1 (h u s hu hs)
    have h2 := hline' s hs
    show -κ < G (u, s)
    linarith [h1.1]

end Reidemeister.Smooth
