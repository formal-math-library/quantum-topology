/-
The levels of the incoming collar of an annulus in the plane are close to the unit circle.
-/
import Canon.Bordism.Circle
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The levels of a collar of the unit circle

Let `Θ` map a bordism `X` from the circle to the circle smoothly and injectively into the closed
unit disc, carrying the incoming circle to the unit circle by the identity.  The levels
`θ ↦ Θ (X.inCollar (t, e^{iθ}))` of the incoming collar are then, for all small `t > 0`, smooth
closed curves in the open unit disc which are as close to the unit circle as we please, together
with their velocity: they turn around any given point `a` of the open unit disc with the angle
`θ` and are transverse to the rays from `a`.

## Main results

* `Skein.KCF.contMDiffOn_halfLineMk_circleExp`: the coordinates `(t, θ) ↦ (t, e^{iθ})` of a
  collar of the circle are smooth on the closed half-plane `t ≥ 0`.
* `Skein.KCF.exists_forall_transverse_of_contDiffOn`: a family of closed curves of the plane,
  smooth on the closed half-plane of the parameters `(t, θ)`, `t ≥ 0`, which starts at the unit
  circle, turns around `a` and is transverse to the rays from `a` for all small `t`.
* `Skein.KCF.exists_forall_transverse_inCollar`: the levels of the incoming collar.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Skein.KCF

/-- The coordinates `(t, θ) ↦ (t, e^{iθ})` of a collar of the circle are smooth on the closed
half-plane `t ≥ 0`. -/
theorem contMDiffOn_halfLineMk_circleExp :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun p : ℝ × ℝ => ((Manifold.halfLineMk p.1, Circle.exp p.2) : EuclideanHalfSpace 1 × Circle))
      {p | 0 ≤ p.1} := by
  refine ContMDiffOn.prodMk ?_ (contMDiff_circleExp.comp contDiff_snd.contMDiff).contMDiffOn
  rw [Manifold.contMDiffOn_iff_halfLineCoord_comp]
  refine contDiff_fst.contMDiff.contMDiffOn.congr fun p hp => ?_
  rw [Manifold.halfLineCoord_mk_of_nonneg hp]

/-- **A family of closed curves starting at the unit circle.**  Let `Ψ (t, θ)` be smooth on the
closed half-plane `t ≥ 0`, of period `2π` in `θ`, with `Ψ (0, θ) = e^{iθ}`.  For `a` in the open
unit disc and `m < 1`, the curves `θ ↦ Ψ (t, θ)` have, for all small `t ≥ 0`, norm greater than
`m`, turn around `a` with the angle `θ`, and are transverse to the rays from `a`. -/
theorem exists_forall_transverse_of_contDiffOn {Ψ : ℝ × ℝ → ℂ}
    (hΨ : ContDiffOn ℝ ∞ Ψ {p | 0 ≤ p.1}) (hper : ∀ t θ, Ψ (t, θ + 2 * Real.pi) = Ψ (t, θ))
    (h0 : ∀ θ : ℝ, Ψ (0, θ) = Complex.exp (θ * Complex.I)) {a : ℂ} (ha : ‖a‖ < 1) {m : ℝ}
    (hm : m < 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t < t₀ → ∀ θ : ℝ,
      m < ‖Ψ (t, θ)‖ ∧ 0 < ((Ψ (t, θ) - a) * Complex.exp (-(θ * Complex.I))).re ∧
      0 < ((starRingEnd ℂ) (Ψ (t, θ) - a) * deriv (fun θ : ℝ => Ψ (t, θ)) θ).im := by
  set s : Set (ℝ × ℝ) := {p | 0 ≤ p.1} with hs
  have hsu : UniqueDiffOn ℝ s := by
    have h1 : s = Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      ext p
      simp [hs]
    rw [h1]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  -- the derivative in `θ`, continuous on the closed half-plane
  set D : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ Ψ s p ((0 : ℝ), (1 : ℝ)) with hD
  have hDc : ContinuousOn D s :=
    (hΨ.continuousOn_fderivWithin hsu (by simp)).clm_apply continuousOn_const
  have hderiv : ∀ t θ, 0 ≤ t → HasDerivAt (fun θ' : ℝ => Ψ (t, θ')) (D (t, θ)) θ := by
    intro t θ ht
    have h1 : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ s (t, θ)) s (t, θ) :=
      ((hΨ.differentiableOn (by simp)) (t, θ) ht).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun θ' : ℝ => (t, θ')) ((0 : ℝ), (1 : ℝ)) univ θ :=
      (HasDerivAt.prodMk (hasDerivAt_const θ t) (hasDerivAt_id θ)).hasDerivWithinAt
    exact hasDerivWithinAt_univ.1 (h1.comp_hasDerivWithinAt θ h2 fun θ' _ => ht)
  have hexp : ∀ θ : ℝ, Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 :=
    fun θ => by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnorm : ∀ θ : ℝ, ‖Complex.exp (-(θ * Complex.I))‖ = 1 := fun θ => by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hD0 : ∀ θ : ℝ, D (0, θ) = Complex.exp (θ * Complex.I) * Complex.I := by
    intro θ
    have h2 : HasDerivAt (fun θ' : ℝ => Ψ (0, θ')) (Complex.exp (θ * Complex.I) * Complex.I) θ := by
      have h3 : (fun θ' : ℝ => Ψ (0, θ')) = fun θ' : ℝ => Complex.exp (θ' * Complex.I) :=
        funext h0
      have h4 : HasDerivAt (fun θ' : ℝ => (θ' : ℂ) * Complex.I) Complex.I θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I
      rw [h3]
      exact h4.cexp
    exact (hderiv 0 θ le_rfl).unique h2
  have hDper : ∀ t θ, 0 ≤ t → D (t, θ + 2 * Real.pi) = D (t, θ) := by
    intro t θ ht
    have h2 : HasDerivAt (fun θ' : ℝ => Ψ (t, θ' + 2 * Real.pi)) (D (t, θ + 2 * Real.pi)) θ :=
      (hderiv t (θ + 2 * Real.pi) ht).comp_add_const θ (2 * Real.pi)
    have h3 : (fun θ' : ℝ => Ψ (t, θ' + 2 * Real.pi)) = fun θ' : ℝ => Ψ (t, θ') :=
      funext fun θ' => hper t θ'
    rw [h3] at h2
    exact h2.unique (hderiv t θ ht)
  -- near each point of the unit circle the three inequalities hold
  have hloc : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), θ), 0 ≤ z.1 →
      m < ‖Ψ z‖ ∧ 0 < ((Ψ z - a) * Complex.exp (-(z.2 * Complex.I))).re ∧
      0 < ((starRingEnd ℂ) (Ψ z - a) * D z).im := by
    intro θ _
    have hmem : ((0 : ℝ), θ) ∈ s := le_refl (0 : ℝ)
    have hΨc : ContinuousWithinAt Ψ s (0, θ) := hΨ.continuousOn _ hmem
    have e1 : ContinuousWithinAt (fun z : ℝ × ℝ => ‖Ψ z‖) s (0, θ) := hΨc.norm
    have e2 : ContinuousWithinAt
        (fun z : ℝ × ℝ => ((Ψ z - a) * Complex.exp (-(z.2 * Complex.I))).re) s (0, θ) := by
      refine Complex.continuous_re.continuousAt.comp_continuousWithinAt
        ((hΨc.sub continuousWithinAt_const).mul ?_)
      exact (by fun_prop :
        Continuous fun z : ℝ × ℝ => Complex.exp (-(z.2 * Complex.I))).continuousWithinAt
    have e3 : ContinuousWithinAt
        (fun z : ℝ × ℝ => ((starRingEnd ℂ) (Ψ z - a) * D z).im) s (0, θ) := by
      refine Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (ContinuousWithinAt.mul ?_ (hDc _ hmem))
      exact Complex.continuous_conj.continuousAt.comp_continuousWithinAt
        (hΨc.sub continuousWithinAt_const)
    have v1 : m < ‖Ψ (0, θ)‖ := by
      rw [h0, Complex.norm_exp_ofReal_mul_I]
      exact hm
    have v2 : 0 < ((Ψ (0, θ) - a) * Complex.exp (-(θ * Complex.I))).re := by
      have h1 : (Ψ (0, θ) - a) * Complex.exp (-(θ * Complex.I)) =
          1 - a * Complex.exp (-(θ * Complex.I)) := by
        rw [h0, sub_mul, hexp]
      have h2 : (a * Complex.exp (-(θ * Complex.I))).re ≤ ‖a‖ := by
        refine (Complex.re_le_norm _).trans_eq ?_
        rw [norm_mul, hnorm, mul_one]
      rw [h1, Complex.sub_re, Complex.one_re]
      linarith
    have v3 : 0 < ((starRingEnd ℂ) (Ψ (0, θ) - a) * D (0, θ)).im := by
      have hc : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
        rw [← Complex.exp_conj]
        simp
      have h1 : (starRingEnd ℂ) (Ψ (0, θ) - a) * D (0, θ) =
          (1 - (starRingEnd ℂ) a * Complex.exp (θ * Complex.I)) * Complex.I := by
        rw [h0, hD0, map_sub, hc, ← mul_assoc, sub_mul, mul_comm (Complex.exp (-(θ * Complex.I))),
          hexp]
      have h2 : ((starRingEnd ℂ) a * Complex.exp (θ * Complex.I)).re ≤ ‖a‖ := by
        refine (Complex.re_le_norm _).trans_eq ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_conj]
      rw [h1, Complex.mul_I_im, Complex.sub_re, Complex.one_re]
      linarith
    exact eventually_nhdsWithin_iff.1 ((e1.eventually (lt_mem_nhds v1)).and
      ((e2.eventually (lt_mem_nhds v2)).and (e3.eventually (lt_mem_nhds v3))))
  -- by compactness of a period, they hold for all small `t`
  obtain ⟨t₀, ht₀, hball⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t θ => 0 ≤ t → m < ‖Ψ (t, θ)‖ ∧
        0 < ((Ψ (t, θ) - a) * Complex.exp (-(θ * Complex.I))).re ∧
        0 < ((starRingEnd ℂ) (Ψ (t, θ) - a) * D (t, θ)).im) hloc)
  refine ⟨t₀, ht₀, fun t ht htt θ => ?_⟩
  have hP : Function.Periodic
      (fun θ' : ℝ => (Ψ (t, θ'), D (t, θ'), Complex.exp (-(θ' * Complex.I)))) (2 * Real.pi) := by
    intro θ'
    have h1 : Complex.exp (-(((θ' + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(θ' * Complex.I)) := by
      have h2 : -(((θ' + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          -(θ' * Complex.I) - 2 * Real.pi * Complex.I := by
        push_cast
        ring
      rw [h2, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    simp only [hper t θ', hDper t θ' ht, h1]
  obtain ⟨θ', hθ', heq⟩ := hP.exists_mem_Ico₀ Real.two_pi_pos θ
  simp only [Prod.mk.injEq] at heq
  have hdist : dist t 0 < t₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]
    exact htt
  have key := hball hdist θ' (Ico_subset_Icc_self hθ') ht
  rw [(hderiv t θ ht).deriv, heq.1, heq.2.1, heq.2.2]
  exact key

open BordismB Manifold in
/-- **The levels of the incoming collar are close to the unit circle.**  Let `Θ` be a smooth
injective map of an annulus `X` into the closed unit disc which carries the incoming circle to the
unit circle by the identity.  For `a` in the open unit disc and `m < 1`, the levels
`θ ↦ Θ (X.inCollar (t, e^{iθ}))` of the incoming collar, for all small `t > 0`, are smooth closed
curves in the open unit disc, of norm greater than `m`, which turn around `a` with the angle `θ`
and are transverse to the rays from `a`. -/
theorem exists_forall_transverse_inCollar (X : BordismB circle circle) {Θ : X.carrier → ℂ}
    (hΘ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Θ) (hinj : Function.Injective Θ) (hle : ∀ x, ‖Θ x‖ ≤ 1)
    (hin : ∀ w : Circle, Θ (X.inCollar (halfLineMk 0, w)) = w) {a : ℂ} (ha : ‖a‖ < 1) {m : ℝ}
    (hm : m < 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ContDiff ℝ ∞ (fun θ : ℝ => Θ (X.inCollar (halfLineMk t, Circle.exp θ))) ∧
      (∀ θ : ℝ, ‖Θ (X.inCollar (halfLineMk t, Circle.exp θ))‖ < 1) ∧
      (∀ θ : ℝ, m < ‖Θ (X.inCollar (halfLineMk t, Circle.exp θ))‖) ∧
      (∀ θ : ℝ, 0 < ((Θ (X.inCollar (halfLineMk t, Circle.exp θ)) - a) *
        Complex.exp (-(θ * Complex.I))).re) ∧
      ∀ θ : ℝ, 0 < ((starRingEnd ℂ) (Θ (X.inCollar (halfLineMk t, Circle.exp θ)) - a) *
        deriv (fun θ : ℝ => Θ (X.inCollar (halfLineMk t, Circle.exp θ))) θ).im := by
  have hcol : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ X.inCollar :=
    X.isLocalDiffeomorph_inCollar.contMDiff
  have hΨ : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => Θ (X.inCollar (halfLineMk p.1, Circle.exp p.2))) {p | 0 ≤ p.1} := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hΘ.comp hcol).comp_contMDiffOn contMDiffOn_halfLineMk_circleExp
  have hper : ∀ t θ : ℝ, Θ (X.inCollar (halfLineMk t, Circle.exp (θ + 2 * Real.pi))) =
      Θ (X.inCollar (halfLineMk t, Circle.exp θ)) := fun t θ => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hzero : ∀ θ : ℝ, Θ (X.inCollar (halfLineMk 0, Circle.exp θ)) =
      Complex.exp (θ * Complex.I) := fun θ => by
    rw [hin, Circle.coe_exp]
  obtain ⟨t₀, ht₀, h⟩ := exists_forall_transverse_of_contDiffOn hΨ hper hzero ha hm
  refine ⟨t₀, ht₀, fun t ht htt => ⟨?_, fun θ => ?_, fun θ => (h t ht.le htt θ).1,
    fun θ => (h t ht.le htt θ).2.1, fun θ => (h t ht.le htt θ).2.2⟩⟩
  · rw [← contMDiff_iff_contDiff]
    exact (hΘ.comp hcol).comp (contMDiff_const.prodMk contMDiff_circleExp)
  · refine lt_of_le_of_ne (hle _) fun h1 => ?_
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = Θ (X.inCollar (halfLineMk t, Circle.exp θ)) :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    have h2 := X.injective_inCollar (hinj (hw.symm.trans (hin w).symm))
    have h3 := congrArg halfLineCoord (Prod.ext_iff.1 h2).1
    rw [halfLineCoord_mk_of_nonneg ht.le, halfLineCoord_mk_of_nonneg le_rfl] at h3
    exact ht.ne' h3

end Skein.KCF
