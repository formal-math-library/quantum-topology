/-
Small pushes of a closed curve with transversal double points are embedded.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.LocalInjective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Small pushes of a singular closed curve

Let `κ` be a `2π`-periodic curve in Euclidean 3-space with non-zero velocity, and let `E u` be
periodic fields along it, depending on a parameter `u ∈ [0, 1]`, such that at every double point
`κ a = κ b` the two velocities and `E u a - E u b` are linearly independent.  Then for all small
`s > 0` and all `u ∈ [0, 1]` the curve `κ + s • E u` is injective on a period
(`SelfLinkingOrder.exists_pos_forall_exp_eq`).

Likewise, let `σ` be a field along the curve, normal to the velocity `τ`, and let `G u` be fields
such that at every zero of `σ` the vectors `τ`, `σ'`, `G u` are linearly independent.  Then for all
small `s > 0` the field `σ + s • G u` is nowhere a multiple of `τ + s • E' u`
(`SelfLinkingOrder.exists_pos_forall_linearIndependent`).
-/

open Filter Topology Set
open scoped InnerProductSpace

namespace SelfLinkingOrder

/-- For all small `s > 0` and all `u ∈ [0, 1]`, the curve `κ + s • E u` passes only once through
each of its points in a period, if at each double point of `κ` the velocities of the two branches
and the difference of the values of `E u` are linearly independent. -/
theorem exists_pos_forall_exp_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {E : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ 1 κ)
    (hκp : Function.Periodic κ (2 * Real.pi)) (hκ0 : ∀ t, deriv κ t ≠ 0) (hE : ContDiff ℝ 1 E)
    (hEp : ∀ u, Function.Periodic (fun t => E (u, t)) (2 * Real.pi))
    (hdbl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b, Circle.exp a ≠ Circle.exp b → κ a = κ b →
      ∀ x y c : ℝ, x • deriv κ a + y • deriv κ b + c • (E (u, a) - E (u, b)) = 0 →
        x = 0 ∧ y = 0 ∧ c = 0) :
    ∃ s₀ > 0, ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-Real.pi) Real.pi,
      ∀ t' ∈ Icc (-Real.pi) Real.pi, κ t + s • E (u, t) = κ t' + s • E (u, t') →
        Circle.exp t = Circle.exp t' := by
  have hκc : Continuous κ := hκ.continuous
  have hEc : Continuous E := hE.continuous
  have hκs : ∀ t, HasStrictFDerivAt κ (ContinuousLinearMap.toSpanSingleton ℝ (deriv κ t)) t :=
    fun t => (ContDiffAt.hasStrictDerivAt hκ.contDiffAt one_ne_zero).hasStrictFDerivAt
  have hloc : ∀ x ∈ Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), x), 0 < p.1 →
        κ p.2.1 + p.1 • E (p.2.2.2, p.2.1) = κ p.2.2.1 + p.1 • E (p.2.2.2, p.2.2.1) →
        Circle.exp p.2.1 = Circle.exp p.2.2.1 := by
    rintro ⟨t₀, t₀', u₀⟩ ⟨-, -, hu₀⟩
    simp only at hu₀
    by_cases hexp : Circle.exp t₀ = Circle.exp t₀'
    · -- near a point of the diagonal
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hexp
      have hΨ : ContDiff ℝ 1 fun x : ℝ × ℝ => E (x.2, x.1) :=
        hE.comp (contDiff_snd.prodMk contDiff_fst)
      obtain ⟨U, hU, hinj⟩ := exists_forall_eq_of_add_smul_eq
        (Φ := fun x : ℝ × ℝ => κ x.1) (Ψ := fun x : ℝ × ℝ => E (x.2, x.1))
        (x₀ := (t₀' + m * (2 * Real.pi), u₀))
        ((hκs _).comp (t₀' + m * (2 * Real.pi), u₀) hasStrictFDerivAt_fst)
        (ContDiffAt.hasStrictFDerivAt hΨ.contDiffAt one_ne_zero)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (by
          rintro c ⟨v, w⟩ h1 h2
          simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h2
          obtain ⟨rfl, rfl⟩ := h2
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.toSpanSingleton_apply, zero_smul, add_zero] at h1
          rcases smul_eq_zero.1 h1 with h | h
          · exact ⟨rfl, by rw [h]; rfl⟩
          · exact absurd h (hκ0 _))
      have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.2))
          ((0 : ℝ), t₀' + m * (2 * Real.pi), t₀', u₀) := by fun_prop
      have hc2 : ContinuousAt
          (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1 + m * (2 * Real.pi), p.2.2.2))
          ((0 : ℝ), t₀' + m * (2 * Real.pi), t₀', u₀) := by fun_prop
      filter_upwards [hc1.preimage_mem_nhds hU, hc2.preimage_mem_nhds hU] with p hp1 hp2 _ heq
      have e1 : κ (p.2.2.1 + m * (2 * Real.pi)) = κ p.2.2.1 := (hκp.int_mul m) p.2.2.1
      have e2 : E (p.2.2.2, p.2.2.1 + m * (2 * Real.pi)) = E (p.2.2.2, p.2.2.1) :=
        (hEp p.2.2.2).int_mul m p.2.2.1
      have key := hinj _ hp1 _ hp2 (by
        simp only
        rw [heq, e1, e2]) rfl
      exact Circle.exp_eq_exp.2 ⟨m, congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) key⟩
    · by_cases hκe : κ t₀ = κ t₀'
      · -- near a double point
        have hΨ : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => E (x.2.2, x.1) - E (x.2.2, x.2.1) :=
          (hE.comp (contDiff_snd.snd.prodMk contDiff_fst)).sub
            (hE.comp (contDiff_snd.snd.prodMk contDiff_snd.fst))
        obtain ⟨U, hU, hinj⟩ := exists_forall_eq_of_add_smul_eq
          (Φ := fun x : ℝ × ℝ × ℝ => κ x.1 - κ x.2.1)
          (Ψ := fun x : ℝ × ℝ × ℝ => E (x.2.2, x.1) - E (x.2.2, x.2.1))
          (x₀ := (t₀, t₀', u₀))
          (((hκs _).comp (t₀, t₀', u₀) hasStrictFDerivAt_fst).sub
            ((hκs _).comp (t₀, t₀', u₀) (hasStrictFDerivAt_fst.comp (t₀, t₀', u₀)
              hasStrictFDerivAt_snd)))
          (ContDiffAt.hasStrictFDerivAt hΨ.contDiffAt one_ne_zero)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
          (by
            rintro c ⟨v, v', w⟩ h1 h2
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h2
            subst h2
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_snd',
              sub_apply] at h1
            obtain ⟨h3, h4, h5⟩ := hdbl u₀ hu₀ t₀ t₀' hexp hκe v (-v') c (by
              rw [neg_smul, ← sub_eq_add_neg]
              exact h1)
            rw [h3, neg_eq_zero.1 h4, h5]
            exact ⟨rfl, rfl⟩)
        have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => p) ((0 : ℝ), t₀, t₀', u₀) :=
          continuousAt_id
        have hc2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => ((0 : ℝ), t₀, t₀', p.2.2.2))
            ((0 : ℝ), t₀, t₀', u₀) := by fun_prop
        filter_upwards [hc1.preimage_mem_nhds hU, hc2.preimage_mem_nhds hU] with p hp1 hp2 hs heq
        have key := hinj _ hp1 _ hp2 (by
          simp only
          rw [hκe, sub_self, zero_smul, add_zero, smul_sub]
          rw [← sub_eq_zero] at heq
          rw [← heq]
          abel) rfl
        exact absurd (congrArg Prod.fst key) hs.ne'
      · -- away from the double points
        have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
            κ p.2.1 + p.1 • E (p.2.2.2, p.2.1) - (κ p.2.2.1 + p.1 • E (p.2.2.2, p.2.2.1)))
            ((0 : ℝ), t₀, t₀', u₀) := by fun_prop
        filter_upwards [hc.eventually_ne (y := 0) (by
          simpa [sub_eq_zero] using hκe)] with p hp _ heq
        exact absurd (sub_eq_zero.2 heq) hp
  have hcomp : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hcomp.eventually_forall_of_forall_eventually (P := fun s x => 0 < s →
      κ x.1 + s • E (x.2.2, x.1) = κ x.2.1 + s • E (x.2.2, x.2.1) →
      Circle.exp x.1 = Circle.exp x.2.1) hloc)
  refine ⟨ε / 2, by positivity, fun s hs u hu t ht t' ht' heq => ?_⟩
  have hdist : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2]
  exact hball hdist (t, t', u) ⟨ht, ht', hu⟩ hs.1 heq

/-- For all small `s > 0` and all `u ∈ [0, 1]`, the field `σ + s • G u` is nowhere a multiple of
the field `τ + s • E' u`, if `σ` is normal to the nowhere zero field `τ` and at each zero of `σ` the
vectors `τ`, `σ'`, `G u` are linearly independent. -/
theorem exists_pos_forall_linearIndependent {τ σ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {E' G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hτ : ContDiff ℝ 1 τ) (hσ : ContDiff ℝ 1 σ) (hτ0 : ∀ t, τ t ≠ 0)
    (hσn : ∀ t, ⟪σ t, τ t⟫_ℝ = 0) (hE' : ContDiff ℝ 1 E') (hG : ContDiff ℝ 1 G)
    (hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, σ t = 0 →
      ∀ x y c : ℝ, x • τ t + y • deriv σ t + c • G (u, t) = 0 → x = 0 ∧ y = 0 ∧ c = 0) :
    ∃ s₀ > 0, ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-Real.pi) Real.pi,
      LinearIndependent ℝ ![τ t + s • E' (u, t), σ t + s • G (u, t)] := by
  have hτc : Continuous τ := hτ.continuous
  have hσc : Continuous σ := hσ.continuous
  have hE'c : Continuous E' := hE'.continuous
  have hGc : Continuous G := hG.continuous
  have hτs : ∀ t, HasStrictFDerivAt τ (ContinuousLinearMap.toSpanSingleton ℝ (deriv τ t)) t :=
    fun t => (ContDiffAt.hasStrictDerivAt hτ.contDiffAt one_ne_zero).hasStrictFDerivAt
  have hσs : ∀ t, HasStrictFDerivAt σ (ContinuousLinearMap.toSpanSingleton ℝ (deriv σ t)) t :=
    fun t => (ContDiffAt.hasStrictDerivAt hσ.contDiffAt one_ne_zero).hasStrictFDerivAt
  have hPc : Continuous fun p : ℝ × ℝ × ℝ => τ p.2.1 + p.1 • E' (p.2.2, p.2.1) := by fun_prop
  have hQc : Continuous fun p : ℝ × ℝ × ℝ => σ p.2.1 + p.1 • G (p.2.2, p.2.1) := by fun_prop
  have hloc : ∀ x ∈ Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), x), 0 < p.1 →
        LinearIndependent ℝ ![τ p.2.1 + p.1 • E' (p.2.2, p.2.1),
          σ p.2.1 + p.1 • G (p.2.2, p.2.1)] := by
    rintro ⟨t₀, u₀⟩ ⟨-, hu₀⟩
    simp only at hu₀
    have hP0 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), t₀, u₀),
        τ p.2.1 + p.1 • E' (p.2.2, p.2.1) ≠ 0 :=
      hPc.continuousAt.eventually_ne (by simpa using hτ0 t₀)
    by_cases hσ0 : σ t₀ = 0
    · -- near a zero of the field
      have hΨ : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => G (x.2.1, x.1) - x.2.2 • E' (x.2.1, x.1) :=
        (hG.comp (contDiff_snd.fst.prodMk contDiff_fst)).sub
          (contDiff_snd.snd.smul (hE'.comp (contDiff_snd.fst.prodMk contDiff_fst)))
      obtain ⟨U, hU, hinj⟩ := exists_forall_eq_of_add_smul_eq
        (Φ := fun x : ℝ × ℝ × ℝ => σ x.1 - x.2.2 • τ x.1)
        (Ψ := fun x : ℝ × ℝ × ℝ => G (x.2.1, x.1) - x.2.2 • E' (x.2.1, x.1))
        (x₀ := (t₀, u₀, 0))
        (((hσs _).comp (t₀, u₀, (0 : ℝ)) hasStrictFDerivAt_fst).sub
          (HasStrictFDerivAt.smul (c := fun x : ℝ × ℝ × ℝ => x.2.2)
            (f := fun x : ℝ × ℝ × ℝ => τ x.1)
            (hasStrictFDerivAt_snd.comp (t₀, u₀, (0 : ℝ)) hasStrictFDerivAt_snd)
            ((hτs _).comp (t₀, u₀, (0 : ℝ)) hasStrictFDerivAt_fst)))
        (ContDiffAt.hasStrictFDerivAt hΨ.contDiffAt one_ne_zero)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
        (by
          rintro c ⟨v, w, l⟩ h1 h2
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
            ContinuousLinearMap.coe_fst'] at h2
          subst h2
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_snd',
            sub_apply, ContinuousLinearMap.smulRight_apply, zero_smul, zero_add,
            sub_zero] at h1
          obtain ⟨h3, h4, h5⟩ := hzero u₀ hu₀ t₀ hσ0 (-l) v c (by
            rw [neg_smul, ← h1]
            abel)
          rw [neg_eq_zero.1 h3, h4, h5]
          exact ⟨rfl, rfl⟩)
      have hlam : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          ⟪σ p.2.1 + p.1 • G (p.2.2, p.2.1), τ p.2.1 + p.1 • E' (p.2.2, p.2.1)⟫_ℝ /
            ⟪τ p.2.1 + p.1 • E' (p.2.2, p.2.1), τ p.2.1 + p.1 • E' (p.2.2, p.2.1)⟫_ℝ)
          ((0 : ℝ), t₀, u₀) :=
        (hQc.inner hPc).continuousAt.div (hPc.inner hPc).continuousAt
          (by simpa using hτ0 t₀)
      have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2,
          ⟪σ p.2.1 + p.1 • G (p.2.2, p.2.1), τ p.2.1 + p.1 • E' (p.2.2, p.2.1)⟫_ℝ /
            ⟪τ p.2.1 + p.1 • E' (p.2.2, p.2.1), τ p.2.1 + p.1 • E' (p.2.2, p.2.1)⟫_ℝ))
          ((0 : ℝ), t₀, u₀) :=
        continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk (continuousAt_snd.snd.prodMk hlam))
      have hc2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => ((0 : ℝ), t₀, p.2.2, (0 : ℝ)))
          ((0 : ℝ), t₀, u₀) := by fun_prop
      filter_upwards [hP0, hc1.preimage_mem_nhds (by simpa [hσ0] using hU),
        hc2.preimage_mem_nhds hU] with p hp hp1 hp2 hs
      rw [LinearIndependent.pair_iff' hp]
      intro a ha
      have hlam' : ⟪σ p.2.1 + p.1 • G (p.2.2, p.2.1), τ p.2.1 + p.1 • E' (p.2.2, p.2.1)⟫_ℝ /
          ⟪τ p.2.1 + p.1 • E' (p.2.2, p.2.1), τ p.2.1 + p.1 • E' (p.2.2, p.2.1)⟫_ℝ = a := by
        rw [← ha, real_inner_smul_left, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 hp)]
      have key := hinj _ hp1 _ hp2 (by
        simp only
        rw [hlam', hσ0, zero_smul, zero_smul, sub_zero, add_zero]
        have : σ p.2.1 - a • τ p.2.1 + p.1 • (G (p.2.2, p.2.1) - a • E' (p.2.2, p.2.1)) =
            σ p.2.1 + p.1 • G (p.2.2, p.2.1) - a • (τ p.2.1 + p.1 • E' (p.2.2, p.2.1)) := by
          rw [smul_sub, smul_add, smul_comm p.1 a]
          abel
        rw [this, ha, sub_self]) rfl
      exact absurd (congrArg Prod.fst key) hs.ne'
    · -- away from the zeros
      have hgram : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          ⟪τ p.2.1 + p.1 • E' (p.2.2, p.2.1), τ p.2.1 + p.1 • E' (p.2.2, p.2.1)⟫_ℝ *
            ⟪σ p.2.1 + p.1 • G (p.2.2, p.2.1), σ p.2.1 + p.1 • G (p.2.2, p.2.1)⟫_ℝ -
            ⟪τ p.2.1 + p.1 • E' (p.2.2, p.2.1), σ p.2.1 + p.1 • G (p.2.2, p.2.1)⟫_ℝ ^ 2)
          ((0 : ℝ), t₀, u₀) :=
        (((hPc.inner hPc).mul (hQc.inner hQc)).sub ((hPc.inner hQc).pow 2)).continuousAt
      filter_upwards [hP0, hgram.eventually_ne (y := 0) (by
        simp only [zero_smul, add_zero]
        rw [real_inner_comm (σ t₀) (τ t₀), hσn t₀]
        simpa using ⟨hτ0 t₀, hσ0⟩)] with p hp hg _
      rw [LinearIndependent.pair_iff' hp]
      intro a ha
      apply hg
      rw [← ha, real_inner_smul_left, real_inner_smul_right]
      ring
  have hcomp : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hcomp.eventually_forall_of_forall_eventually (P := fun s x => 0 < s →
      LinearIndependent ℝ ![τ x.1 + s • E' (x.2, x.1), σ x.1 + s • G (x.2, x.1)]) hloc)
  refine ⟨ε / 2, by positivity, fun s hs u hu t ht => ?_⟩
  have hdist : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2]
  exact hball hdist (t, u) ⟨ht, hu⟩ hs.1

end SelfLinkingOrder
