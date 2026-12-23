import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Thin annuli along a deformed field

A family `G ε v` of closed curves that starts at `ε = 0`, for every `v` of the unit interval, on one
embedded closed curve and leaves it in a transverse direction embeds a thin annulus for each `v`,
with a width that does not depend on `v`.

## Main results

* `Canon.CurveShift.eventually_forall`
* `Canon.CurveShift.eventually_linearIndependent`
* `Canon.CurveShift.eventually_injective`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.CurveShift

/-- A property that is periodic in the parameter and holds near the whole unshifted family holds
for all small shifts. -/
lemma eventually_forall {P : ℝ → ℝ → ℝ → Prop} (hper : ∀ ε v, Periodic (P ε v) 1)
    (h : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, v, t), P q.1 q.2.1 q.2.2) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, P ε v t := by
  filter_upwards [(isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (P := fun ε q => P ε q.1 q.2)
    fun q hq => h q.1 hq.1 q.2] with ε hε v hv t
  have e := (hper ε v).sub_int_mul_eq ⌊t⌋ (x := t)
  rw [mul_one, Int.self_sub_floor] at e
  exact e ▸ hε (v, Int.fract t) ⟨hv, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {G D : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
  (hG : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2)
  (hGd : ∀ ε v t, HasDerivAt (fun x => G x v t) (D ε v t) ε)
  (hG0 : ∀ v t, G 0 v t = γ t) (hper : ∀ ε v, Periodic (G ε v) 1)
  (hind : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![deriv γ t, D 0 v t])

include hG

private lemma hasDerivAt_param (ε v t : ℝ) : HasDerivAt (G ε v)
    (fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (ε, v, t) (0, 0, 1)) t := by
  have hd := (hG.differentiable (by simp) (ε, v, t)).hasFDerivAt
  exact hd.comp_hasDerivAt t
    ((hasDerivAt_const t ε).prodMk ((hasDerivAt_const t v).prodMk (hasDerivAt_id' t)))

include hGd

private lemma shift_eq_fderiv (ε v t : ℝ) :
    D ε v t = fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (ε, v, t) (1, 0, 0) := by
  have hd := (hG.differentiable (by simp) (ε, v, t)).hasFDerivAt
  have h : HasDerivAt (fun x => G x v t)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (ε, v, t) (1, 0, 0)) ε :=
    hd.comp_hasDerivAt_of_eq ε
      ((hasDerivAt_id' ε).prodMk ((hasDerivAt_const ε v).prodMk (hasDerivAt_const ε t))) rfl
  exact (hGd ε v t).unique h

include hG0 hper hind

/-- Small shifts have velocities independent of the direction of shifting. -/
lemma eventually_linearIndependent : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ t,
    LinearIndependent ℝ ![deriv (G ε v) t, D ε v t] := by
  refine eventually_forall (fun ε v t => ?_) fun v hv t => ?_
  · have e : D ε v (t + 1) = D ε v t :=
      (hGd ε v (t + 1)).unique (by simpa only [fun x => hper x v t] using hGd ε v t)
    have e' : deriv (G ε v) (t + 1) = deriv (G ε v) t := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext (hper ε v))
    simp only [e, e']
  · have hc : Continuous fun q : ℝ × ℝ × ℝ =>
        ![fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) q (0, 0, 1),
          fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) q (1, 0, 0)] :=
      continuous_pi fun k => by
        fin_cases k <;> exact (hG.continuous_fderiv (by simp)).clm_apply continuous_const
    have hval : ∀ q : ℝ × ℝ × ℝ, ![deriv (G q.1 q.2.1) q.2.2, D q.1 q.2.1 q.2.2] =
        ![fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) q (0, 0, 1),
          fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) q (1, 0, 0)] := fun q => by
      rw [(hasDerivAt_param hG q.1 q.2.1 q.2.2).deriv, shift_eq_fderiv hG hGd]
    simp only [hval]
    refine hc.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
    show LinearIndependent ℝ ![_, _]
    rw [← hval (0, v, t), show G 0 v = γ from funext (hG0 v)]
    exact hind v hv t

/-- The small shifts of each member sweep an embedded annulus. -/
lemma eventually_injective (hinj : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t u,
      G z.1 v t = G z.2 v u → z.1 = z.2 ∧ ∃ m : ℤ, u = t + m := by
  set Q : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (G q.1 q.2.1 q.2.2, q.2.1)
  have hQ : ContDiff ℝ ∞ Q := hG.prodMk (contDiff_fst.comp contDiff_snd)
  have hQi : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, Injective (fderiv ℝ Q (0, v, t)) := fun v hv t => by
    have hd := (hG.differentiable (by simp) ((0 : ℝ), v, t)).hasFDerivAt
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, b, c⟩ h => ?_
    have hQd : HasFDerivAt Q _ (0, v, t) :=
      hd.prodMk (hasFDerivAt_fst.comp ((0 : ℝ), v, t) hasFDerivAt_snd)
    rw [hQd.fderiv] at h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
    obtain ⟨h, rfl⟩ := h
    rw [show ((a, (0 : ℝ), c) : ℝ × ℝ × ℝ) = c • (0, 0, 1) + a • (1, 0, 0) by simp, map_add,
      map_smul, map_smul, ← (hasDerivAt_param hG 0 v t).deriv, ← shift_eq_fderiv hG hGd,
      show G 0 v = γ from funext (hG0 v)] at h
    obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 (hind v hv t) c a h
    rfl
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)
  have key : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ q ∈ K,
      G z.1 q.1 q.2.1 = G z.2 q.1 (q.2.1 + q.2.2) → z.1 = z.2 ∧ q.2.2 = 0 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc)).eventually_forall_of_forall_eventually fun ⟨v, t, h⟩ hq => ?_
    obtain ⟨hv, -, hh⟩ := hq
    rcases eq_or_ne h 0 with rfl | hne
    · obtain ⟨N, hN, hNi⟩ := injOn_nhds_of_hasStrictFDerivAt
        (hQ.contDiffAt.hasStrictFDerivAt (x := ((0 : ℝ), v, t)) (by simp)) (hQi v hv t)
      have c₁ : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (0, v, t, 0),
          (z.1.1, z.2.1, z.2.2.1) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      have c₂ : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (0, v, t, 0),
          (z.1.2, z.2.1, z.2.2.1 + z.2.2.2) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      filter_upwards [c₁, c₂] with z h₁ h₂ e
      have := hNi h₁ h₂ (by simp only [Q, e])
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, by simpa using this.2.2.symm⟩
    · have hc : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          G z.1.1 z.2.1 z.2.2.1 - G z.1.2 z.2.1 (z.2.2.1 + z.2.2.2) :=
        (hG.continuous.comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => (z.1.1, z.2.1, z.2.2.1))
          (by fun_prop)).sub (hG.continuous.comp
            (f := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => (z.1.2, z.2.1, z.2.2.1 + z.2.2.2))
            (by fun_prop))
      have h0 : G (0 : ℝ × ℝ).1 v t - G (0 : ℝ × ℝ).2 v (t + h) ≠ 0 := by
        simp only [Prod.fst_zero, Prod.snd_zero, hG0, sub_ne_zero]
        intro e
        obtain ⟨k, hk⟩ := hinj _ _ e
        obtain rfl : h = k := by linarith
        refine hne (Int.cast_eq_zero.2 ?_)
        have : |(k : ℝ)| < 1 := lt_of_le_of_lt (abs_le.2 hh) (by norm_num)
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      filter_upwards [(hc.continuousAt (x := (0, v, t, h))).eventually_ne h0] with z hz e
      exact absurd (sub_eq_zero.2 e) hz
  filter_upwards [key] with z hz v hv t u e
  set h : ℝ := u - t - round (u - t) with hh
  obtain ⟨h₁, h₂⟩ := hz (v, Int.fract t, h)
    ⟨hv, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 (abs_sub_round (u - t))⟩ (by
      show G z.1 v (Int.fract t) = G z.2 v (Int.fract t + h)
      rw [show Int.fract t + h = u - ((⌊t⌋ + round (u - t) : ℤ) : ℝ) * 1 by
          simp only [h, ← Int.self_sub_floor, Int.cast_add, mul_one]; ring,
        (hper z.2 v).sub_int_mul_eq,
        show Int.fract t = t - (⌊t⌋ : ℤ) * 1 by rw [mul_one, Int.self_sub_floor],
        (hper z.1 v).sub_int_mul_eq]
      exact e)
  exact ⟨h₁, round (u - t), by rw [hh] at h₂; linarith⟩

end Canon.CurveShift

end
