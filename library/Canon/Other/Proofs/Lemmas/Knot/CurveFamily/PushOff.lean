import Canon.Other.Proofs.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small shifts of closed curves

In a smooth family of embedded closed curves with nowhere tangent vector fields, all small shifts
along the fields miss their curves, and their Gauss integrals with them are one number.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

/-- The partial derivative in the second variable of a smooth function of two variables. -/
lemma contDiff_deriv_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℝ → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (f p.1) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (f p.1) p.2) =
      fun p => fderiv ℝ (Function.uncurry f) p (0, 1) := by
    funext p
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt (f := fun t => (p.1, t))
      p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [h]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- In a smooth family of embedded closed curves with continuous nowhere tangent fields, all
small non-zero shifts miss their curves. -/
lemma eventually_pushOff_ne {Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hW : Continuous (Function.uncurry W))
    (hΓp : ∀ u, Function.Periodic (Γ u) 1) (hWp : ∀ u, Function.Periodic (W u) 1)
    (hinj : ∀ u s t, Γ u s = Γ u t → ∃ k : ℤ, t = s + k)
    (hreg : ∀ u t, deriv (Γ u) t ≠ 0) (hne : ∀ u t (c : ℝ), W u t ≠ c • deriv (Γ u) t) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b, Γ u a ≠ Γ u b + ε • W u b := by
  have hΓc : Continuous (Function.uncurry Γ) := hΓ.continuous
  have hWc : Continuous (Function.uncurry W) := hW
  have hdc : Continuous fun p : ℝ × ℝ => deriv (Γ p.1) p.2 := (contDiff_deriv_snd hΓ).continuous
  have hs1 : ∀ u, ContDiff ℝ 1 (Γ u) := fun u =>
    (hΓ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  let D : (ℝ × ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) := fun p h =>
    ∫ x in (0 : ℝ)..1, deriv (Γ p.1) (p.2 + x * h)
  have hDc : Continuous fun q : (ℝ × ℝ) × ℝ => D q.1 q.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : (ℝ × ℝ) × ℝ) x => deriv (Γ q.1.1) (q.1.2 + x * q.2))
      (hdc.comp (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.1.2 + q.2 * q.1.2)) (by fun_prop))
      0 1
  have hD : ∀ p h, h • D p h = Γ p.1 (p.2 + h) - Γ p.1 p.2 := fun p h => by
    have hd : ∀ x : ℝ, HasDerivAt (fun x => Γ p.1 (p.2 + x * h))
        (h • deriv (Γ p.1) (p.2 + x * h)) x := fun x => by
      have hl : HasDerivAt (fun x : ℝ => p.2 + x * h) h x := by
        simpa using ((hasDerivAt_id x).mul_const h).const_add p.2
      exact ((hs1 p.1).differentiable one_ne_zero _).hasDerivAt.scomp x hl
    rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x)]
    · simp
    · exact ((hdc.comp (f := fun x : ℝ => (p.1, p.2 + x * h)) (by fun_prop)).const_smul
        h).intervalIntegrable 0 1
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p h =>
    ‖D p h‖ ^ 2 * ‖W p.1 p.2‖ ^ 2 - ⟪D p h, W p.1 p.2⟫ ^ 2
  have hWc' : Continuous fun q : (ℝ × ℝ) × ℝ => W q.1.1 q.1.2 := hWc.comp continuous_fst
  have hGc : Continuous fun q : (ℝ × ℝ) × ℝ => G q.1 q.2 :=
    ((hDc.norm.pow 2).mul (hWc'.norm.pow 2)).sub ((hDc.inner hWc').pow 2)
  have hG0 : ∀ p, 0 < G p 0 := fun p => by
    have h0 : D p 0 = deriv (Γ p.1) p.2 := by simp [D]
    simp only [G, h0]
    set a := deriv (Γ p.1) p.2 with ha
    set b := W p.1 p.2 with hb
    have hapos : 0 < ‖a‖ := norm_pos_iff.2 (hreg _ _)
    have hsq : ‖b - (⟪a, b⟫ / ‖a‖ ^ 2) • a‖ ^ 2 = ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 / ‖a‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm b a, Real.norm_eq_abs,
        mul_pow, sq_abs]
      field_simp
      ring
    have hpos : 0 < ‖b - (⟪a, b⟫ / ‖a‖ ^ 2) • a‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne _ _ _))) 2
    rw [hsq, sub_pos, div_lt_iff₀ (by positivity)] at hpos
    nlinarith
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < G p h :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ =>
      continuousAt_const.eventually_lt
        ((hGc.comp (f := fun z : ℝ × (ℝ × ℝ) => (z.2, z.1)) (by fun_prop)).continuousAt
          (x := (0, p))) (hG0 p)
  obtain ⟨η, hη, hGη⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set K := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {h : ℝ | η ≤ |h| ∧ |h| ≤ 1 / 2} with hKdef
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).prod ((isCompact_Icc (a := -(1 / 2 : ℝ))
      (b := 1 / 2)).of_isClosed_subset ?_ fun h hh => abs_le.1 hh.2)
    exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  have hfar : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ K,
      Γ q.1.1 (q.1.2 + q.2) - (Γ q.1.1 q.1.2 + ε • W q.1.1 q.1.2) ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) =>
        Γ z.2.1.1 (z.2.1.2 + z.2.2) - (Γ z.2.1.1 z.2.1.2 + z.1 • W z.2.1.1 z.2.1.2) :=
      (hΓc.comp (f := fun z : ℝ × ((ℝ × ℝ) × ℝ) => (z.2.1.1, z.2.1.2 + z.2.2)) (by fun_prop)).sub
        ((hΓc.comp (f := fun z : ℝ × ((ℝ × ℝ) × ℝ) => z.2.1) (by fun_prop)).add
          (continuous_fst.smul
            (hWc.comp (f := fun z : ℝ × ((ℝ × ℝ) × ℝ) => z.2.1) (by fun_prop))))
    refine (hc.continuousAt (x := (0, q))).eventually_ne ?_
    rw [zero_smul, add_zero, sub_ne_zero]
    intro e
    obtain ⟨k, hk⟩ := hinj _ _ _ e.symm
    have hkq : q.2 = (k : ℝ) := by linarith
    obtain ⟨-, h1, h2⟩ := hq
    rw [hkq, ← Int.cast_abs] at h1 h2
    have h3 : ((|k| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at h2 ⊢; linarith
    have : |k| < 1 := Int.cast_lt.1 h3
    rw [Int.abs_lt_one_iff] at this
    simp [this] at h1
    linarith
  filter_upwards [nhdsWithin_le_nhds hfar, self_mem_nhdsWithin] with ε hε hε0 u hu
  intro a b e
  set n : ℤ := ⌊b⌋
  set s' : ℝ := b - n with hs'
  have hs'01 : s' ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le b), by linarith [Int.lt_floor_add_one b]⟩
  set h : ℝ := a - s' - round (a - s') with hh
  have hh2 : |h| ≤ 1 / 2 := abs_sub_round (a - s')
  have hΓs : Γ u s' = Γ u b := (hΓp u).sub_int_mul_eq n (x := b) |> fun e => by simpa [hs'] using e
  have hWs : W u s' = W u b := (hWp u).sub_int_mul_eq n (x := b) |> fun e => by simpa [hs'] using e
  have hΓa : Γ u (s' + h) = Γ u a := by
    rw [show s' + h = a - (round (a - s') : ℤ) * 1 by rw [hh, mul_one]; ring]
    exact (hΓp u).sub_int_mul_eq _
  have heq : Γ u (s' + h) - Γ u s' = ε • W u s' := by rw [hΓa, e, hΓs, hWs]; abel
  rcases lt_or_ge |h| η with hlt | hge
  · have hpos := hGη h (by simpa [Real.dist_eq] using hlt) (u, s') ⟨hu, hs'01⟩
    have hv : W u s' = (h / ε) • D (u, s') h := by
      rw [div_eq_inv_mul, ← smul_smul, hD, heq, smul_smul, inv_mul_cancel₀ hε0, one_smul]
    simp only [G, hv, norm_smul, inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      mul_pow, sq_abs] at hpos
    nlinarith
  · exact hε ((u, s'), h) ⟨⟨hu, hs'01⟩, hge, hh2⟩
      (by rw [sub_eq_zero]; exact sub_eq_iff_eq_add'.1 heq)

/-- In a smooth family of embedded closed curves with nowhere tangent fields, all small non-zero
shifts are disjoint loops. -/
lemma eventually_areDisjointLoops_pushOff {Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (hΓp : ∀ u, Function.Periodic (Γ u) 1) (hWp : ∀ u, Function.Periodic (W u) 1)
    (hinj : ∀ u s t, Γ u s = Γ u t → ∃ k : ℤ, t = s + k)
    (hreg : ∀ u t, deriv (Γ u) t ≠ 0) (hne : ∀ u t (c : ℝ), W u t ≠ c • deriv (Γ u) t) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ u ∈ Icc (0 : ℝ) 1, AreDisjointLoops (Γ u) fun t => Γ u t + ε • W u t := by
  have hc : ∀ {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ (Function.uncurry F) →
      ∀ u, ContDiff ℝ 1 (F u) := fun hF u =>
    (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  filter_upwards [eventually_pushOff_ne hΓ hW.continuous hΓp hWp hinj hreg hne] with ε hε u hu
  exact ⟨hc hΓ u, (hc hΓ u).add ((hc hW u).const_smul ε), hΓp u,
    fun t => by simp [hΓp u t, hWp u t], hε u hu⟩

/-- The Gauss integrals of a smooth family of curves with their small shifts are one number. -/
lemma eventually_gaussLinkingIntegral_pushOff_eq {Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (hΓp : ∀ u, Function.Periodic (Γ u) 1) (hWp : ∀ u, Function.Periodic (W u) 1)
    (hinj : ∀ u s t, Γ u s = Γ u t → ∃ k : ℤ, t = s + k)
    (hreg : ∀ u t, deriv (Γ u) t ≠ 0) (hne : ∀ u t (c : ℝ), W u t ≠ c • deriv (Γ u) t) :
    ∃ k : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      gaussLinkingIntegral (Γ u) (fun t => Γ u t + ε • W u t) = k := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1
    (eventually_areDisjointLoops_pushOff hΓ hW hΓp hWp hinj hreg hne))
  have hX : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) :=
    isPreconnected_Icc.prod isPreconnected_Ioo
  have := isPreconnected_iff_preconnectedSpace.1 hX
  have hdis : ∀ z : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ),
      AreDisjointLoops (Γ z.1.1) fun t => Γ z.1.1 t + z.1.2 • W z.1.1 t := fun z =>
    hball z.1.2 (by simpa [Real.dist_eq, abs_of_pos z.2.2.1] using z.2.2.2) z.2.2.1.ne' _ z.2.1
  set x₀ : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) :=
    ⟨(0, δ / 2), ⟨left_mem_Icc.2 zero_le_one, by constructor <;> linarith⟩⟩
  obtain ⟨k, hk⟩ := (hdis x₀).exists_int_gaussLinkingIntegral
  refine ⟨k, Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε u hu => ?_⟩
  have hΓ' := (contDiff_deriv_snd hΓ).continuous
  have hW' := (contDiff_deriv_snd hW).continuous
  have hsum : ∀ (z : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ)) t,
      deriv (fun t => Γ z.1.1 t + z.1.2 • W z.1.1 t) t =
        deriv (Γ z.1.1) t + z.1.2 • deriv (W z.1.1) t := fun z t =>
    (((hΓ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt.add
      (((hW.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt.const_smul
        z.1.2)).deriv
  have h := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun z : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) => Γ z.1.1)
    (Δ := fun z t => Γ z.1.1 t + z.1.2 • W z.1.1 t)
    (hΓ.continuous.comp (f := fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => (p.1.1.1, p.2))
      (by fun_prop))
    (hΓ'.comp (f := fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => (p.1.1.1, p.2)) (by fun_prop))
    ((hΓ.continuous.comp (f := fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => (p.1.1.1, p.2))
      (by fun_prop)).add ((show Continuous fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => p.1.1.2
        by fun_prop).smul (hW.continuous.comp
      (f := fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => (p.1.1.1, p.2)) (by fun_prop))))
    (by
      simp only [hsum]
      exact (hΓ'.comp
        (f := fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => (p.1.1.1, p.2)) (by fun_prop)).add
        ((show Continuous fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => p.1.1.2 by fun_prop).smul
          (hW'.comp
        (f := fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) δ) × ℝ => (p.1.1.1, p.2)) (by fun_prop))))
    hdis ⟨(u, ε), hu, hε⟩ x₀
  exact h.trans hk

end Canon
