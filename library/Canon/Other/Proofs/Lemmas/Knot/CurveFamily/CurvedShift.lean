import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Shifts of a curve along a family of curves

Nearby members of a smooth family of curves link its first member as the shifts along the
velocity of the family do. So a framing number is read off any family leaving the curve in the
direction of the framing, for instance the longitudes of the thin tubes inside a given one.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The interpolation between the straight shift and a member of the family. -/
private def blend (γ w : ℝ → E) (Φ : ℝ × ℝ → E) (q : ℝ × ℝ × ℝ) : E :=
  (1 - q.1) • (γ q.2.2 + q.2.1 • w q.2.2) + q.1 • Φ (q.2.1, q.2.2)

/-- Small members of a family leaving an embedded curve along a framing link it as the shifts
along that framing do. -/
theorem eventually_gaussLinkingIntegral_eq_of_family {γ w : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦp : ∀ ε t, Φ (ε, t + 1) = Φ (ε, t)) (h0 : ∀ t, Φ (0, t) = γ t)
    (hw : ∀ t, fderiv ℝ Φ (0, t) (1, 0) = w t) (hfr : IsFraming γ w)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hreg : ∀ t, deriv γ t ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), gaussLinkingIntegral γ (fun t => Φ (ε, t)) =
      gaussLinkingIntegral γ (fun t => γ t + ε • w t) := by
  have hγ : ContDiff ℝ ∞ γ := by
    rw [show γ = fun t => Φ (0, t) from funext fun t => (h0 t).symm]
    exact hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hγp : Function.Periodic γ 1 := fun t => by rw [← h0, ← h0, hΦp]
  set P := blend γ w Φ with hPdef
  have hPs : ContDiff ℝ ∞ P :=
    ((contDiff_const.sub contDiff_fst).smul ((hγ.comp (contDiff_snd.comp contDiff_snd)).add
      ((contDiff_fst.comp contDiff_snd).smul (hfr.smooth.comp (contDiff_snd.comp contDiff_snd))))).add
      (contDiff_fst.smul (hΦ.comp contDiff_snd))
  have hP0 : ∀ x t, P (x, 0, t) = γ t := fun x t => by
    simp [hPdef, blend, h0, ← add_smul]
  -- near the curve `(x, ε, t) ↦ (x, P)` is injective
  let Q : ℝ × ℝ × ℝ → ℝ × E := fun q => (q.1, P q)
  have hloc : ∀ x t : ℝ, ∃ U ∈ 𝓝 ((x, 0, t) : ℝ × ℝ × ℝ), InjOn Q U := by
    intro x t
    set p : ℝ × ℝ × ℝ := (x, 0, t) with hp
    have hΦd : ∀ b c : ℝ, fderiv ℝ Φ (0, t) (b, c) = b • w t + c • deriv γ t := fun b c => by
      have e : ((b, c) : ℝ × ℝ) = b • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by simp
      have hc := (hΦ.differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
      rw [show (Φ ∘ Prod.mk (0 : ℝ)) = γ from funext h0] at hc
      rw [e, map_add, map_smul, map_smul, hw, ← hc.deriv]
    have hd : HasFDerivAt Q (fderiv ℝ Q p) p :=
      ((contDiff_fst.prodMk hPs).differentiable (by simp) p).hasFDerivAt
    have hQd : ∀ a b c : ℝ,
        fderiv ℝ Q p (a, b, c) = (a, b • w t + c • deriv γ t) := fun a b c => by
      have hl : HasDerivAt (fun s : ℝ => p + s • ((a, b, c) : ℝ × ℝ × ℝ)) (a, b, c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b, c) : ℝ × ℝ × ℝ)).const_add p
      have h1 := (show HasFDerivAt Q (fderiv ℝ Q p) (p + (0 : ℝ) • ((a, b, c) : ℝ × ℝ × ℝ)) by
        simpa using hd).comp_hasDerivAt 0 hl
      refine h1.unique ?_
      have hx : HasDerivAt (fun s : ℝ => x + s * a) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x
      have hε : HasDerivAt (fun s : ℝ => s * b) b 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
      have ht : HasDerivAt (fun s : ℝ => t + s * c) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add t
      have ha := ((hγ.differentiable (by simp) _).hasDerivAt.scomp 0 ht)
      have hb := hε.fun_smul ((hfr.smooth.differentiable (by simp) _).hasDerivAt.scomp 0 ht)
      have hΦ' := (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (hε.prodMk ht)
      have hP := ((hx.const_sub 1).fun_smul (ha.fun_add hb)).fun_add (hx.fun_smul hΦ')
      simp only [zero_mul, add_zero, zero_smul, Function.comp_apply, zero_add,
        hΦd, h0] at hP
      refine (hx.prodMk (hP.congr_deriv ?_)).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · module
      · simp [Q, hPdef, blend, hp]
    have hinjD : Function.Injective (fderiv ℝ Q p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨a, b, c⟩ := v
      rw [hQd] at hv
      simp only [Prod.mk_eq_zero] at hv ⊢
      obtain ⟨rfl, h2⟩ := hv
      have hb : b = 0 := by
        by_contra hb
        refine hfr.ne_smul_deriv t (-(c / b)) ?_
        have : w t = b⁻¹ • -(c • deriv γ t) := by
          rw [← eq_neg_of_add_eq_zero_left h2, smul_smul, inv_mul_cancel₀ hb, one_smul]
        rw [this, smul_neg, smul_smul, ← neg_smul]
        congr 1; ring
      refine ⟨rfl, hb, ?_⟩
      rw [hb, zero_smul, zero_add] at h2
      exact (smul_eq_zero.1 h2).resolve_right (hreg t)
    obtain ⟨K, hK, hA⟩ := ((fderiv ℝ Q p : ℝ × ℝ × ℝ →L[ℝ] ℝ × E) :
      ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × E).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinjD)
    have hs := ((contDiff_fst.prodMk hPs).contDiffAt (x := p)).hasStrictFDerivAt'
      hd (by simp)
    have hc : (0 : NNReal) < (2 * K)⁻¹ := by positivity
    obtain ⟨U, hU, happ⟩ := hs.approximates_deriv_on_nhds (.inr hc)
    refine ⟨U, hU, fun q₁ h₁ q₂ h₂ he => ?_⟩
    have h3 := happ q₁ h₁ q₂ h₂
    have h4 : ‖q₁ - q₂‖ ≤ K * ‖fderiv ℝ Q p (q₁ - q₂)‖ := by
      simpa using hA.le_mul_dist (q₁ - q₂) 0
    rw [show Q q₁ - Q q₂ = 0 from sub_eq_zero.2 he, zero_sub, norm_neg] at h3
    push_cast at h3
    have h5 : ‖q₁ - q₂‖ ≤ ‖q₁ - q₂‖ / 2 := by
      refine h4.trans ((mul_le_mul_of_nonneg_left h3 K.coe_nonneg).trans_eq ?_)
      rw [← mul_assoc]
      have : (K : ℝ) * (2 * (K : ℝ))⁻¹ = 1 / 2 := by
        have : (K : ℝ) ≠ 0 := (NNReal.coe_pos.2 hK).ne'
        field_simp
      rw [this]; ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (q₁ - q₂)]))
  have hdis : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ s t, γ s ≠ P (x, ε, t) := by
    have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        0 < ε → γ q.2.1 ≠ P (q.1, ε, q.2.2) := by
      refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
        fun q _ => ?_
      obtain ⟨x, s, t⟩ := q
      by_cases hst : γ s = γ t
      · obtain ⟨k, rfl⟩ := hinj s t hst
        obtain ⟨U, hU, hinjU⟩ := hloc x (s + k)
        have h1 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.1, z.2.2.2))
            (𝓝 ((0 : ℝ), x, s, s + (k : ℝ))) (𝓝 (x, 0, s + (k : ℝ))) :=
          ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.1, z.2.2.2))).continuousAt
        have h2 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, (0 : ℝ), z.2.2.1 + (k : ℝ)))
            (𝓝 ((0 : ℝ), x, s, s + (k : ℝ))) (𝓝 (x, 0, s + (k : ℝ))) :=
          ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
            (z.2.1, (0 : ℝ), z.2.2.1 + (k : ℝ)))).continuousAt
        filter_upwards [h1 hU, h2 hU] with ⟨ε, x', s', t'⟩ hu1 hu2 hε he
        have hper : γ (s' + k) = γ s' := by simpa using hγp.int_mul k s'
        have h3 := hinjU hu1 hu2 (Prod.ext rfl (he.symm.trans ((hP0 x' _).trans hper).symm))
        exact hε.ne' (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h3)
      · have hne : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), x, s, t),
            γ z.2.2.1 - P (z.2.1, z.1, z.2.2.2) ≠ 0 :=
          (((hγ.continuous.comp (by fun_prop)).sub (hPs.continuous.comp (by fun_prop)) :
            Continuous fun z : ℝ × ℝ × ℝ × ℝ => γ z.2.2.1 - P (z.2.1, z.1, z.2.2.2))).continuousAt
            |>.eventually_ne (by simpa [hP0, sub_eq_zero] using hst)
        exact hne.mono fun z hz _ => sub_ne_zero.1 hz
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) x hx s t
    have e1 : γ (Int.fract s) = γ s := by
      simpa [Int.self_sub_floor] using hγp.sub_int_mul_eq ⌊s⌋ (x := s)
    have hPp : Function.Periodic (fun t => P (x, ε, t)) 1 := fun t => by
      simp [hPdef, blend, hγp t, hfr.periodic t, hΦp]
    have e2 : P (x, ε, Int.fract t) = P (x, ε, t) := by
      simpa [Int.self_sub_floor] using hPp.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [← e1, ← e2]
    exact hε (x, Int.fract s, Int.fract t) ⟨hx, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩ hε0
  filter_upwards [hdis] with ε hε
  have hd : ∀ x : Icc (0 : ℝ) 1, AreDisjointLoops γ fun t => P (x.1, ε, t) := fun x =>
    ⟨hγ.of_le (by simp), (hPs.comp (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_id))).of_le (by simp), hγp,
      fun t => by simp [hPdef, blend, hγp t, hfr.periodic t, hΦp], fun s t => hε x.1 x.2 s t⟩
  have hΓ : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => deriv γ p.2 :=
    (contDiff_infty_iff_deriv.1 hγ).2.continuous.comp continuous_snd
  have hPt : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => deriv (fun t => P (p.1.1, ε, t)) p.2 := by
    have e : (fun p : Icc (0 : ℝ) 1 × ℝ => deriv (fun t => P (p.1.1, ε, t)) p.2) =
        fun p => fderiv ℝ P (p.1.1, ε, p.2) (0, 0, 1) := funext fun p =>
      ((hPs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1.1).prodMk
          ((hasDerivAt_const p.2 ε).prodMk (hasDerivAt_id p.2)))).deriv
    rw [e]
    exact ((hPs.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have h := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun _ : Icc (0 : ℝ) 1 => γ) (Δ := fun x t => P (x.1, ε, t))
    (hγ.continuous.comp continuous_snd) hΓ (hPs.continuous.comp (by fun_prop)) hPt hd
    ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
  simpa [hPdef, blend] using h

end Canon
