/-
Variations of an irreducible pair that are orthogonal to the gradients of waves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveTangent

/-!
# Waves detect variations of irreducible pairs

The phases of the spinors of an irreducible pair give a closed curve in the dual of the space of
test functions.  A variation for which all oscillatory integrals over this curve vanish is tangent
to it, so it is a variation along the gauge orbit.

## Main results

* `MonopoleFloer.exists_forall_eq_deriv`: vector fields along a closed curve.
* `MonopoleFloer.exists_eq_orbitDirection_of_mul_wave`: variations of pairs.
-/

open scoped Manifold ContDiff Real Topology
open MeasureTheory Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- **Localisation on a closed curve.**  A vector field `W` along a curve `y` in the dual of a
vector space is tangent to the curve if its oscillatory integrals vanish. -/
theorem exists_forall_eq_deriv {V : Type*} [AddCommGroup V] [Module ℝ V] {y W : V →ₗ[ℝ] ℝ → ℝ}
    {m : ℝ} (hy : ∀ v, ContDiff ℝ ∞ (y v)) (hW : ∀ v, Continuous (W v))
    (h : ∀ v r, ∫ α in Icc (-π) π, m * Real.cos (y v α + r) - W v α * Real.sin (y v α + r) = 0)
    (hinj : ∀ α ∈ Icc (-π) π, (∀ v, y v α = y v 0) → α = 0) (himm : ∃ v, deriv (y v) 0 ≠ 0) :
    ∃ c : ℝ, ∀ v, W v 0 = c * deriv (y v) 0 := by
  -- the curve moves along one more coordinate
  let Y : V × ℝ →ₗ[ℝ] ℝ × ℝ → ℝ :=
    { toFun v p := y v.1 p.2 + v.2 * Real.arctan p.1
      map_add' v w := by
        ext p
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
        ring
      map_smul' r v := by
        ext p
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let U : V × ℝ →ₗ[ℝ] ℝ × ℝ → ℝ :=
    { toFun v p := (1 + p.1 ^ 2)⁻¹ * W v.1 p.2
      map_add' v w := by
        ext p
        simp only [Prod.fst_add, map_add, Pi.add_apply]
        ring
      map_smul' r v := by
        ext p
        simp only [Prod.smul_fst, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hY (v : V × ℝ) (p : ℝ × ℝ) : Y v p = y v.1 p.2 + v.2 * Real.arctan p.1 := rfl
  have hU (v : V × ℝ) (p : ℝ × ℝ) : U v p = (1 + p.1 ^ 2)⁻¹ * W v.1 p.2 := rfl
  have h1 {t : ℝ} : 1 + t ^ 2 ≠ 0 := by positivity
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * g p.2)
      (univ ×ˢ Icc (-π) π) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact integrable_inv_one_add_sq.mul_prod
      (hg.continuousOn.integrableOn_compact isCompact_Icc)
  have hYd (v : V × ℝ) (p : ℝ × ℝ) :
      fderiv ℝ (Y v) (0, 0) p = p.2 * deriv (y v.1) 0 + v.2 * p.1 := by
    have h2 := (((hy v.1).differentiable (by simp)) 0).hasDerivAt.hasFDerivAt.comp
      ((0, 0) : ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ))
    have h3 := ((Real.hasDerivAt_arctan 0).hasFDerivAt.comp ((0, 0) : ℝ × ℝ)
      (hasFDerivAt_fst (𝕜 := ℝ))).const_mul v.2
    have h4 : HasFDerivAt (Y v) _ (0, 0) := h2.add h3
    rw [h4.fderiv]
    simp
  have key := exists_forall_eq_fderiv (y := Y) (W := U) (m := fun p => (1 + p.1 ^ 2)⁻¹ * m)
    (t₀ := 0) (fun v => ((hy v.1).comp contDiff_snd).add
      ((Real.contDiff_arctan.comp contDiff_fst).const_smul v.2))
    (fun v => by
      have h2 := hW v.1
      exact Continuous.mul (Continuous.inv₀ (by fun_prop) fun _ => h1) (by fun_prop))
    (Continuous.mul (Continuous.inv₀ (by fun_prop) fun _ => h1) (by fun_prop))
    (fun v => hi (hW v.1)) (hi continuous_const) (fun v r => ?_) (fun p hp h2 => ?_) ?_
    fun p hp => ?_
  · obtain ⟨p, hp⟩ := key
    refine ⟨p.2, fun v => ?_⟩
    simpa [hU, hYd] using hp (v, 0)
  · have h2 : ∀ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * m * Real.cos (Y v p + r) - U v p *
        Real.sin (Y v p + r) = (1 + p.1 ^ 2)⁻¹ * (m * Real.cos (y v.1 p.2 + (v.2 * Real.arctan p.1 +
          r)) - W v.1 p.2 * Real.sin (y v.1 p.2 + (v.2 * Real.arctan p.1 + r))) := fun p => by
      simp only [hY, hU, add_assoc]
      ring
    simp only [h2]
    by_cases h3 : IntegrableOn (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (m * Real.cos (y v.1 p.2 +
        (v.2 * Real.arctan p.1 + r)) - W v.1 p.2 * Real.sin (y v.1 p.2 + (v.2 * Real.arctan p.1 +
          r)))) (univ ×ˢ Icc (-π) π)
    · rw [Measure.volume_eq_prod] at h3 ⊢
      rw [setIntegral_prod _ h3]
      simp only [integral_const_mul, h, mul_zero, integral_zero]
    · exact integral_undef h3
  · have h3 : Real.arctan p.1 = 0 := by simpa [hY] using h2 (0, 1)
    refine Prod.ext (by simpa using h3) (hinj p.2 hp.2 fun v => ?_)
    simpa [hY] using h2 (v, 0)
  · have h2 {l : Filter ℝ} {b : ℝ} (hb : b ≠ 0) (hl : Tendsto Real.arctan l (𝓝 b)) :
        ∃ z : V × ℝ → ℝ → ℝ, (∀ v, TendstoUniformlyOn (fun t α => Y v (t, α)) (z v) l
          (Icc (-π) π)) ∧ ∀ α ∈ Icc (-π) π, ∃ v, z v α ≠ Y v (0, 0) := by
      refine ⟨fun v α => y v.1 α + v.2 * b, fun v => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_,
        fun α _ => ⟨(0, 1), by simpa [hY] using hb⟩⟩
      filter_upwards [Metric.tendsto_nhds.1 (hl.const_mul v.2) ε hε] with t ht α _
      rwa [hY, dist_add_left, dist_comm]
    rintro l (rfl | rfl)
    · exact h2 (by simp [Real.pi_ne_zero]) (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    · exact h2 (by simp [Real.pi_ne_zero]) (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  · obtain ⟨v, hv⟩ := himm
    have h2 := hp (0, 1)
    have h3 := hp (v, 0)
    simp only [hYd] at h2 h3
    exact Prod.ext (by simpa using h2) (by simpa [hv] using h3)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) (P : PhaseAtlas e) (V : DenseCurve Y P.Test) {χ : Field Y → ℝ}
  (hχ : IsCosineFamily e fun _ : ℝ × ℝ => χ) {x k : Field Y} (hx : IsSmoothField x)
  (hk : IsSmoothField k)
include hu hχ hx hk

/-- The oscillatory integrals over the phases for a variation which is orthogonal to the gradients
of the products of `χ` with waves. -/
private theorem integral_phase_eq_zero {p : ℕ → ℝ × ℝ}
    (hp : Icc 0 1 ×ˢ Icc (-π) π ⊆ closure (range p))
    (h : ∀ j, deriv (fun a : ℝ => χ (x + a • k) * P.wave he u V (p j) (x + a • k)) 0 = 0)
    (c : ℕ →₀ ℝ) (r : ℝ) :
    ∫ α in Icc (-π) π, deriv (fun a : ℝ => χ (x + a • k)) 0 *
        Real.cos (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x) +
          r) -
      χ x * c.sum (fun n b => b * deriv (fun a : ℝ => P.total he u (V.seq n)
          (Complex.exp (α * Complex.I)) (x + a • k)) 0) *
        Real.sin (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x) +
          r) = 0 := by
  -- a constant path with multiples of the variation
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (1 + t ^ 2)⁻¹ :=
    ContDiff.inv (by fun_prop) fun t => by positivity
  have hd (f : Field Y → ℝ) (t : ℝ) : deriv (fun a : ℝ => f (x + a • (1 + t ^ 2)⁻¹ • k)) 0 =
      (1 + t ^ 2)⁻¹ * deriv (fun a : ℝ => f (x + a • k)) 0 := by
    have h2 := deriv_comp_mul_left (1 + t ^ 2)⁻¹ (fun a : ℝ => f (x + a • k)) 0
    simp only [mul_zero, smul_eq_mul] at h2
    simpa only [mul_comm (1 + t ^ 2)⁻¹, mul_smul] using h2
  have hl (l : Filter ℝ) : TendsToField e l (fun _ => x) x := by
    refine (tendsToField_iff he (fun _ => hx) hx).2 fun n => ?_
    have h2 := fieldNorm_smul he n hx 0
    rw [zero_smul, abs_zero, zero_mul] at h2
    simp only [sub_self, h2, tendsto_const_nhds]
  have key := P.integral_eq_zero_of_orthogonal he hχ (isSmoothFamily_const hx)
    (isSmoothFamily_smul (isSmoothFamily_const hk) h1) hu V hx hx (hl _) (hl _) ?_ ?_ hp
    (fun j => ?_) c r
  · obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun α : ℝ => deriv (fun a : ℝ => χ (x + a • k)) 0 *
        Real.cos (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x) +
          r) -
      χ x * c.sum (fun n b => b * deriv (fun a : ℝ => P.total he u (V.seq n)
          (Complex.exp (α * Complex.I)) (x + a • k)) 0) *
        Real.sin (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x) +
          r) := ⟨_, rfl⟩
    have h2 : ∫ p in univ ×ˢ Icc (-π) π, (1 + p.1 ^ 2)⁻¹ * G p.2 = 0 := by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) key
      simp only [hG, hd χ, hd (P.total he u (V.seq _) _), mul_left_comm _ (1 + p.1 ^ 2)⁻¹]
      simp only [← Finsupp.mul_sum]
      ring
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun t : ℝ => (1 + t ^ 2)⁻¹) G,
      setIntegral_univ, integral_univ_inv_one_add_sq] at h2
    rw [← hG]
    exact (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero
  · simp only [fieldNorm_smul he 0 hk]
    exact (integrable_inv_one_add_sq.abs.mul_const _).const_mul _
  · simp only [hd χ]
    exact integrable_inv_one_add_sq.mul_const _
  · simp only [hd fun x => χ x * P.wave he u V (p j) x, h, mul_zero, integral_zero]

/-- **Waves detect variations of irreducible pairs.**  A variation which is orthogonal to the
gradients of the products of `χ` with waves is tangent to the gauge orbit. -/
theorem exists_eq_orbitDirection_of_mul_wave {p : ℕ → ℝ × ℝ}
    (hp : Icc 0 1 ×ˢ Icc (-π) π ⊆ closure (range p)) (hx0 : x.2 ≠ 0) (hχx : χ x ≠ 0)
    (h : ∀ j, deriv (fun a : ℝ => χ (x + a • k) * P.wave he u V (p j) (x + a • k)) 0 = 0) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ k = orbitDirection he u x f := by
  have hs (n : ℕ) : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      P.total he u (V.seq n) (Complex.exp (q.1 * Complex.I)) (x + q.2 • k) :=
    (P.contDiff_total_variation he hu (isSmoothFamily_const hx) (isSmoothFamily_const hk)
      (V.contMDiff_seq n)).comp (f := fun q : ℝ × ℝ => (((0 : ℝ), q.1), q.2)) (by fun_prop)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℝ, F = fun n (α : ℝ) =>
    P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ → ℝ, W = fun n (α : ℝ) => χ x * deriv (fun a : ℝ =>
    P.total he u (V.seq n) (Complex.exp (α * Complex.I)) (x + a • k)) 0 := ⟨_, rfl⟩
  have hlin {Q : (ℝ → ℝ) → Prop} (h0 : Q 0) (hadd : ∀ f g, Q f → Q g → Q (f + g))
      (hsmul : ∀ (r : ℝ) f, Q f → Q (r • f)) {F : ℕ → ℝ → ℝ} (hF : ∀ n, Q (F n)) (c : ℕ →₀ ℝ) :
      Q (Finsupp.linearCombination ℝ F c) := by
    induction c using Finsupp.induction_linear with
    | zero => simpa
    | add f g hf hg => simpa using hadd _ _ hf hg
    | single n b => simpa using hsmul _ _ (hF n)
  have hsum (F : ℕ → ℝ → ℝ) (c : ℕ →₀ ℝ) (α : ℝ) :
      Finsupp.linearCombination ℝ F c α = c.sum fun n b => b * F n α := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have hF1 (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    have h1 := (hs n).comp (f := fun α : ℝ => (α, (0 : ℝ))) (by fun_prop)
    simpa [hF, Function.comp_def] using h1
  have key := exists_forall_eq_deriv (V := ℕ →₀ ℝ) (y := Finsupp.linearCombination ℝ F)
    (W := Finsupp.linearCombination ℝ W) (m := deriv (fun a : ℝ => χ (x + a • k)) 0)
    (hlin contDiff_const (fun _ _ => .add) (fun r _ hf => hf.const_smul r) hF1)
    (hlin continuous_const (fun _ _ => .add) (fun r _ hf => hf.const_smul r) fun n => hW ▸
      (continuous_const.mul (continuous_deriv_zero (hs n)))) (fun c r => ?_) (fun α hα h1 => ?_) ?_
  · obtain ⟨c, hc⟩ := key
    refine (P.exists_eq_orbitDirection_of_seq he hu V hx hk (-((χ x)⁻¹ * c)) fun n => ?_).1
    have h1 (q : ℝ × ℝ) := ((hs n).differentiable (by simp) q).hasFDerivAt
    have h2 := ((h1 _).comp_hasDerivAt (f := fun r : ℝ => (-((χ x)⁻¹ * c) * r, r)) 0
      (((hasDerivAt_id _).const_mul _).prodMk (hasDerivAt_id _))).deriv
    have h3 := ((h1 _).comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) 0
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
    have h4 := ((h1 _).comp_hasDerivAt (f := fun r : ℝ => ((0 : ℝ), r)) 0
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
    have h5 : W n 0 = c * deriv (F n) 0 := by simpa using hc (Finsupp.single n 1)
    simp only [Function.comp_def, mul_zero, mul_one, zero_smul, add_zero] at h2 h3 h4
    simp only [hF, hW, h3, h4] at h5
    have h6 : ((-((χ x)⁻¹ * c), 1) : ℝ × ℝ) = (χ x)⁻¹ • (χ x • (0, 1) - c • (1, 0)) := by
      ext <;> simp [hχx]
    rw [h2, h6, map_smul, map_sub, map_smul, map_smul, smul_eq_mul (χ x), smul_eq_mul c, h5,
      sub_self, smul_zero]
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun α => ?_))
      (integral_phase_eq_zero he hu P V hχ hx hk hp h c r)
    simp only [hsum, hF, hW, Finsupp.mul_sum, mul_left_comm]
  · have h2 := (P.exists_eq_gaugeField_of_seq he hu V hx hx (Complex.norm_exp_ofReal_mul_I α)
      fun n => by simpa [hF] using h1 (Finsupp.single n 1)).2 rfl hx0
    have h3 := congrArg Complex.re h2
    rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_pos])] at h3
  · by_contra! H
    have h1 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    refine one_ne_zero ((P.exists_eq_orbitDirection_of_seq he hu V hx h1 1 fun n => ?_).2 rfl hx0)
    simpa [hF] using H (Finsupp.single n 1)

end MonopoleFloer
