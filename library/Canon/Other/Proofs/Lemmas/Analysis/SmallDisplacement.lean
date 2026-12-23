import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Small displacements

A displacement of a finite-dimensional space with small derivative is the end of a smooth family
of diffeomorphisms that starts at the identity.
-/

noncomputable section

open scoped ContDiff NNReal Topology
open Set Filter Function

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A vector field `X` with derivative of norm at most `1/2` everywhere gives a smooth family of
diffeomorphisms `x ↦ x + c τ • X x`, with smooth inverse family, for the smooth step `c`. -/
theorem exists_displacement_family {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ T U : ℝ → E → E, ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧
      (∀ τ x, U τ (T τ x) = x) ∧ (∀ τ x, T τ (U τ x) = x) ∧
      ∀ τ x, T τ x = x + Real.smoothTransition τ • X x := by
  have hlip : LipschitzWith (1 / 2) X :=
    lipschitzWith_of_nnnorm_fderiv_le (hX.differentiable (by simp)) hsmall
  set φ := Real.smoothTransition with hφ
  have hφb : ∀ τ, |φ τ| ≤ 1 := fun τ => abs_le.mpr
    ⟨by linarith [Real.smoothTransition.nonneg τ], Real.smoothTransition.le_one τ⟩
  have hlipX : ∀ x y, ‖X x - X y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y => by
    simpa using hlip.norm_sub_le x y
  set F : ℝ × E → ℝ × E := fun q => (q.1, q.2 + φ q.1 • X q.2) with hF
  have anti : ∀ τ x y, ‖x - y‖ ≤ 2 * ‖(x + φ τ • X x) - (y + φ τ • X y)‖ := by
    intro τ x y
    have h1 : ‖φ τ • (X x - X y)‖ ≤ 1 / 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |φ τ| * ‖X x - X y‖ ≤ 1 * ‖X x - X y‖ :=
            mul_le_mul_of_nonneg_right (hφb τ) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hlipX x y
    have h2 := norm_sub_le ((x + φ τ • X x) - (y + φ τ • X y)) (φ τ • (X x - X y))
    rw [show (x + φ τ • X x) - (y + φ τ • X y) - φ τ • (X x - X y) = x - y by
      rw [smul_sub]; abel] at h2
    linarith
  have inj : Injective F := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 (sub_eq_zero.mp (norm_le_zero_iff.mp ?_))
    have := anti p.1 p.2 q.2
    rw [show q.2 + φ p.1 • X q.2 = p.2 + φ p.1 • X p.2 by rw [h2, h1]] at this
    simpa using this
  have surj : Surjective F := fun q => by
    have hc : ContractingWith (1 / 2) fun x => q.2 - φ q.1 • X x := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
        Real.norm_eq_abs]
      calc |φ q.1| * ‖X y - X x‖ ≤ 1 * ‖X y - X x‖ :=
            mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul, norm_sub_rev x y]; simpa using hlipX y x
    refine ⟨(q.1, hc.fixedPoint _), Prod.ext rfl ?_⟩
    have h : q.2 - φ q.1 • X (hc.fixedPoint _) = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.mp h).symm
  let e : ℝ × E ≃ ℝ × E := Equiv.ofBijective F ⟨inj, surj⟩
  have hFe : ∀ q, F (e.symm q) = q := e.apply_symm_apply
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk (contDiff_snd.add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hX.comp contDiff_snd)))
  have hcont : Continuous e.symm := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    have hfst : ∀ p, (e.symm p).1 = p.1 := fun p => by
      have := congrArg Prod.fst (hFe p); exact this
    have hsnd : ∀ q, (e.symm q).2 + φ q.1 • X (e.symm q).2 = q.2 := fun q => by
      have := congrArg Prod.snd (hFe q); simp only [hF, hfst] at this; exact this
    have h1 : Tendsto (fun q' => (e.symm q').1) (𝓝 q) (𝓝 (e.symm q).1) := by
      simp only [hfst]; exact continuous_fst.continuousAt
    have h2 : Tendsto (fun q' : ℝ × E => (e.symm q').2) (𝓝 q) (𝓝 (e.symm q).2) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb : Tendsto (fun q' : ℝ × E =>
          2 * ‖q'.2 - ((e.symm q).2 + φ q'.1 • X (e.symm q).2)‖) (𝓝 q) (𝓝 0) := by
        have hc : Continuous fun q' : ℝ × E =>
            2 * ‖q'.2 - ((e.symm q).2 + φ q'.1 • X (e.symm q).2)‖ := by
          have := Real.smoothTransition.continuous
          fun_prop
        simpa [hsnd] using hc.tendsto q
      refine squeeze_zero (fun _ => norm_nonneg _) (fun q' => ?_) hb
      have := anti q'.1 (e.symm q').2 (e.symm q).2
      rwa [hsnd] at this
    exact h1.prodMk_nhds h2
  let Φ : ℝ × E ≃ₜ ℝ × E := ⟨e, hFs.continuous, hcont⟩
  have hinjD : ∀ q, Injective (fderiv ℝ F q) := by
    intro q
    have d1 : HasFDerivAt (fun p : ℝ × E => φ p.1) _ q :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
        (by simp) q.1).hasFDerivAt.comp
        q
        (hasFDerivAt_fst (p := q))
    have d2 : HasFDerivAt (fun p : ℝ × E => X p.2) _ q :=
      (hX.differentiable (by simp) q.2).hasFDerivAt.comp q (hasFDerivAt_snd (p := q))
    have d : HasFDerivAt F _ q :=
      (hasFDerivAt_fst (p := q)).prodMk ((hasFDerivAt_snd (p := q)).add (d1.smul d2))
    rw [d.fderiv]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    simp [Prod.ext_iff] at hv
    obtain ⟨hv1, hv2⟩ := hv
    have h2 : ‖φ q.1 • fderiv ℝ X q.2 v.2‖ ≤ 1 / 2 * ‖v.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |φ q.1| * ‖fderiv ℝ X q.2 v.2‖ ≤ 1 * (‖fderiv ℝ X q.2‖ * ‖v.2‖) :=
            mul_le_mul (hφb _) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact_mod_cast hsmall q.2
    have h3 : v.2 = -(φ q.1 • fderiv ℝ X q.2 v.2) := by
      simp [hv1] at hv2
      exact eq_neg_of_add_eq_zero_left hv2
    have h4 : ‖v.2‖ ≤ 1 / 2 * ‖v.2‖ := by
      conv_lhs => rw [h3, norm_neg]
      exact h2
    exact Prod.ext hv1 (norm_le_zero_iff.mp (by linarith))
  have hsymm : ContDiff ℝ ∞ Φ.symm :=
    Φ.contDiff_symm (f₀' := fun q =>
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ F q).toLinearMap (hinjD q)).toContinuousLinearEquiv)
      (fun q => (hFs.differentiable (by simp) q).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => rfl))
      hFs
  refine ⟨fun τ x => x + φ τ • X x, fun τ y => (Φ.symm (τ, y)).2, contDiff_snd.comp hFs,
    contDiff_snd.comp hsymm, fun τ x => ?_, fun τ y => ?_, fun τ x => rfl⟩
  · exact congrArg Prod.snd (e.symm_apply_apply (τ, x))
  · have h : F (e.symm (τ, y)) = (τ, y) := hFe _
    have h1 : (e.symm (τ, y)).1 = τ := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [hF, h1] at h2
    exact h2

/-- A vector field `X` with derivative of norm at most `1/2` everywhere gives a smooth family of
diffeomorphisms from the identity to `x ↦ x + X x`, with smooth inverse family, each of which adds
a multiple of `X`; so it keeps the periods of `X`. -/
theorem exists_displacement_isotopy {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ T U : ℝ → E → E, ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧
      (∀ τ x, U τ (T τ x) = x) ∧ (∀ τ x, T τ (U τ x) = x) ∧ (∀ x, T 0 x = x) ∧
      (∀ x, T 1 x = x + X x) ∧ ∀ τ, ∃ c : ℝ, ∀ x, T τ x = x + c • X x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, hTX⟩ := exists_displacement_family hX hsmall
  exact ⟨T, U, hT, hU, hUT, hTU, fun x => by simp [hTX, Real.smoothTransition.zero],
    fun x => by simp [hTX, Real.smoothTransition.one], fun τ => ⟨_, hTX τ⟩⟩

/-- The isotopy of a small displacement `X` fixes the zeros of `X`. -/
theorem exists_isotopy_of_small {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ T U : ℝ → E → E, ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧
      (∀ τ x, U τ (T τ x) = x) ∧ (∀ τ x, T τ (U τ x) = x) ∧ (∀ x, T 0 x = x) ∧
      (∀ x, T 1 x = x + X x) ∧ ∀ τ x, X x = 0 → T τ x = x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, h0, h1, hc⟩ := exists_displacement_isotopy hX hsmall
  refine ⟨T, U, hT, hU, hUT, hTU, h0, h1, fun τ x hx => ?_⟩
  obtain ⟨c, hτ⟩ := hc τ
  simp [hτ, hx]

end Canon
