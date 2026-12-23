import Canon.Lemmas.Plumbing.GaussianSum

/-!
# Radial limits of Gaussian sums with antiperiodic weights

A periodic weight on `ℤ^V` is a finite Fourier sum.  If the weight changes its sign under even
translations along every axis, then no character in this sum is a fixed point of negation in any
coordinate.  The rational functions are regular at the others, so the Gaussian sum has a limit.

## Main statements

* `Plumbing.exists_fourierSum_eq`: periodic functions as finite Fourier sums.
* `Plumbing.exists_tendsto_gaussianSum_of_antiperiodic`: the radial limit.
-/

open Filter Function Topology
open scoped Matrix

namespace Plumbing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Fourier sum in terms of the characters of `ZMod N`. -/
theorem fourierSum_eq_sum_prod {N : ℕ} [NeZero N] (W : (V → ZMod N) → ℂ) (n : V → ℤ) :
    fourierSum W n = ∑ μ, W μ * ∏ v, ZMod.stdAddChar (μ v * (n v : ZMod N)) := by
  refine Finset.sum_congr rfl fun μ _ => congrArg (W μ * ·) ?_
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [mul_comm (μ v), ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, stdAddChar_eq_exp,
    ← Complex.exp_int_mul]
  ring_nf

/-- **Periodic functions are finite Fourier sums**, with the weight `0` at the characters that an
antiperiod excludes. -/
theorem exists_fourierSum_eq {N : ℕ} [NeZero N] {w : (V → ℤ) → ℂ}
    (hw : ∀ v, Periodic w (Pi.single v (N : ℤ))) :
    ∃ W : (V → ZMod N) → ℂ, (∀ n, fourierSum W n = w n) ∧ ∀ (v : V) (d : ℤ),
      Antiperiodic w (Pi.single v d) → ∀ μ, (d : ZMod N) * μ v = 0 → W μ = 0 := by
  -- the value at a vector of residues
  obtain ⟨f, hf⟩ : ∃ f : (V → ZMod N) → ℂ, ∀ n, f (fun v => (n v : ZMod N)) = w n := by
    refine ⟨fun a => w fun v => (a v).val, fun n => ?_⟩
    have h1 : Periodic w (∑ v, (n v / N) • Pi.single v (N : ℤ)) :=
      Finset.sum_induction _ (Periodic w) (fun _ _ => Periodic.add_period) (fun x => by simp)
        fun v _ => (hw v).zsmul _
    refine (h1 _).symm.trans (congrArg w (funext fun v => ?_))
    rw [Pi.add_apply, Finset.sum_apply, ZMod.val_intCast]
    simp [Pi.single_apply, mul_comm, Int.emod_add_mul_ediv]
  have hcast (a : V → ZMod N) : (fun v => (((a v).val : ℤ) : ZMod N)) = a := by simp
  set χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  refine ⟨fun μ => ((N : ℂ) ^ Fintype.card V)⁻¹ * ∑ a, f a * ∏ v, χ (-(μ v * a v)),
    fun n => ?_, fun v d hd μ hμ => ?_⟩
  · have hN : (N : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
    have h1 (a : V → ZMod N) : ∑ μ : V → ZMod N,
        (∏ v, χ (-(μ v * a v))) * ∏ v, χ (μ v * (n v : ZMod N)) =
          if (fun v => (n v : ZMod N)) = a then (N : ℂ) ^ Fintype.card V else 0 := by
      have h2 (v : V) : ∑ x, χ (x * ((n v : ZMod N) - a v)) =
          if (n v : ZMod N) = a v then (N : ℂ) else 0 := by
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
        simp only [sub_eq_zero, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero]
      calc _ = ∑ μ : V → ZMod N, ∏ v, χ (μ v * ((n v : ZMod N) - a v)) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [← AddChar.map_add_eq_mul]
            ring_nf
        _ = ∏ v, ∑ x, χ (x * ((n v : ZMod N) - a v)) :=
            (Fintype.prod_sum fun v x => χ (x * ((n v : ZMod N) - a v))).symm
        _ = _ := by
            simp only [h2, Finset.prod_ite_zero, funext_iff, Finset.mem_univ, true_imp_iff,
              Finset.prod_const, Finset.card_univ]
    calc fourierSum _ n = ∑ a, ((N : ℂ) ^ Fintype.card V)⁻¹ * (f a * ∑ μ : V → ZMod N,
          (∏ v, χ (-(μ v * a v))) * ∏ v, χ (μ v * (n v : ZMod N))) := by
          rw [fourierSum_eq_sum_prod]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [mul_assoc, χ]
      _ = w n := by simp [h1, hf, hN, mul_left_comm]
  · refine mul_eq_zero_of_right _ (self_eq_neg.1 ?_)
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single v (d : ZMod N))) _ _ fun a => ?_
    have h1 : f (a + Pi.single v (d : ZMod N)) = -f a := by
      have h2 := hd fun u => ((a u).val : ℤ)
      rw [← hf, ← hf, hcast] at h2
      rw [← h2]
      congr 1
      funext u
      simp [Pi.single_apply, apply_ite (Int.cast : ℤ → ZMod N)]
    have h2 (u : V) : μ u * (a + Pi.single v (d : ZMod N) : V → ZMod N) u = μ u * a u := by
      obtain rfl | h3 := eq_or_ne u v
      · rw [Pi.add_apply, Pi.single_eq_same, mul_add, mul_comm _ (d : ZMod N), hμ, add_zero]
      · rw [Pi.add_apply, Pi.single_eq_of_ne h3, add_zero]
    simp only [Equiv.coe_addRight, h1, h2, neg_mul, neg_neg]

/-- **The radial limit of a Gaussian sum with antiperiodic weights.** -/
theorem exists_tendsto_gaussianSum_of_antiperiodic {A : Matrix V V ℝ} (hA : A.PosDef) (p : V → ℤ)
    {w : (V → ℤ) → ℂ} {D : ℤ} (hD : D ≠ 0) (hw : ∀ v, Antiperiodic w (Pi.single v (2 * D))) :
    ∃ B : ℂ, Tendsto (fun ε : ℝ => ∑' n : V → ℤ, w n * halfCoeffProd p n *
        Complex.exp (-((ε ^ 2 * (Real.pi ^ 2 * ((fun v => (n v : ℝ)) ⬝ᵥ A⁻¹ *ᵥ
          fun v => (n v : ℝ))) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 B) := by
  have : NeZero (4 * D.natAbs) := ⟨by simpa using hD⟩
  obtain ⟨W, hWw, hW⟩ := exists_fourierSum_eq (N := 4 * D.natAbs) (w := w) fun v => by
    have h1 := (hw v).periodic.zsmul D.sign
    have h2 : ((4 * D.natAbs : ℕ) : ℤ) = D.sign * (2 * (2 * D)) := by
      rw [Nat.cast_mul, Int.natCast_natAbs, ← Int.sign_mul_self_eq_abs]
      push_cast
      ring
    rwa [← Pi.single_smul, ← Pi.single_smul, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, ← h2] at h1
  refine ⟨rationalSum W p 0, ?_⟩
  simp only [← hWw]
  refine tendsto_gaussianSum hA (PoleOrderGE.of_differentiableAt ?_)
  refine DifferentiableAt.fun_sum fun μ _ => ?_
  by_cases h : W μ = 0
  · simp [h]
  refine DifferentiableAt.const_mul ?_ _
  refine (HasFDerivAt.finsetProd fun v _ => DifferentiableAt.hasFDerivAt ?_).differentiableAt
  have h1 : sinhTwoPi (residueFrac (μ v)) 0 ≠ 0 := fun h0 => h (hW v _ (hw v) μ (by
    have h1 := (sinhTwoPi_residueFrac_eq_zero _).1 h0
    have h2 : 2 * μ v = 0 := by linear_combination -h1
    push_cast
    linear_combination (D : ZMod (4 * D.natAbs)) * h2))
  exact DifferentiableAt.zpow ((differentiable_sinhTwoPi _).differentiableAt.comp _
    (differentiableAt_pi.1 differentiableAt_id v)) (Or.inl (by simpa using h1))

end Plumbing
