import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.LFunction

noncomputable section

namespace Real.GLTwo

/-- The parameters `(s, m)` are determined by the quasi-character `|t|^s (t/|t|)^m`. -/
theorem quasiChar_params_injective {s s' : ℂ} {m m' : ZMod 2}
    (h : quasiChar s m = quasiChar s' m') : s = s' ∧ m = m' := by
  have hv (t : ℝˣ) : Complex.exp (s * Real.log t) * (((t : ℝ) / |(t : ℝ)| : ℝ) : ℂ) ^ m.val =
      Complex.exp (s' * Real.log t) * (((t : ℝ) / |(t : ℝ)| : ℝ) : ℂ) ^ m'.val :=
    congrArg Units.val (DFunLike.congr_fun h t)
  constructor
  · have hx (x : ℝ) : Complex.exp (s * x) = Complex.exp (s' * x) := by
      have := hv (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
      simpa [abs_of_pos (Real.exp_pos x), div_self (Real.exp_pos x).ne'] using this
    have hd (c : ℂ) : HasDerivAt (fun x : ℝ => Complex.exp (c * x)) c 0 := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_mul c).cexp
    exact (hd s).unique (by simpa only [hx] using hd s')
  · have := hv (-1)
    simp only [Units.val_neg, Units.val_one, Real.log_neg_eq_log, Real.log_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, abs_neg, abs_one, div_one,
      Complex.ofReal_neg, Complex.ofReal_one] at this
    apply ZMod.val_injective
    have h1 := ZMod.val_lt m
    have h2 := ZMod.val_lt m'
    rcases (by omega : m.val = 0 ∨ m.val = 1) with e1 | e1 <;>
      rcases (by omega : m'.val = 0 ∨ m'.val = 1) with e2 | e2 <;>
      rw [e1, e2] at this ⊢ <;> norm_num at this

/-- `parameters (quasiChar s m) = (s, m)`. -/
theorem parameters_quasiChar_eq (s : ℂ) (m : ZMod 2) : parameters (quasiChar s m) = (s, m) := by
  have h : ∃ p : ℂ × ZMod 2, quasiChar s m = quasiChar p.1 p.2 := ⟨(s, m), rfl⟩
  rw [parameters, dif_pos h]
  obtain ⟨h1, h2⟩ := quasiChar_params_injective h.choose_spec
  exact Prod.ext h1.symm h2.symm

/-- The trivial quasi-character has parameters `(0, 0)`. -/
theorem parameters_one_eq : parameters 1 = (0, 0) := by
  have h : quasiChar 0 0 = 1 := by ext t; simp [quasiChar]
  rw [← h, parameters_quasiChar_eq]

end Real.GLTwo

namespace Complex

/-- `d/dt e^{ct} = c` at `t = 0`, `t` real. -/
theorem deriv_exp_ofReal_mul (c : ℂ) : deriv (fun t : ℝ => exp (c * t)) 0 = c := by
  have hd : HasDerivAt (fun x : ℝ => exp (c * x)) c 0 := by
    simpa using ((ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_mul c).cexp
  exact hd.deriv

/-- `d/dt eᵗ = 1` at `t = 0`, `t` real. -/
theorem deriv_exp_ofReal : deriv (fun t : ℝ => exp t) 0 = 1 := by
  simpa using deriv_exp_ofReal_mul 1

/-- `d/dt e^{-ct} = -c` at `t = 0`, `t` real (the form `simp` leaves `conj (e^{ct})` in). -/
theorem deriv_exp_neg_ofReal_mul (c : ℂ) : deriv (fun t : ℝ => exp (-(c * t))) 0 = -c := by
  simpa using deriv_exp_ofReal_mul (-c)

end Complex

namespace Real

open GLTwo

/-- For the trivial quasi-character of `ℝ^×`, `L(s, 1) = π^{-s/2} Γ(s/2)`. -/
theorem tateLFactor_one (s : ℂ) :
    tateLFactor 1 s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  rw [tateLFactor, parameters_one_eq]
  simp [Complex.Gammaℝ_def]

/-- The source's formula: `L(s, |x|^r (sgn x)^m) = Γ_ℝ(s + r + m)` for every `(r, m)`. -/
theorem tateLFactor_quasiChar (r : ℂ) (m : ZMod 2) (s : ℂ) :
    tateLFactor (quasiChar r m) s = Complex.Gammaℝ (s + r + m.val) := by
  rw [tateLFactor, parameters_quasiChar_eq]

/-- `L(s, sgn) = Γ_ℝ(s + 1)`: the sign character shifts by one. -/
theorem tateLFactor_sgn (s : ℂ) : tateLFactor (quasiChar 0 1) s = Complex.Gammaℝ (s + 1) := by
  rw [tateLFactor_quasiChar, show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, add_zero]

/-- `ε(s, 1, ψ_u) = |u|^{s - 1/2}`. -/
theorem tateEpsilonFactor_one (u : ℝˣ) (s : ℂ) :
    tateEpsilonFactor 1 u s = ((|(u : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) := by
  rw [tateEpsilonFactor, parameters_one_eq]
  simp

/-- `ε(s, 1, ψ_1) = 1` for `ψ_1(x) = e^{2πix}`. -/
theorem tateEpsilonFactor_one_one (s : ℂ) : tateEpsilonFactor 1 1 s = 1 := by
  rw [tateEpsilonFactor_one]
  simp

/-- `ε(s, 1, ψ_2) = 2^{s - 1/2}`: the exponent is `s - 1/2`, not `1/2 - s`. -/
theorem tateEpsilonFactor_one_two (s : ℂ) :
    tateEpsilonFactor 1 (Units.mk0 2 two_ne_zero) s = 2 ^ (s - 1 / 2) := by
  rw [tateEpsilonFactor_one]
  simp

/-- `ε(s, sgn, ψ_u) = |u|^{s - 1/2} · i sgn u`. -/
theorem tateEpsilonFactor_sgn (u : ℝˣ) (s : ℂ) :
    tateEpsilonFactor (quasiChar 0 1) u s =
      ((|(u : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) * (Complex.I * (((u : ℝ) / |(u : ℝ)| : ℝ) : ℂ)) := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp only [tateEpsilonFactor, parameters_quasiChar_eq, add_zero, h1, pow_one]

/-- `ε(s, sgn, ψ_{-1}) = -i`: the sign of `u` enters. -/
theorem tateEpsilonFactor_sgn_neg_one (s : ℂ) :
    tateEpsilonFactor (quasiChar 0 1) (-1) s = -Complex.I := by
  rw [tateEpsilonFactor_sgn]
  simp

end Real

namespace Complex

/-- Over `ℂ`: `L(s, 1) = Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)`. -/
theorem tateLFactor_one (s : ℂ) : tateLFactor 1 s = Gammaℂ s := by
  simp [tateLFactor]

/-- `L(s, z ↦ z) = Γ_ℂ(s + 1)` (`r = 0`, `m = 1`, `n = 0`). -/
theorem tateLFactor_id (s : ℂ) : tateLFactor (MonoidHom.id ℂˣ) s = Gammaℂ (s + 1) := by
  simp only [tateLFactor, MonoidHom.id_apply, Units.val_mk0, deriv_exp_ofReal,
    deriv_exp_ofReal_mul, norm_I, ofReal_one]
  norm_num

/-- `L(s, z ↦ z̄) = Γ_ℂ(s + 1)` (`m = 0`, `n = 1`): the shift is `m + n`, not `m - n`. -/
theorem tateLFactor_conj (s : ℂ) :
    tateLFactor (Units.map (starRingEnd ℂ).toMonoidHom) s = Gammaℂ (s + 1) := by
  simp [tateLFactor, ← exp_conj, deriv_exp_ofReal, deriv_exp_neg_ofReal_mul]

/-- `ε(s, 1, ψ_w) = |w|_ℂ^{s - 1/2}`, `|w|_ℂ = w w̄`. -/
theorem tateEpsilonFactor_one (w : ℂˣ) (s : ℂ) :
    tateEpsilonFactor 1 w s = ((normSq (w : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2) := by
  simp [tateEpsilonFactor]

/-- `ε(s, 1, ψ_1) = 1`. -/
theorem tateEpsilonFactor_one_one (s : ℂ) : tateEpsilonFactor 1 1 s = 1 := by
  rw [tateEpsilonFactor_one]
  simp

/-- `ε(s, 1, ψ_2) = 4^{s - 1/2}`: the normalised absolute value `|2|_ℂ = 4`, not `|2| = 2`. -/
theorem tateEpsilonFactor_one_two (s : ℂ) :
    tateEpsilonFactor 1 (Units.mk0 2 two_ne_zero) s = 4 ^ (s - 1 / 2) := by
  rw [tateEpsilonFactor_one, Units.val_mk0, show normSq (2 : ℂ) = 4 by norm_num [normSq_apply]]
  norm_num

/-- `ε(s, z ↦ z̄, ψ_1) = i^{m+n} = i` (`m = 0`, `n = 1`), not `i^{m-n} = -i`. -/
theorem tateEpsilonFactor_conj_one (s : ℂ) :
    tateEpsilonFactor (Units.map (starRingEnd ℂ).toMonoidHom) 1 s = I := by
  simp [tateEpsilonFactor, ← exp_conj, deriv_exp_neg_ofReal_mul]

end Complex

namespace Real.GLTwo

/-- `L(s, π(1, 1)) = L(s, 1)² = (π^{-s/2} Γ(s/2))²`. -/
theorem principalLFactor_one_one (s : ℂ) :
    principalLFactor 1 1 s = ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) ^ 2 := by
  rw [principalLFactor, Real.tateLFactor_one, sq]

/-- `L(s, π(1, sgn)) = Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)` (duplication formula). -/
theorem principalLFactor_one_sgn (s : ℂ) :
    principalLFactor 1 (quasiChar 0 1) s = Complex.Gammaℂ s := by
  rw [principalLFactor, Real.tateLFactor_one, ← Complex.Gammaℝ_def, Real.tateLFactor_sgn,
    Complex.Gammaℝ_mul_Gammaℝ_add_one]

/-- The source's overlap `π(1_ℂ) ≅ π(1, sgn)`: `L(s, π(1, sgn)) = L(s, 1_ℂ)`. -/
theorem principalLFactor_one_sgn_eq :
    principalLFactor 1 (quasiChar 0 1) = Complex.tateLFactor 1 := by
  funext s
  rw [principalLFactor_one_sgn, Complex.tateLFactor_one]

/-- `ε(s, π(1, 1), ψ_1) = 1`. -/
theorem principalEpsilonFactor_one_one_one (s : ℂ) : principalEpsilonFactor 1 1 1 s = 1 := by
  rw [principalEpsilonFactor, Real.tateEpsilonFactor_one_one, one_mul]

/-- `ε(s, π(1, sgn), ψ_{-1}) = -i`. -/
theorem principalEpsilonFactor_one_sgn_neg_one (s : ℂ) :
    principalEpsilonFactor 1 (quasiChar 0 1) (-1) s = -Complex.I := by
  rw [principalEpsilonFactor, Real.tateEpsilonFactor_sgn_neg_one, Real.tateEpsilonFactor_one]
  simp

/-- The source's overlap `π(1_ℂ) ≅ π(1, sgn)`: `λ(ℂ/ℝ, ψ_u) ε(s, 1_ℂ, ψ_{ℂ/ℝ}) =
ε(s, 1, ψ_u) ε(s, sgn, ψ_u)` for every `u ≠ 0`, which fixes `λ(ℂ/ℝ, ψ_u) = i sgn u`. -/
theorem discreteEpsilonFactor_one_eq (u : ℝˣ) (s : ℂ) :
    discreteEpsilonFactor 1 u s = principalEpsilonFactor 1 (quasiChar 0 1) u s := by
  rw [discreteEpsilonFactor, principalEpsilonFactor, Complex.tateEpsilonFactor_one,
    Real.tateEpsilonFactor_one, Real.tateEpsilonFactor_sgn]
  have h : Complex.normSq ((Units.map Complex.ofRealHom.toMonoidHom u : ℂˣ) : ℂ) =
      |(u : ℝ)| * |(u : ℝ)| := by
    rw [abs_mul_abs_self]
    exact Complex.normSq_ofReal _
  rw [h, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
  ring

/-- `ε(s, π(1_ℂ), ψ_{-1}) = -i`. -/
theorem discreteEpsilonFactor_one_neg_one (s : ℂ) :
    discreteEpsilonFactor 1 (-1) s = -Complex.I := by
  rw [discreteEpsilonFactor_one_eq, principalEpsilonFactor_one_sgn_neg_one]

/-- The weight-2 discrete series `π(z ↦ z)` has `ε(s, π, ψ_1) = i · i = -1 = i^k`, `k = 2`. -/
theorem discreteEpsilonFactor_id_one (s : ℂ) :
    discreteEpsilonFactor (MonoidHom.id ℂˣ) 1 s = -1 := by
  simp [discreteEpsilonFactor, Complex.tateEpsilonFactor, Complex.deriv_exp_ofReal_mul]

end Real.GLTwo

namespace Complex.GLTwo

/-- `L(s, π(1, 1)) = L(s, 1)² = Γ_ℂ(s)²`. -/
theorem principalLFactor_one_one (s : ℂ) : principalLFactor 1 1 s = Gammaℂ s ^ 2 := by
  rw [principalLFactor, tateLFactor_one, sq]

/-- `L(s, π(1, z ↦ z)) = Γ_ℂ(s) Γ_ℂ(s + 1)`: both characters enter. -/
theorem principalLFactor_one_id (s : ℂ) :
    principalLFactor 1 (MonoidHom.id ℂˣ) s = Gammaℂ s * Gammaℂ (s + 1) := by
  rw [principalLFactor, tateLFactor_one, tateLFactor_id]

/-- `ε(s, π(1, 1), ψ_1) = 1`. -/
theorem principalEpsilonFactor_one_one_one (s : ℂ) : principalEpsilonFactor 1 1 1 s = 1 := by
  rw [principalEpsilonFactor, tateEpsilonFactor_one_one, one_mul]

/-- `ε(s, π(1, z ↦ z̄), ψ_1) = 1 · i = i`: both characters enter. -/
theorem principalEpsilonFactor_one_conj_one (s : ℂ) :
    principalEpsilonFactor 1 (Units.map (starRingEnd ℂ).toMonoidHom) 1 s = I := by
  rw [principalEpsilonFactor, tateEpsilonFactor_one_one, tateEpsilonFactor_conj_one, one_mul]

end Complex.GLTwo

