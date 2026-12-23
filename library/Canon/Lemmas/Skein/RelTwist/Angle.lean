import Canon.Lemmas.Tangle.FramingClass

/-!
# Angles of periodic plane fields

Two facts of real analysis about the direction of a plane vector that depends on a real
parameter, used to count the turns of one framing of a closed curve against another.

A smooth periodic family of nonzero vectors of the plane has smooth polar coordinates: a
periodic logarithm of the length and an angle that increases by an integer number of full turns
over a period. A continuous angle that never takes a value `π + 2 π m` stays in an interval of
length less than a full turn.

## Main statements

* `Skein.RelTwist.exists_polar_lift`: smooth polar coordinates of a smooth periodic family of
  nonzero vectors of the plane.
* `Skein.RelTwist.abs_sub_lt_two_pi`: a continuous angle that avoids the odd multiples of `π`
  varies by less than `2 π`.
-/

open scoped ContDiff

namespace Skein.RelTwist

/-- **Smooth polar coordinates with a quasi-period.** Let `x` and `y` be smooth real functions
of period `T` that do not vanish together. Then `x = exp ρ * cos φ` and `y = exp ρ * sin φ` for
smooth functions `ρ` and `φ`, where `ρ` has the period `T` and `φ` increases by an integer
number `k` of full turns over a period. -/
theorem exists_polar_lift {x y : ℝ → ℝ} {T : ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxy : ∀ s, x s ≠ 0 ∨ y s ≠ 0) (hxT : ∀ s, x (s + T) = x s) (hyT : ∀ s, y (s + T) = y s) :
    ∃ (ρ φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ φ ∧
      (∀ s, x s = Real.exp (ρ s) * Real.cos (φ s)) ∧
      (∀ s, y s = Real.exp (ρ s) * Real.sin (φ s)) ∧
      (∀ s, ρ (s + T) = ρ s) ∧ ∀ s, φ (s + T) = φ s + 2 * Real.pi * k := by
  -- the complex function `x + i y` and its smooth logarithm
  set z : ℝ → ℂ := fun s => (x s : ℂ) + (y s : ℂ) * Complex.I with hz
  have hzs : ContDiff ℝ ∞ z :=
    (Complex.ofRealCLM.contDiff.comp hx).add
      ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)
  have hz0 : ∀ s, z s ≠ 0 := by
    intro s h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [hz] at hre him
    rcases hxy s with h | h
    · exact h hre
    · exact h him
  have hzT : ∀ s, z (s + T) = z s := fun s => by simp only [hz, hxT, hyT]
  obtain ⟨L, hLs, -, hL⟩ := TangleB.Curve.exists_contDiff_log hzs hz0
  set c₀ : ℂ := Complex.log (z 0) with hc₀
  have hexp : ∀ s, z s = Complex.exp (c₀ + L s) := fun s => by
    rw [Complex.exp_add, hc₀, Complex.exp_log (hz0 0)]
    exact hL s
  -- the logarithm changes by a constant multiple of `2 π i` over a period
  set g : ℝ → ℂ := fun s => L (s + T) - L s with hg
  have hgs : ContDiff ℝ ∞ g := (hLs.comp (contDiff_id.add contDiff_const)).sub hLs
  have hgd : Differentiable ℝ g := hgs.differentiable (by simp)
  have hg1 : ∀ s, Complex.exp (g s) = 1 := by
    intro s
    have h1 := hexp (s + T)
    rw [hzT s, hexp s] at h1
    have h2 : Complex.exp (c₀ + L (s + T)) = Complex.exp (c₀ + L s) * Complex.exp (g s) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [hg]
      ring
    rw [h2] at h1
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [mul_one]; exact h1)).symm
  have hg' : ∀ s, deriv g s = 0 := by
    intro s
    have h1 : HasDerivAt (fun s => Complex.exp (g s)) (Complex.exp (g s) * deriv g s) s :=
      (hgd s).hasDerivAt.cexp
    have h2 : (fun s => Complex.exp (g s)) = fun _ => (1 : ℂ) := funext hg1
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const s (1 : ℂ))
    exact (mul_eq_zero.1 h3).resolve_left (Complex.exp_ne_zero _)
  have hgc : ∀ s, g s = g 0 := fun s => is_const_of_deriv_eq_zero hgd hg' s 0
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hg1 0)
  have hLT : ∀ s, L (s + T) = L s + k * (2 * Real.pi * Complex.I) := fun s => by
    have h1 := hgc s
    rw [hk] at h1
    simp only [hg] at h1
    linear_combination h1
  refine ⟨fun s => (c₀ + L s).re, fun s => (c₀ + L s).im, k,
    Complex.reCLM.contDiff.comp (contDiff_const.add hLs),
    Complex.imCLM.contDiff.comp (contDiff_const.add hLs), fun s => ?_, fun s => ?_, fun s => ?_,
    fun s => ?_⟩
  · have h1 := congrArg Complex.re (hexp s)
    rw [Complex.exp_re] at h1
    simpa [hz] using h1
  · have h1 := congrArg Complex.im (hexp s)
    rw [Complex.exp_im] at h1
    simpa [hz] using h1
  · simp [hLT s]
  · simp only [hLT s, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-- **A continuous angle that avoids the odd multiples of `π`.** A continuous real function
that never takes a value `π + 2 π m`, `m` an integer, varies by less than `2 π`. -/
theorem abs_sub_lt_two_pi {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hne : ∀ (s : ℝ) (m : ℤ), ψ s ≠ Real.pi + 2 * Real.pi * m) (s s' : ℝ) :
    |ψ s - ψ s'| < 2 * Real.pi := by
  have hpi := Real.pi_pos
  -- between two values at distance at least `2 π` lies an odd multiple of `π`
  have key : ∀ a b : ℝ, ψ a + 2 * Real.pi ≤ ψ b → False := by
    intro a b hab
    set m : ℤ := ⌈(ψ a - Real.pi) / (2 * Real.pi)⌉ with hm
    have h1 : (ψ a - Real.pi) / (2 * Real.pi) ≤ m := Int.le_ceil _
    have h2 : (m : ℝ) < (ψ a - Real.pi) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have h3 : ψ a ≤ Real.pi + 2 * Real.pi * m := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 h1
      linarith
    have h4 : Real.pi + 2 * Real.pi * m < ψ a + 2 * Real.pi := by
      have : (m : ℝ) - 1 < (ψ a - Real.pi) / (2 * Real.pi) := by linarith
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 this
      linarith
    have hmem : Real.pi + 2 * Real.pi * m ∈ Set.uIcc (ψ a) (ψ b) :=
      Set.mem_uIcc.2 (Or.inl ⟨h3, by linarith⟩)
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (hψ.continuousOn (s := Set.uIcc a b)) hmem
    exact hne c m hc
  rw [abs_lt]
  constructor
  · by_contra h
    exact key s s' (by linarith [not_lt.1 h])
  · by_contra h
    exact key s' s (by linarith [not_lt.1 h])

end Skein.RelTwist
