import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# Tracial functionals dominated by the trace of a factor

Let `M` be a factor with a faithful normal trace `τ` (`VonNeumannAlgebra.IsTrace`).

* `VonNeumannAlgebra.norm_sq_le_of_star_mul_self_nonneg`: the Cauchy–Schwarz inequality
  `|χ a|² ≤ χ 1 · χ (a⋆ a)` for a positive functional on a complex star-algebra;
* `VonNeumannAlgebra.IsTrace.exists_mul_eq_of_le`: a functional dominated by a trace is
  `τ (h ·)`;
* `VonNeumannAlgebra.IsTrace.eq_smul_of_le`: a linear functional `χ` on `M` with
  `χ (x * y) = χ (y * x)` and `0 ≤ χ (x⋆ x) ≤ τ (x⋆ x)` equals `χ 1 • τ`.

No continuity of `χ` is assumed: domination gives `|χ a|² ≤ χ 1 · τ (a⋆ a)`, so `χ` is given by a
vector of the Hilbert space of `τ`; the Radon–Nikodym lemma `VonNeumannAlgebra.exists_radonNikodym`
writes `χ = τ (h ·)` with `h` in `M`, and `h` is central because `χ` is tracial.
-/

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

/-- **Cauchy–Schwarz inequality at the unit** for a positive functional `χ` on a complex
star-algebra: `|χ a|² ≤ χ 1 · χ (a⋆ a)`. -/
theorem norm_sq_le_of_star_mul_self_nonneg {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (χ : A →ₗ[ℂ] ℂ) (hpos : ∀ x : A, ∃ r : ℝ, 0 ≤ r ∧ χ (star x * x) = r)
    (a : A) : ‖χ a‖ ^ 2 ≤ (χ 1).re * (χ (star a * a)).re := by
  have hexp : ∀ l : ℂ, χ (star (a - l • (1 : A)) * (a - l • (1 : A))) =
      χ (star a * a) - l * χ (star a) - starRingEnd ℂ l * χ a + starRingEnd ℂ l * l * χ 1 := by
    intro l
    have h1 : star (a - l • (1 : A)) * (a - l • (1 : A)) =
        star a * a - l • star a - starRingEnd ℂ l • a + (starRingEnd ℂ l * l) • (1 : A) := by
      rw [star_sub, star_smul, star_one, sub_mul, mul_sub, mul_sub, mul_smul_comm, mul_one,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_smul]
      simp only [Complex.star_def]
      abel
    rw [h1, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  obtain ⟨rp, hrp0, hrp⟩ := hpos a
  obtain ⟨rq, hrq0, hrq⟩ := hpos 1
  rw [star_one, one_mul] at hrq
  obtain ⟨r1, -, hr1⟩ := hpos (a - (1 : ℂ) • (1 : A))
  obtain ⟨r2, -, hr2⟩ := hpos (a - Complex.I • (1 : A))
  rw [hexp, hrp, hrq] at hr1 hr2
  have him : (χ a).im + (χ (star a)).im = 0 := by
    have := congrArg Complex.im hr1
    simp at this
    linarith
  have hre : (χ a).re = (χ (star a)).re := by
    have := congrArg Complex.im hr2
    simp at this
    linarith
  have hquad : ∀ t : ℝ, 0 ≤ (Complex.normSq (χ a) * rq) * (t * t) +
      (-2 * Complex.normSq (χ a)) * t + rp := by
    intro t
    obtain ⟨r, hr0, hr⟩ := hpos (a - ((t : ℂ) * χ a) • (1 : A))
    rw [hexp, hrp, hrq] at hr
    have := congrArg Complex.re hr
    simp at this
    rw [Complex.normSq_apply]
    have h1 : (χ (star a)).im = -(χ a).im := by linarith
    rw [← hre, h1] at this
    have h2 : ((χ a).re * (χ a).re + (χ a).im * (χ a).im) * rq * (t * t) +
        -2 * ((χ a).re * (χ a).re + (χ a).im * (χ a).im) * t + rp = r := by
      rw [← this]
      ring
    rw [h2]
    exact hr0
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hn : 0 ≤ Complex.normSq (χ a) := Complex.normSq_nonneg _
  rw [hrq, hrp, Complex.ofReal_re, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
  by_contra hlt
  rw [not_le] at hlt
  have hpos' : 0 < Complex.normSq (χ a) := lt_of_le_of_lt (mul_nonneg hrq0 hrp0) hlt
  nlinarith [hd, hlt, hpos']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- **A functional dominated by a trace has a Radon–Nikodym derivative.** A linear functional `χ`
on `M` with `0 ≤ χ (x⋆ x) ≤ τ (x⋆ x)` is `τ (h ·)` for some `h` in `M`; neither continuity of `χ`
nor traciality is assumed, and `M` need not be a factor. -/
theorem IsTrace.exists_mul_eq_of_le (hτ : M.IsTrace τ) (χ : M.toStarSubalgebra →ₗ[ℂ] ℂ)
    (hpos : ∀ x : M.toStarSubalgebra, ∃ r : ℝ, 0 ≤ r ∧
      r ≤ (τ (star (x : H →L[ℂ] H) * x)).re ∧ χ (star x * x) = r) :
    ∃ h ∈ M, ∀ x : M.toStarSubalgebra, χ x = τ (h * x) := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have htr : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a) := fun a ha b hb => by
    rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]
  -- the map `a ↦ (a Ξ_n)_n` on `M`
  let e : M.toStarSubalgebra →ₗ[ℂ] lp (fun _ : ℕ => H) 2 :=
    { toFun := fun a => ampApply Ξ (a : H →L[ℂ] H)
      map_add' := fun a b => ampApply_add Ξ a b
      map_smul' := fun c a => ampApply_smul Ξ c a }
  have he : ∀ a : M.toStarSubalgebra, e a = ampApply Ξ (a : H →L[ℂ] H) := fun a => rfl
  have hinj : Function.Injective e := by
    intro a b hab
    have h0 : ampApply Ξ ((a : H →L[ℂ] H) - b) = 0 := by
      rw [ampApply_sub]
      exact sub_eq_zero.mpr hab
    exact Subtype.ext (sub_eq_zero.mp (hΞf _ (sub_mem a.2 b.2) h0))
  obtain ⟨rq, hrq0, -, hrq⟩ := hpos 1
  rw [star_one, one_mul] at hrq
  have hbound : ∀ a : M.toStarSubalgebra, ‖χ a‖ ≤ Real.sqrt rq * ‖e a‖ := by
    intro a
    have h1 := norm_sq_le_of_star_mul_self_nonneg χ
      (fun x => (hpos x).imp fun r h => ⟨h.1, h.2.2⟩) a
    obtain ⟨r, hr0, hrle, hr⟩ := hpos a
    have h2 : (τ (star (a : H →L[ℂ] H) * a)).re = ‖e a‖ ^ 2 := by
      rw [hΞ _ (mul_mem (star_mem a.2) a.2), vecSum_star_mul_self, he]
      exact Complex.ofReal_re _
    rw [hrq, hr, Complex.ofReal_re, Complex.ofReal_re] at h1
    rw [h2] at hrle
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt hrq0]
    exact h1.trans (mul_le_mul_of_nonneg_left hrle hrq0)
  -- `χ` as a bounded functional on the range, extended and represented by a vector
  let eq := LinearEquiv.ofInjective e hinj
  have heq : ∀ v : LinearMap.range e, e (eq.symm v) = v := fun v =>
    congrArg Subtype.val (eq.apply_symm_apply v)
  let f₀ : LinearMap.range e →ₗ[ℂ] ℂ := χ ∘ₗ eq.symm.toLinearMap
  have hf₀ : ∀ v : LinearMap.range e, ‖f₀ v‖ ≤ Real.sqrt rq * ‖v‖ := by
    intro v
    have := hbound (eq.symm v)
    rwa [heq] at this
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range e) (f₀.mkContinuous _ hf₀)
  set ζ := (InnerProductSpace.toDual ℂ (lp (fun _ : ℕ => H) 2)).symm g with hζ
  have hζχ : ∀ a : M.toStarSubalgebra, ⟪ζ, ampApply Ξ (a : H →L[ℂ] H)⟫_ℂ = χ a := by
    intro a
    rw [hζ, InnerProductSpace.toDual_symm_apply]
    have h1 := hg ⟨e a, LinearMap.mem_range_self e a⟩
    rw [LinearMap.mkContinuous_apply] at h1
    have h2 : eq.symm ⟨e a, LinearMap.mem_range_self e a⟩ = a := by
      apply hinj
      rw [heq]
    rw [← he]
    exact h1.trans (congrArg χ h2)
  -- the Radon–Nikodym derivative
  obtain ⟨h, hhM, -, -, hh⟩ := exists_radonNikodym M Ξ ζ htr hΞf (by
    intro a ha ha0
    have hb : CFC.sqrt a ∈ M := sqrt_mem M ha
    obtain ⟨r, hr0, hrle, hr⟩ := hpos ⟨CFC.sqrt a, hb⟩
    have hsq : star (CFC.sqrt a) * CFC.sqrt a = a := by
      rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha0]
    have h1 : ⟪ζ, ampApply Ξ a⟫_ℂ = r := by
      rw [← hr]
      have h2 : (⟨a, ha⟩ : M.toStarSubalgebra) = star ⟨CFC.sqrt a, hb⟩ * ⟨CFC.sqrt a, hb⟩ :=
        Subtype.ext hsq.symm
      rw [← h2]
      exact hζχ ⟨a, ha⟩
    rw [h1]
    refine ⟨Complex.zero_le_real.mpr hr0, ?_⟩
    have h3 : vecSum Ξ a = ((vecSum Ξ a).re : ℂ) := by
      have := vecSum_nonneg Ξ ha0
      rw [Complex.nonneg_iff] at this
      exact Complex.ext rfl (by simpa using this.2.symm)
    rw [h3, Complex.real_le_real]
    simp only [hsq] at hrle
    rwa [hΞ a ha] at hrle)
  refine ⟨h, hhM, fun a => ?_⟩
  rw [← hζχ a, hh a a.2, hΞ _ (mul_mem hhM a.2)]

/-- **A tracial functional dominated by the trace of a factor is a multiple of the trace.** Let
`M` be a factor with trace `τ` and `χ` a linear functional on `M` with `χ (x * y) = χ (y * x)`
and `0 ≤ χ (x⋆ x) ≤ τ (x⋆ x)`. Then `χ = χ 1 • τ` on `M`; no continuity of `χ` is assumed. -/
theorem IsTrace.eq_smul_of_le (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (χ : M.toStarSubalgebra →ₗ[ℂ] ℂ) (hχ : ∀ x y, χ (x * y) = χ (y * x))
    (hpos : ∀ x : M.toStarSubalgebra, ∃ r : ℝ, 0 ≤ r ∧
      r ≤ (τ (star (x : H →L[ℂ] H) * x)).re ∧ χ (star x * x) = r) :
    ∀ x : M.toStarSubalgebra, χ x = χ 1 * τ x := by
  obtain ⟨h, hhM, hh⟩ := hτ.exists_mul_eq_of_le χ hpos
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have htr : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a) := fun a ha b hb => by
    rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]
  have hχh : ∀ a : M.toStarSubalgebra, χ a = vecSum Ξ (h * a) := fun a => by
    rw [hh a, hΞ _ (mul_mem hhM a.2)]
  -- `h` is central
  have hcomm : ∀ b ∈ M, h * b = b * h := by
    intro b hb
    have key : ∀ c ∈ M, vecSum Ξ ((h * b - b * h) * c) = 0 := by
      intro c hc
      have e1 : vecSum Ξ (h * (b * c)) = vecSum Ξ (h * (c * b)) := by
        have := hχ ⟨b, hb⟩ ⟨c, hc⟩
        rw [hχh, hχh] at this
        exact this
      rw [sub_mul, vecSum_sub, mul_assoc, mul_assoc, htr b hb (h * c) (mul_mem hhM hc),
        mul_assoc, e1, sub_self]
    have hd : h * b - b * h ∈ M := sub_mem (mul_mem hhM hb) (mul_mem hb hhM)
    exact sub_eq_zero.mp (eq_zero_of_vecSum_mul_star M Ξ hΞf hd (key _ (star_mem hd)))
  have hcent : h ∈ M.commutant := by
    rw [mem_commutant_iff]
    intro b hb
    exact (hcomm b hb).symm
  obtain ⟨c, hc⟩ := hM h hhM hcent
  have hval : ∀ a : M.toStarSubalgebra, χ a = c * τ a := by
    intro a
    rw [hχh, hc, smul_mul_assoc, one_mul, vecSum_smul, ← hΞ _ a.2]
  intro x
  have h1 := hval 1
  rw [show ((1 : M.toStarSubalgebra) : H →L[ℂ] H) = 1 from rfl, hτ.map_one, mul_one] at h1
  rw [h1, hval x]

end VonNeumannAlgebra
