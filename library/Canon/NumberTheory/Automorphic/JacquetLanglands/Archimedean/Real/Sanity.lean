import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.Real
import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra.Sanity
import Mathlib.Analysis.Real.Pi.Irrational

noncomputable section

open Matrix UniversalEnvelopingAlgebra MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Real.GLTwo

/-- `quasiChar 1 1` is the inclusion `t ↦ t`. -/
theorem quasiChar_one_one (t : ℝˣ) : ((quasiChar 1 1 t : ℂˣ) : ℂ) = (t : ℝ) := by
  change Complex.exp (1 * Real.log t) * (((t : ℝ) / |(t : ℝ)| : ℝ) : ℂ) ^ (1 : ZMod 2).val = _
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, one_mul, ← Complex.ofReal_exp,
    Real.exp_log_eq_abs t.ne_zero, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (abs_ne_zero.2 t.ne_zero)]

/-- The parameters `(s, m)` are determined by the quasi-character. -/
theorem quasiChar_injective {s s' : ℂ} {m m' : ZMod 2} (h : quasiChar s m = quasiChar s' m') :
    s = s' ∧ m = m' := by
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
theorem parameters_quasiChar (s : ℂ) (m : ZMod 2) : parameters (quasiChar s m) = (s, m) := by
  have h : ∃ p : ℂ × ZMod 2, quasiChar s m = quasiChar p.1 p.2 := ⟨(s, m), rfl⟩
  rw [parameters, dif_pos h]
  obtain ⟨h1, h2⟩ := quasiChar_injective h.choose_spec
  exact Prod.ext h1.symm h2.symm

/-- `s = s₁ - s₂` and `m = m₁ - m₂` for `μᵢ = |t|^{sᵢ} (t/|t|)^{mᵢ}`. -/
theorem pairExponent_quasiChar (s₁ s₂ : ℂ) (m₁ m₂ : ZMod 2) :
    pairExponent (quasiChar s₁ m₁) (quasiChar s₂ m₂) = s₁ - s₂ ∧
      pairParity (quasiChar s₁ m₁) (quasiChar s₂ m₂) = m₁ - m₂ := by
  simp [pairExponent, pairParity, parameters_quasiChar]

theorem quasiChar_zero_zero : quasiChar 0 0 = 1 := by ext t; simp [quasiChar]

theorem parameters_one : parameters 1 = (0, 0) := by
  rw [← quasiChar_zero_zero, parameters_quasiChar]

/-- `t ↦ t^p sgn t` is not trivial for `p ≠ 0`. -/
theorem quasiChar_ne_one {p : ℤ} (hp : p ≠ 0) (m : ZMod 2) : quasiChar p m ≠ 1 := by
  intro h
  have := congrArg Units.val (DFunLike.congr_fun h (Units.mk0 2 two_ne_zero))
  simp only [quasiChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, MonoidHom.one_apply,
    Units.val_one] at this
  rw [abs_of_pos two_pos, div_self two_ne_zero, Complex.ofReal_one, one_pow, mul_one,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_eq_one,
    Real.exp_eq_one_iff] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · exact hp (by exact_mod_cast h0)
  · exact (Real.log_pos one_lt_two).ne' h0

theorem rot_entries {L : Matrix (Fin 2) (Fin 2) ℝ} (hO : star L * L = 1) (hd : L.det = 1) :
    L 1 1 = L 0 0 ∧ L 1 0 = -L 0 1 ∧ L 0 0 ^ 2 + L 0 1 ^ 2 = 1 := by
  have h1 := congrFun (congrFun hO 0) 0
  have h2 := congrFun (congrFun hO 1) 1
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq] at h1 h2
  rw [Matrix.det_fin_two] at hd
  have s1 : (L 0 0 - L 1 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (L 0 0 - L 1 1), sq_nonneg (L 0 1 + L 1 0)]
  have s2 : (L 0 1 + L 1 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (L 0 0 - L 1 1), sq_nonneg (L 0 1 + L 1 0)]
  have e1 : L 1 1 = L 0 0 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 s1]
  have e2 : L 1 0 = -L 0 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 s2]
  refine ⟨e1, e2, ?_⟩
  rw [e2] at h1
  linear_combination h1

theorem specialOrthogonal_entries (k : specialOrthogonal) :
    ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
    ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      -((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ∧
    ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 = 1 ∧
    GeneralLinearGroup.det (k : GL (Fin 2) ℝ) = 1 := by
  obtain ⟨hu, hl⟩ := Subgroup.mem_inf.1 k.2
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.1 hu
  have hO : star ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [show ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = u from (congrArg Units.val hu).symm]
    exact Unitary.star_mul_self_of_mem u.2
  have hdet : GeneralLinearGroup.det (k : GL (Fin 2) ℝ) = 1 := MonoidHom.mem_ker.1 hl
  obtain ⟨e1, e2, e3⟩ := rot_entries hO (by
    rw [← GeneralLinearGroup.val_det_apply, hdet, Units.val_one])
  exact ⟨e1, e2, e3, hdet⟩

/-- `φ_n(gk_θ) = e^{inθ} φ_n(g)`: `φ_n` has `SO(2)`-type `n`. -/
theorem basisFunction_mul_rotation (μ₁ μ₂ : ℝˣ →* ℂˣ) (n : ℤ) (g : GL (Fin 2) ℝ)
    (k : specialOrthogonal) :
    basisFunction μ₁ μ₂ n (g * k) = circleCharacter n k * basisFunction μ₁ μ₂ n g := by
  obtain ⟨-, e2, e3, hdk⟩ := specialOrthogonal_entries k
  have h10 : ((g * k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 -
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
          ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, e2]; ring
  have h11 : ((g * k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
          ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
    obtain ⟨e1, -⟩ := specialOrthogonal_entries k
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, e1]
  have hr : iwasawaRadius (g * k) = iwasawaRadius g := by
    ext
    simp only [iwasawaRadius, Units.val_mk0, h10, h11]
    congr 1
    linear_combination
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) * e3
  have hdet : GeneralLinearGroup.det (g * (k : GL (Fin 2) ℝ)) = GeneralLinearGroup.det g := by
    rw [map_mul, hdk, mul_one]
  simp only [basisFunction, hr, hdet, h10, h11, circleCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  generalize ((iwasawaRadius g : ℝˣ) : ℝ) = r
  generalize (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c
  generalize (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d
  generalize ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = p
  generalize ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = q
  have hnum : ((c * q + d * p : ℝ) : ℂ) - ((c * p - d * q : ℝ) : ℂ) * Complex.I =
      ((p : ℂ) + q * Complex.I) * ((d : ℂ) - c * Complex.I) := by
    push_cast
    linear_combination ((q : ℂ) * c) * Complex.I_sq
  rw [hnum, mul_div_assoc, mul_zpow]
  ring

theorem iwasawaRadius_epsilon : iwasawaRadius epsilon = 1 := by
  ext; simp [iwasawaRadius, epsilon]

theorem det_epsilon : GeneralLinearGroup.det epsilon = -1 := by
  ext; simp [epsilon, GeneralLinearGroup.val_det_apply, det_fin_two]

/-- `φ_n(ε) = μ₁(-1)` (`ε = diag(-1, 1)`, so `a₁ = -1`, `a₂ = 1`, `θ = 0`). -/
theorem basisFunction_epsilon (μ₁ μ₂ : ℝˣ →* ℂˣ) (n : ℤ) :
    basisFunction μ₁ μ₂ n epsilon = μ₁ (-1) := by
  rw [basisFunction, iwasawaRadius_epsilon, det_epsilon]
  simp [epsilon]

/-- The transformation law (i) of `B(μ₁, μ₂)` for `φ_n`, `n ≡ m`. -/
theorem basisFunction_borel (μ₁ μ₂ : ℝˣ →* ℂˣ) (n : ℤ)
    (hn : ((μ₁ (-1) * μ₂ (-1) : ℂˣ) : ℂ) = (-1) ^ n) (a₁ a₂ : ℝˣ) (x : ℝ) (g : GL (Fin 2) ℝ) :
    basisFunction μ₁ μ₂ n (borelElt a₁ a₂ x * g) =
      μ₁ a₁ * μ₂ a₂ * (Real.sqrt |(a₁ : ℝ) / a₂| : ℂ) * basisFunction μ₁ μ₂ n g := by
  rw [Units.val_mul] at hn
  have hb : ((borelElt a₁ a₂ x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(a₁ : ℝ), x; 0, a₂] := rfl
  have h10 : ((borelElt a₁ a₂ x * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      a₂ * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
    simp [hb, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((borelElt a₁ a₂ x * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      a₂ * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    simp [hb, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : |(a₂ : ℝ)| ≠ 0 := abs_ne_zero.2 a₂.ne_zero
  obtain ⟨A, hAv⟩ : ∃ A : ℝˣ, (A : ℝ) = |(a₂ : ℝ)| := ⟨Units.mk0 _ hA, rfl⟩
  have hr : iwasawaRadius (borelElt a₁ a₂ x * g) = A * iwasawaRadius g := by
    ext
    simp only [iwasawaRadius, Units.val_mk0, Units.val_mul, h10, h11, hAv]
    rw [show ∀ c d : ℝ, ((a₂ : ℝ) * c) ^ 2 + ((a₂ : ℝ) * d) ^ 2 = |(a₂ : ℝ)| ^ 2 * (c ^ 2 + d ^ 2)
      from fun c d => by rw [sq_abs]; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (abs_nonneg _)]
  have hdet : GeneralLinearGroup.det (borelElt a₁ a₂ x * g) =
      a₁ * a₂ * GeneralLinearGroup.det g := by
    rw [map_mul]
    congr 1
    ext
    simp [GeneralLinearGroup.val_det_apply, hb, det_fin_two_of]
  have key : ((μ₁ (a₂ * A⁻¹) : ℂˣ) : ℂ) * μ₂ A * (((a₂ : ℝ) / A : ℝ) : ℂ) ^ n = μ₂ a₂ := by
    rcases lt_or_gt_of_ne a₂.ne_zero with h | h
    · have hA' : A = -a₂ := Units.ext (by rw [hAv, abs_of_neg h, Units.val_neg])
      have e1 : a₂ * A⁻¹ = -1 := by rw [hA', inv_neg, mul_neg, mul_inv_cancel]
      have e3 : ((a₂ : ℝ) / A : ℝ) = -1 := by rw [hAv, abs_of_neg h, div_neg, div_self a₂.ne_zero]
      have e2 : A = -1 * a₂ := by rw [hA', neg_one_mul]
      have hw : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
      rw [e1, e3, e2, map_mul, Units.val_mul]
      push_cast
      linear_combination (((μ₂ a₂ : ℂˣ) : ℂ) * (-1 : ℂ) ^ n) * hn + ((μ₂ a₂ : ℂˣ) : ℂ) * hw
    · have hA' : A = a₂ := Units.ext (by rw [hAv, abs_of_pos h])
      rw [hA', mul_inv_cancel, map_one, div_self a₂.ne_zero]
      simp
  simp only [basisFunction, hr, hdet, h10, h11]
  generalize GeneralLinearGroup.det g = D
  generalize iwasawaRadius g = r
  generalize (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c
  generalize (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d
  have hs : Real.sqrt |((a₁ * a₂ * D : ℝˣ) : ℝ)| / ((A * r : ℝˣ) : ℝ) =
      Real.sqrt |(a₁ : ℝ) / a₂| * (Real.sqrt |(D : ℝ)| / r) := by
    have hr0 := r.ne_zero
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hAv, abs_mul, abs_mul,
      show |(a₁ : ℝ)| * |(a₂ : ℝ)| = |(a₁ : ℝ) / a₂| * |(a₂ : ℝ)| ^ 2 by
        rw [abs_div]; field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _)]
    field_simp
  have hq : (((a₂ * d : ℝ) : ℂ) - ((a₂ * c : ℝ) : ℂ) * Complex.I) / (((A * r : ℝˣ) : ℝ) : ℂ) =
      (((a₂ : ℝ) / A : ℝ) : ℂ) * (((d : ℂ) - c * Complex.I) / ((r : ℝ) : ℂ)) := by
    have hA0 : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast A.ne_zero
    have hr0 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
    rw [Units.val_mul]
    push_cast
    field_simp
  rw [hs, hq, mul_zpow]
  simp only [map_mul, mul_inv, Units.val_mul] at key ⊢
  push_cast at key ⊢
  linear_combination (((μ₁ a₁ : ℂˣ) : ℂ) * ((μ₁ D : ℂˣ) : ℂ) * ((μ₁ r⁻¹ : ℂˣ) : ℂ) *
    ((μ₂ r : ℂˣ) : ℂ) * (Real.sqrt |(a₁ : ℝ) / a₂| : ℂ) * ((Real.sqrt |(D : ℝ)| : ℂ) / (r : ℝ)) *
    (((d : ℂ) - c * Complex.I) / ((r : ℝ) : ℂ)) ^ n) * key

/-- `φ₀ ∈ B(1, 1)`. -/
theorem basisFunction_zero_mem : basisFunction 1 1 0 ∈ principalSeries 1 1 := by
  refine ⟨?_, fun a₁ a₂ x g => basisFunction_borel 1 1 0 (by simp) a₁ a₂ x g, ?_⟩
  · have hf : basisFunction 1 1 0 = fun g =>
        ((Real.sqrt |(GeneralLinearGroup.det g : ℝ)| / iwasawaRadius g : ℝ) : ℂ) := by
      funext g
      simp only [basisFunction, MonoidHom.one_apply, Units.val_one, one_mul, zpow_zero, mul_one]
    rw [hf]
    have hv : Continuous fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) :=
      Units.continuous_val
    have hdet : Continuous fun g : GL (Fin 2) ℝ => (GeneralLinearGroup.det g : ℝ) := by
      simpa [GeneralLinearGroup.val_det_apply] using hv.matrix_det
    have hrad : Continuous fun g : GL (Fin 2) ℝ => ((iwasawaRadius g : ℝˣ) : ℝ) :=
      (((hv.matrix_elem 1 0).pow 2).add ((hv.matrix_elem 1 1).pow 2)).sqrt
    exact Complex.continuous_ofReal.comp
      ((hdet.abs.sqrt).div hrad fun g => (iwasawaRadius g).ne_zero)
  · refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ basisFunction 1 1 0)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => Submodule.subset_span ?_))
    exact Set.mem_singleton_iff.2
      (funext fun g => by rw [basisFunction_mul_rotation]; simp [circleCharacter])

/-- Non-instance: the constant `1` does not transform by `|a₁/a₂|^{1/2}`. -/
theorem const_one_not_mem : (fun _ => (1 : ℂ)) ∉ principalSeries 1 1 := by
  rintro ⟨-, h, -⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := h (Units.mk0 4 (by norm_num)) 1 0 1
  norm_num [h4] at this

theorem SystemRep.ext' {V : Type*} [AddCommGroup V] [Module ℂ V] {σ τ : SystemRep V}
    (h1 : σ.act = τ.act) (h2 : σ.eps = τ.eps) : σ = τ := by
  cases σ; cases τ; cases h1; cases h2; rfl

/-- `ρ(μ₁, μ₂)` of `{A, ε}` is unique: it is determined on the generators `ι(X)` of `A` and on
`ε`. -/
theorem SystemRep.IsPrincipalSeries.unique {μ₁ μ₂ : ℝˣ →* ℂˣ}
    {ρ ρ' : SystemRep (principalSeries μ₁ μ₂)} (h : ρ.IsPrincipalSeries)
    (h' : ρ'.IsPrincipalSeries) :
    (∀ X, ρ.act (ι ℂ X) = ρ'.act (ι ℂ X)) ∧ ρ.eps = ρ'.eps :=
  ⟨fun X => LinearMap.ext fun f => Subtype.ext ((h.1 X f).trans (h'.1 X f).symm),
    LinearMap.ext fun f => Subtype.ext ((h.2 f).trans (h'.2 f).symm)⟩

/-- `ρ(μ₁, μ₂)` of `H_R` is unique. -/
theorem HeckeRep.IsPrincipalSeries.unique [MeasurableSpace (GL (Fin 2) ℝ)]
    [BorelSpace (GL (Fin 2) ℝ)] {μ : Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure] {μ₁ μ₂ : ℝˣ →* ℂˣ}
    {ρ ρ' : HeckeRep μ (principalSeries μ₁ μ₂)} (h : ρ.IsPrincipalSeries)
    (h' : ρ'.IsPrincipalSeries) : ρ = ρ' := by
  have : ρ.act = ρ'.act := LinearMap.ext fun a => LinearMap.ext fun f =>
    Subtype.ext (funext fun g => (h a f g).trans (h' a f g).symm)
  cases ρ; cases ρ'; cases this; rfl

theorem quasiChar_exp (s : ℂ) (m : ZMod 2) (t : ℝ) :
    ((quasiChar s m (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') : ℂˣ) : ℂ) =
      Complex.exp (s * t) := by
  change Complex.exp (s * Real.log (Real.exp t)) *
    (((Real.exp t / |Real.exp t| : ℝ) : ℂ)) ^ m.val = _
  rw [Real.log_exp, abs_of_pos (Real.exp_pos t), div_self (Real.exp_pos t).ne',
    Complex.ofReal_one, one_pow, mul_one]

theorem expUnit_add (x y : ℝ) : (Units.mk0 (Real.exp (x + y)) (Real.exp_pos _).ne' : ℝˣ) =
    Units.mk0 (Real.exp x) (Real.exp_pos x).ne' * Units.mk0 (Real.exp y) (Real.exp_pos y).ne' :=
  Units.ext (by simp only [Units.val_mk0, Units.val_mul, Real.exp_add])

theorem expGL_smul_one (t : ℝ) :
    expGL (t • 1) = borelElt (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')
      (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') 0 := by
  ext i j
  change NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
  rw [smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  fin_cases i <;> fin_cases j <;> rfl

/-- `1 ∈ 𝔤` acts on `B(μ₁, μ₂)` by `s₁ + s₂`: `exp(t·1) = e^t·1` is central, so
`φ(g e^t) = e^{t(s₁ + s₂)} φ(g)` (tests the sign and the complexification in `rightLie`). -/
theorem rightLie_one (s₁ s₂ : ℂ) (m₁ m₂ : ZMod 2) {φ : GL (Fin 2) ℝ → ℂ}
    (hφ : φ ∈ principalSeries (quasiChar s₁ m₁) (quasiChar s₂ m₂)) :
    rightLie 1 φ = (s₁ + s₂) • φ := by
  funext g
  have hre : (1 : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re = 1 :=
    Matrix.map_one _ Complex.zero_re Complex.one_re
  have him : (1 : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 : lieConvRight (-0) φ g = 0 := by
    simp only [lieConvRight, neg_zero, smul_zero]
    exact deriv_const _ _
  have hc (t : ℝ) : φ (g * expGL (-t • -1)) = Complex.exp ((s₁ + s₂) * t) * φ g := by
    rw [neg_smul, smul_neg, neg_neg, expGL_smul_one]
    have hcomm : g * borelElt (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')
        (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') 0 =
        borelElt (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')
          (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') 0 * g := by
      ext i j
      simp only [borelElt, Units.val_mul, GeneralLinearGroup.val_mkOfDetNeZero, Units.val_mk0]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp <;> ring
    rw [hcomm, hφ.2.1, quasiChar_exp, quasiChar_exp, Units.val_mk0, div_self (Real.exp_pos t).ne',
      abs_one, Real.sqrt_one, Complex.ofReal_one, mul_one, ← Complex.exp_add, ← add_mul]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((s₁ + s₂) * t) * φ g) ((s₁ + s₂) * φ g) 0 := by
    have := (((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_mul
      (s₁ + s₂)).cexp).mul_const (φ g)
    simpa using this
  rw [rightLie, hre, him, h0, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, ← hd.deriv]
  simp only [lieConvRight, hc]

theorem orthogonal_rows (u : orthogonal) :
    let U := ((u : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    U 0 0 ^ 2 + U 0 1 ^ 2 = 1 ∧ U 1 0 ^ 2 + U 1 1 ^ 2 = 1 ∧ U 0 0 * U 1 0 + U 0 1 * U 1 1 = 0 ∧
      |U.det| = 1 := by
  intro U
  obtain ⟨v, hv⟩ := MonoidHom.mem_range.1 u.2
  have hO : U * star U = 1 := by
    rw [show U = v from (congrArg Units.val hv).symm]
    exact Unitary.mul_star_self_of_mem v.2
  have h00 := congrFun (congrFun hO 0) 0
  have h11 := congrFun (congrFun hO 1) 1
  have h10 := congrFun (congrFun hO 1) 0
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h00 h11 h10
  have hd := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_transpose, Matrix.det_one] at hd
  refine ⟨by linear_combination h00, by linear_combination h11, by linear_combination h10, ?_⟩
  exact (pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero).1
    (by rw [sq_abs, one_pow, sq]; exact hd)

theorem basisFunction_one_one_zero_mul_orthogonal (g : GL (Fin 2) ℝ) (u : orthogonal) :
    basisFunction 1 1 0 (g * u) = basisFunction 1 1 0 g := by
  obtain ⟨e1, e2, e3, e4⟩ := orthogonal_rows u
  have hr : iwasawaRadius (g * u) = iwasawaRadius g := by
    ext
    simp only [iwasawaRadius, Units.val_mk0, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    congr 1
    linear_combination ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) * e1 +
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) * e2 +
      (2 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * e3
  have hdet : |(GeneralLinearGroup.det (g * (u : GL (Fin 2) ℝ)) : ℝ)| =
      |(GeneralLinearGroup.det g : ℝ)| := by
    rw [map_mul, Units.val_mul, abs_mul, GeneralLinearGroup.val_det_apply (u : GL (Fin 2) ℝ), e4,
      mul_one]
  simp only [basisFunction, MonoidHom.one_apply, Units.val_one, one_mul, zpow_zero, mul_one, hr,
    hdet]

theorem zero_one_mem_heckeAlgebra :
    ((0 : GL (Fin 2) ℝ → ℂ), (1 : orthogonal → ℂ)) ∈ heckeAlgebra :=
  ⟨zero_mem _, HeckeAlgebraRealSanity.one_mem_hTwo⟩

section Hecke

variable [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]

/-- `du` (the element `(0, 1) ∈ H₂` of `H_R`) fixes `φ₀ ∈ B(1, 1)` under `ρ(1, 1)`: `φ₀` is right
`O(2)`-invariant and `du` has mass `1` (tests the `H₂` half of the convolution formula). -/
theorem HeckeRep.IsPrincipalSeries.act_zero_one {μ : Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure]
    {ρ : HeckeRep μ (principalSeries 1 1)} (hρ : ρ.IsPrincipalSeries) :
    ρ.act ⟨(0, 1), zero_one_mem_heckeAlgebra⟩ ⟨basisFunction 1 1 0, basisFunction_zero_mem⟩ =
      ⟨basisFunction 1 1 0, basisFunction_zero_mem⟩ := by
  refine Subtype.ext (funext fun g => ?_)
  rw [hρ]
  simp only [Pi.zero_apply, mul_zero, integral_zero, zero_add, Pi.one_apply, mul_one,
    basisFunction_one_one_zero_mul_orthogonal, integral_const, Measure.real,
    HeckeAlgebraRealSanity.orthogonalHaar_univ, ENNReal.toReal_one, one_smul]

end Hecke

/-- `φ₀ ∈ B_f(1, |·|)` (`s = -1`, `m = 0`: the one-dimensional constituent). -/
theorem basisFunction_zero_mem_finiteSubspace :
    basisFunction 1 (quasiChar 1 0) 0 ∈ finiteSubspace 1 (quasiChar 1 0) := by
  have hs : pairExponent 1 (quasiChar 1 0) = -1 := by
    simp [pairExponent, parameters_one, parameters_quasiChar]
  have hp : ((((1 : ℝˣ →* ℂˣ) (-1) * quasiChar 1 0 (-1)) : ℂˣ) : ℂ) = (-1) ^ (0 : ℤ) := by
    simp [quasiChar]
  exact ⟨Submodule.subset_span ⟨0, 0, by simp [hs], hp, rfl⟩,
    Submodule.subset_span ⟨0, 0, by simp [hs], hp, rfl⟩⟩

/-- `φ_2, φ_{-2} ∈ B_s(|·|, 1)` (`s = 1`, `m = 0`). -/
theorem basisFunction_two_mem_specialSubspace :
    basisFunction (quasiChar 1 0) 1 2 ∈ specialSubspace (quasiChar 1 0) 1 ∧
      basisFunction (quasiChar 1 0) 1 (-2) ∈ specialSubspace (quasiChar 1 0) 1 := by
  have hs : pairExponent (quasiChar 1 0) 1 = 1 := by
    simp [pairExponent, parameters_one, parameters_quasiChar]
  have hp (n : ℤ) (hn : Even n) :
      (((quasiChar 1 0 (-1) * (1 : ℝˣ →* ℂˣ) (-1)) : ℂˣ) : ℂ) = (-1) ^ n := by
    simp [quasiChar, hn.neg_one_zpow]
  exact ⟨Submodule.mem_sup_left (Submodule.subset_span
      ⟨2, 0, by norm_num [hs], hp 2 even_two, rfl⟩),
    Submodule.mem_sup_right (Submodule.subset_span
      ⟨-2, 0, by norm_num [hs], hp (-2) (even_neg.2 even_two), rfl⟩)⟩

/-- Degenerate case: `s - m` even (`μ₁ = μ₂ = 1`) gives `B_s = 0`. -/
theorem specialSubspace_one_one : specialSubspace 1 1 = ⊥ := by
  have hs : pairExponent 1 1 = 0 := by simp [pairExponent]
  have hodd (n : ℤ) (hn : Odd n) :
      ((((1 : ℝˣ →* ℂˣ) (-1) * (1 : ℝˣ →* ℂˣ) (-1)) : ℂˣ) : ℂ) ≠ (-1) ^ n := by
    rw [hn.neg_one_zpow]; norm_num
  rw [specialSubspace, upperSubspace, lowerSubspace, sup_eq_bot_iff]
  constructor <;> refine Submodule.span_eq_bot.2 ?_ <;> rintro f ⟨n, k, hnk, hp, -⟩ <;>
    exfalso <;> refine hodd n ?_ hp
  · exact ⟨k, by exact_mod_cast (show (n : ℂ) = ((2 * k + 1 : ℤ) : ℂ) by
      rw [hnk, hs]; push_cast; ring)⟩
  · exact ⟨-k - 1, by exact_mod_cast (show (n : ℂ) = ((2 * (-k - 1) + 1 : ℤ) : ℂ) by
      rw [hnk, hs]; push_cast; ring)⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem twistLie_apply (c : ℂ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    twistLie c Z = ι ℂ Z + algebraMap ℂ EnvelopingAlgebra (c * trace Z) := rfl

/-- `twistLie 1 1₂ = ι(1₂) + 2`: the shift is `c tr X` with `c = 1`, `tr 1₂ = 2` (the source's
printed `(c/2) tr X` would give `+ 1`). -/
theorem twistLie_one_one : twistLie 1 1 = ι ℂ 1 + algebraMap ℂ EnvelopingAlgebra 2 := by
  rw [show twistLie 1 1 = ι ℂ 1 + algebraMap ℂ EnvelopingAlgebra (1 * trace 1) from rfl,
    trace_one, Fintype.card_fin, one_mul, Nat.cast_ofNat]

/-- Twisting by the trivial character does nothing. -/
theorem twist_one (σ : SystemRep V) : σ.twist 1 = σ := by
  have hL : lift ℂ (twistLie (parameters 1).1) = AlgHom.id ℂ EnvelopingAlgebra := by
    ext X; simp [parameters_one, twistLie_apply]
  refine SystemRep.ext' ?_ ?_
  · simp [SystemRep.twist, hL]
  · simp [SystemRep.twist]

theorem twist_act_one (σ : SystemRep V) :
    (σ.twist (quasiChar 1 0)).act (ι ℂ 1) = σ.act (ι ℂ 1) + 2 := by
  have ht : twistLie 1 1 = ι ℂ 1 + algebraMap ℂ EnvelopingAlgebra (1 * trace 1) := rfl
  simp only [SystemRep.twist, AlgHom.comp_apply, lift_ι_apply, parameters_quasiChar, ht,
    map_add, AlgHom.commutes, trace_one, Fintype.card_fin]
  norm_num
  exact map_ofNat _ 2

/-- `|·|^c ⊗ ρ(|·|^{s₁} sgn^{m₁}, |·|^{s₂} sgn^{m₂})`: the central `1 ∈ 𝔤_ℂ` acts by
`s₁ + s₂ + 2c`, as it does by `rightLie_one` on `B(|·|^{s₁ + c} sgn^{m₁}, |·|^{s₂ + c} sgn^{m₂})`,
the space of `π(χμ₁, χμ₂)` (p. 113: `χ ⊗ π(μ₁, μ₂) = π(χμ₁, χμ₂)`). -/
theorem twist_principalSeries_one (s₁ s₂ c : ℂ) (m₁ m₂ : ZMod 2)
    (ρ : SystemRep (principalSeries (quasiChar s₁ m₁) (quasiChar s₂ m₂)))
    (hρ : ρ.IsPrincipalSeries) (φ : principalSeries (quasiChar s₁ m₁) (quasiChar s₂ m₂)) :
    (((ρ.twist (quasiChar c 0)).act (ι ℂ 1) φ : principalSeries _ _) : GL (Fin 2) ℝ → ℂ) =
      (s₁ + s₂ + 2 * c) • (φ : GL (Fin 2) ℝ → ℂ) := by
  have h1 := hρ.1 1 φ
  rw [rightLie_one s₁ s₂ m₁ m₂ φ.2] at h1
  have ht : twistLie c 1 = ι ℂ 1 + algebraMap ℂ EnvelopingAlgebra (c * trace 1) := rfl
  simp only [SystemRep.twist, AlgHom.comp_apply, lift_ι_apply, ht, parameters_quasiChar,
    map_add, trace_one, Fintype.card_fin,
    LinearMap.add_apply, Submodule.coe_add, h1, Algebra.algebraMap_eq_smul_one, map_smul,
    map_one, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul]
  have hc : c * ((2 : ℕ) : ℂ) = 2 * c := by push_cast; ring
  rw [hc]
  simp only [add_smul]

/-- `(sgn ⊗ σ)(ε) = -σ(ε)`. -/
theorem twist_sign_eps (σ : SystemRep V) : (σ.twist (quasiChar 0 1)).eps = -σ.eps := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [SystemRep.twist, quasiChar, h1]

/-- Twisting `H_R` by the trivial character does nothing. -/
theorem heckeTwist_one (a : (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ)) : heckeTwist 1 a = a :=
  Prod.ext (funext fun _ => by simp only [heckeTwist, MonoidHom.one_apply, Units.val_one, one_mul])
    (funext fun _ => by simp only [heckeTwist, MonoidHom.one_apply, Units.val_one, one_mul])

/-- `χ(χ'a) = (χχ')a`: twisting `H_R` is multiplicative in the character. -/
theorem heckeTwist_heckeTwist (χ χ' : ℝˣ →* ℂˣ) (a : (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ)) :
    heckeTwist χ (heckeTwist χ' a) = heckeTwist (χ * χ') a :=
  Prod.ext
    (funext fun _ => by simp only [heckeTwist, MonoidHom.mul_apply, Units.val_mul, mul_assoc])
    (funext fun _ => by simp only [heckeTwist, MonoidHom.mul_apply, Units.val_mul, mul_assoc])

/-- `1 ⊗ ρ = ρ` on `H_R`: `ρ'` is the twist of `ρ` by the trivial character iff `ρ' = ρ`. -/
theorem HeckeRep.isTwist_one_iff [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]
    {μ : Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure] {ρ ρ' : HeckeRep μ V} :
    HeckeRep.IsTwist 1 ρ ρ' ↔ ρ' = ρ := by
  have hmem (a : heckeAlgebra) : heckeTwist 1 a.1 ∈ heckeAlgebra := by
    rw [heckeTwist_one]; exact a.2
  have hval (a : heckeAlgebra) : (⟨heckeTwist 1 a.1, hmem a⟩ : heckeAlgebra) = a :=
    Subtype.ext (heckeTwist_one a.1)
  constructor
  · intro h
    have : ρ'.act = ρ.act := LinearMap.ext fun a => (h a (hmem a)).trans (by rw [hval])
    cases ρ; cases ρ'; cases this; rfl
  · rintro rfl a h
    rw [show (⟨heckeTwist 1 a.1, h⟩ : heckeAlgebra) = a from Subtype.ext (heckeTwist_one a.1)]

/-- `σ(μ, μ)` is not defined (`μμ⁻¹ = 1` is not `t^p sgn t`, `p ≠ 0`). -/
theorem not_isSigmaRep_self (μ : ℝˣ →* ℂˣ) (τ : SystemRep V) : ¬ τ.IsSigmaRep μ μ := by
  rintro ⟨ρ, -, ⟨⟨p, hp, he⟩, -⟩ | ⟨⟨p, hp, he⟩, -⟩⟩ <;>
    exact quasiChar_ne_one (p := p) (by omega) _ (by rw [← he]; ext t; simp)

/-- For `μ₁μ₂⁻¹ = |t| = t sgn t` (`p = 1 > 0`), `π(μ₁, μ₂)` is a quotient killing `φ₂ ∈ B_s`. -/
theorem isPiRep_abs_kernel (τ : SystemRep V) (h : τ.IsPiRep (quasiChar 1 0) 1) :
    ∃ (ρ : SystemRep (principalSeries (quasiChar 1 0) 1))
      (T : principalSeries (quasiChar 1 0) 1 →ₗ[ℂ] V), ρ.IsPrincipalSeries ∧
      ρ.IsIntertwining τ T ∧ ∀ f : principalSeries (quasiChar 1 0) 1,
        (f : GL (Fin 2) ℝ → ℂ) = basisFunction (quasiChar 1 0) 1 2 → T f = 0 := by
  have hq : quasiChar 1 0 * (1 : ℝˣ →* ℂˣ)⁻¹ =
      quasiChar ((1 : ℤ) : ℂ) (((1 : ℤ) : ZMod 2) + 1) := by
    rw [show ((1 : ℤ) : ZMod 2) + 1 = 0 by decide, Int.cast_one]
    ext t; simp
  obtain ⟨ρ, hρ, ⟨hirr, -⟩ | ⟨-, T, hT, -, hker⟩ | ⟨⟨p, hp, he⟩, -⟩⟩ := h
  · exact absurd hq (hirr 1 one_ne_zero)
  · refine ⟨ρ, T, hρ, hT, fun f hf => LinearMap.mem_ker.1 ?_⟩
    rw [hker]
    show (f : GL (Fin 2) ℝ → ℂ) ∈ specialSubspace (quasiChar 1 0) 1
    rw [hf]
    exact basisFunction_two_mem_specialSubspace.1
  · have h1 := (quasiChar_injective (hq.symm.trans he)).1
    have : (1 : ℤ) = p := by exact_mod_cast h1
    omega

theorem exp_I_zpow_eq_one {j : ℤ} (h : Complex.exp Complex.I ^ j = 1) : j = 0 := by
  rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk' : (j : ℝ) = k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  by_cases hk0 : k = 0
  · subst hk0
    simp at hk'
    exact_mod_cast hk'
  · exfalso
    have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    apply irrational_pi
    refine ⟨(j : ℚ) / (2 * k), ?_⟩
    push_cast
    field_simp
    linarith

theorem unit_exp_I : Complex.exp Complex.I * starRingEnd ℂ (Complex.exp Complex.I) = 1 := by
  rw [← Complex.exp_conj, Complex.conj_I, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem winding_eq {ω : ℂˣ →* ℂˣ} {j j' : ℤ}
    (h : ∀ h : ℂˣ, (h : ℂ) * starRingEnd ℂ h = 1 → (ω h : ℂ) = (h : ℂ) ^ j)
    (h' : ∀ h : ℂˣ, (h : ℂ) * starRingEnd ℂ h = 1 → (ω h : ℂ) = (h : ℂ) ^ j') : j = j' := by
  let e : ℂˣ := Units.mk0 (Complex.exp Complex.I) (Complex.exp_ne_zero _)
  have h2 : Complex.exp Complex.I ^ j = Complex.exp Complex.I ^ j' :=
    (h e unit_exp_I).symm.trans (h' e unit_exp_I)
  have h3 : Complex.exp Complex.I ^ (j - j') = 1 := by
    rw [zpow_sub₀ (Complex.exp_ne_zero _), h2, div_self (zpow_ne_zero _ (Complex.exp_ne_zero _))]
  have := exp_I_zpow_eq_one h3
  omega

/-- Test, `n + m = 0`: `π(1) = π(μ, μη)` with `μ² = 1`. -/
theorem isDiscreteSeries_one_iff (τ : SystemRep V) :
    τ.IsDiscreteSeries 1 ↔ ∃ μ : ℝˣ →* ℂˣ, μ * μ = 1 ∧ τ.IsPiRep μ (μ * quasiChar 0 1) := by
  have h0 : ∀ h : ℂˣ, (h : ℂ) * starRingEnd ℂ h = 1 →
      (((1 : ℂˣ →* ℂˣ) h : ℂˣ) : ℂ) = (h : ℂ) ^ (0 : ℤ) := fun h _ => by simp
  constructor
  · rintro ⟨j, hj, ⟨-, μ, hμ, hπ⟩ | ⟨hj0, -⟩⟩
    · exact ⟨μ, by simpa using hμ, hπ⟩
    · exact absurd (winding_eq hj h0) hj0
  · rintro ⟨μ, hμ, hπ⟩
    exact ⟨0, h0, Or.inl ⟨rfl, μ, by simpa using hμ, hπ⟩⟩

/-- Test, `n + m = 1`: `π(z ↦ z)` is a special representation `σ(μ₁, μ₂)`. -/
theorem isDiscreteSeries_id (τ : SystemRep V) (h : τ.IsDiscreteSeries (MonoidHom.id ℂˣ)) :
    ∃ μ₁ μ₂ : ℝˣ →* ℂˣ, τ.IsSigmaRep μ₁ μ₂ := by
  have h1 : ∀ h : ℂˣ, (h : ℂ) * starRingEnd ℂ h = 1 →
      ((MonoidHom.id ℂˣ h : ℂˣ) : ℂ) = (h : ℂ) ^ (1 : ℤ) := fun h _ => by simp
  obtain ⟨j, hj, ⟨hj0, -⟩ | ⟨-, μ₁, μ₂, -, -, -, hσ⟩⟩ := h
  · have := winding_eq hj h1
    omega
  · exact ⟨μ₁, μ₂, hσ⟩

/-- An even square root of `|t|^s` on `ℝ^×` is `|t|^{s/2}` (`ℝ` is divisible). -/
theorem eq_quasiChar_of_sq {μ : ℝˣ →* ℂˣ} {s : ℂ}
    (hμ : ∀ x : ℝ, ((μ (Units.mk0 (Real.exp x) (Real.exp_pos x).ne') : ℂˣ) : ℂ) ^ 2 =
      Complex.exp (s * x)) (h1 : μ (-1) = 1) : μ = quasiChar (s / 2) 0 := by
  have hf (x : ℝ) : ((μ (Units.mk0 (Real.exp x) (Real.exp_pos x).ne') : ℂˣ) : ℂ) =
      Complex.exp (s / 2 * x) := by
    let f := fun y : ℝ => ((μ (Units.mk0 (Real.exp y) (Real.exp_pos y).ne') : ℂˣ) : ℂ) *
      Complex.exp (-(s / 2) * y)
    have hsq (y : ℝ) : f y ^ 2 = 1 := by
      simp only [f]
      rw [mul_pow, hμ, sq (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    have hhalf : f x = f (x / 2) ^ 2 := by
      simp only [f]
      rw [show x = x / 2 + x / 2 by ring, expUnit_add, map_mul, Units.val_mul, mul_pow,
        sq (Complex.exp _), ← Complex.exp_add]
      simp only [add_halves]
      rw [sq]
      congr 2
      push_cast
      ring
    have hx : f x = 1 := by rw [hhalf, hsq]
    simp only [f] at hx
    rw [← mul_one (Complex.exp (s / 2 * x)), ← hx, ← mul_assoc, mul_comm (Complex.exp _),
      mul_assoc, ← Complex.exp_add]
    convert (mul_one _).symm using 3
    convert Complex.exp_zero using 2
    ring
  ext t
  have hq : ((quasiChar (s / 2) 0 t : ℂˣ) : ℂ) = Complex.exp (s / 2 * Real.log t) := by
    change Complex.exp (s / 2 * Real.log t) * (((t : ℝ) / |(t : ℝ)| : ℝ) : ℂ) ^ (0 : ZMod 2).val = _
    rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero, mul_one]
  rw [hq]
  rcases lt_or_gt_of_ne t.ne_zero with h | h
  · have ht : t = -1 * Units.mk0 (Real.exp (Real.log (-(t : ℝ)))) (Real.exp_pos _).ne' :=
      Units.ext (by
        simp only [Units.val_neg, Units.val_mk0, Real.exp_log (neg_pos.2 h), neg_one_mul, neg_neg])
    have hμt : ((μ t : ℂˣ) : ℂ) = Complex.exp (s / 2 * Real.log (-(t : ℝ))) := by
      conv_lhs => rw [ht, map_mul, h1, one_mul, hf]
    rw [hμt, Real.log_neg_eq_log]
  · have ht : t = Units.mk0 (Real.exp (Real.log (t : ℝ))) (Real.exp_pos _).ne' :=
      Units.ext (by simp only [Units.val_mk0, Real.exp_log h])
    conv_lhs => rw [ht, hf]

theorem quasiChar_neg_one_zero (s : ℂ) : quasiChar s 0 (-1) = 1 := by
  ext
  change Complex.exp (s * Real.log ((-1 : ℝˣ) : ℝ)) *
    ((((-1 : ℝˣ) : ℝ) / |((-1 : ℝˣ) : ℝ)| : ℝ) : ℂ) ^ (0 : ZMod 2).val = 1
  rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero, mul_one, Units.val_neg, Units.val_one,
    Real.log_neg_eq_log, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- `|·| = sgn · (t ↦ t)`, that is `quasiChar 1 0 = η ω₀` for `ω = id`. -/
theorem quasiChar_one_zero_eq :
    quasiChar 1 0 = quasiChar 0 1 * (MonoidHom.id ℂˣ).comp
      (Units.map Complex.ofRealHom.toMonoidHom) := by
  ext t
  have ht : |(t : ℝ)| ≠ 0 := abs_ne_zero.2 t.ne_zero
  change Complex.exp (1 * Real.log t) * (((t : ℝ) / |(t : ℝ)| : ℝ) : ℂ) ^ (0 : ZMod 2).val =
    Complex.exp (0 * Real.log t) * (((t : ℝ) / |(t : ℝ)| : ℝ) : ℂ) ^ (1 : ZMod 2).val * (t : ℝ)
  rw [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one,
    mul_one, one_mul, zero_mul, Complex.exp_zero, one_mul, ← Complex.ofReal_exp,
    Real.exp_log_eq_abs t.ne_zero, ← Complex.ofReal_mul, div_mul_eq_mul_div, ← abs_mul_abs_self,
    mul_self_div_self]

/-- Test, `n + m = 1`, with its parameters: `π(z ↦ z) = σ(|·|, 1)` (`μ₁μ₂ = ηω₀ = |·|`,
`s₁ - s₂ = 1`, `μ₁(-1) = 1`). -/
theorem isDiscreteSeries_id_iff (τ : SystemRep V) :
    τ.IsDiscreteSeries (MonoidHom.id ℂˣ) ↔ τ.IsSigmaRep (quasiChar 1 0) 1 := by
  have h1 : ∀ h : ℂˣ, (h : ℂ) * starRingEnd ℂ h = 1 →
      ((MonoidHom.id ℂˣ h : ℂˣ) : ℂ) = (h : ℂ) ^ (1 : ℤ) := fun h _ => by
    rw [MonoidHom.id_apply, zpow_one]
  constructor
  · rintro ⟨j, hj, ⟨hj0, -⟩ | ⟨-, μ₁, μ₂, hμ₁, hprod, hexp, hσ⟩⟩
    · have := winding_eq hj h1
      omega
    have hj1 : j = 1 := winding_eq hj h1
    rw [← quasiChar_one_zero_eq] at hprod
    obtain ⟨p, -, hdiff⟩ : ∃ p : ℤ, p ≠ 0 ∧ μ₁ * μ₂⁻¹ = quasiChar p (p + 1) := by
      obtain ⟨-, -, ⟨⟨p, hp, he⟩, -⟩ | ⟨⟨p, hp, he⟩, -⟩⟩ := hσ
      · exact ⟨p, hp.ne', he⟩
      · exact ⟨p, hp.ne, he⟩
    have hval (χ χ' : ℝˣ →* ℂˣ) (h : χ = χ') (t : ℝˣ) : ((χ t : ℂˣ) : ℂ) = χ' t := by rw [h]
    have hμ₂ : μ₂ (-1) = 1 := by
      have := DFunLike.congr_fun hprod (-1)
      rw [MonoidHom.mul_apply, hμ₁, one_mul, quasiChar_neg_one_zero] at this
      exact this
    have e₁ : μ₁ = quasiChar ((1 + p) / 2) 0 := by
      refine eq_quasiChar_of_sq (fun x => ?_) hμ₁
      have ha := hval _ _ hprod (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
      have hb := hval _ _ hdiff (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, quasiChar_exp,
        Units.val_inv_eq_inv_val] at ha hb
      have hne : ((μ₂ (Units.mk0 (Real.exp x) (Real.exp_pos x).ne') : ℂˣ) : ℂ) ≠ 0 :=
        Units.ne_zero _
      rw [show (1 + (p : ℂ)) * x = 1 * x + p * x by ring, Complex.exp_add, ← ha, ← hb]
      field_simp
    have e₂ : μ₂ = quasiChar ((1 - p) / 2) 0 := by
      refine eq_quasiChar_of_sq (fun x => ?_) hμ₂
      have ha := hval _ _ hprod (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
      have hb := hval _ _ hdiff (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, quasiChar_exp,
        Units.val_inv_eq_inv_val] at ha hb
      have hne : ((μ₂ (Units.mk0 (Real.exp x) (Real.exp_pos x).ne') : ℂˣ) : ℂ) ≠ 0 :=
        Units.ne_zero _
      rw [show (1 - (p : ℂ)) * x = 1 * x - p * x by ring, Complex.exp_sub, ← ha, ← hb]
      field_simp
    rw [e₁, e₂, (pairExponent_quasiChar _ _ 0 0).1, hj1] at hexp
    have hp : (p : ℂ) = 1 := by
      have : ((1 + p) / 2 - (1 - p) / 2 : ℂ) = p := by ring
      rw [this] at hexp
      exact_mod_cast hexp
    rw [e₁, e₂, hp] at hσ
    norm_num at hσ
    rwa [quasiChar_zero_zero] at hσ
  · intro hσ
    refine ⟨1, h1, Or.inr ⟨one_ne_zero, quasiChar 1 0, 1, quasiChar_neg_one_zero 1,
      by
      rw [← quasiChar_one_zero_eq]; ext t; rw [MonoidHom.mul_apply, MonoidHom.one_apply, mul_one],
      ?_, hσ⟩⟩
    rw [← quasiChar_zero_zero, (pairExponent_quasiChar _ _ 0 0).1]
    norm_num

/-- The Gaussian `e^{-2π|u| z z̄}` lies in `S₀(ℂ, 1)`. -/
theorem gaussian_mem (u : ℝ) : (fun z : ℂ => Complex.exp (-(2 * Real.pi * |u| : ℝ) *
    (z * starRingEnd ℂ z))) ∈ gaussianPolynomialSubspace 1 u := by
  refine ⟨fun h x hh => ?_, 1, fun z => by simp⟩
  simp only [MonoidHom.one_apply, inv_one, Units.val_one, one_mul, map_mul]
  rw [show x * (h : ℂ) * (starRingEnd ℂ x * starRingEnd ℂ h) =
    x * starRingEnd ℂ x * ((h : ℂ) * starRingEnd ℂ h) by ring, hh, mul_one]

/-- `z̄ e^{-2π|u| z z̄} ∈ S₀(ℂ, ω)` for `ω(z) = z` (`Φ(xh) = ω⁻¹(h) Φ(x)`). -/
theorem conj_gaussian_mem (u : ℝ) : (fun z : ℂ => Complex.exp (-(2 * Real.pi * |u| : ℝ) *
    (z * starRingEnd ℂ z)) * starRingEnd ℂ z) ∈ gaussianPolynomialSubspace (MonoidHom.id ℂˣ) u := by
  refine ⟨fun h x hh => ?_, MvPolynomial.X 1, fun z => by simp⟩
  have hinv : starRingEnd ℂ (h : ℂ) = ((h⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val]; exact eq_inv_of_mul_eq_one_right hh
  simp only [MonoidHom.id_apply, map_mul, hinv]
  rw [show x * (h : ℂ) * (starRingEnd ℂ x * ((h⁻¹ : ℂˣ) : ℂ)) = x * starRingEnd ℂ x by
    rw [mul_mul_mul_comm, Units.mul_inv, mul_one]]
  ring

/-- Non-instance: `z e^{-2π|u| z z̄} ∉ S₀(ℂ, ω)` for `ω(z) = z`. -/
theorem id_gaussian_not_mem (u : ℝ) : (fun z : ℂ => Complex.exp (-(2 * Real.pi * |u| : ℝ) *
    (z * starRingEnd ℂ z)) * z) ∉ gaussianPolynomialSubspace (MonoidHom.id ℂˣ) u := by
  rintro ⟨h, -⟩
  have hc : Complex.I * starRingEnd ℂ Complex.I = 1 := by simp
  have := h (Units.mk0 Complex.I Complex.I_ne_zero) 1 hc
  simp only [Units.val_mk0, one_mul, MonoidHom.id_apply, Units.val_inv_eq_inv_val, Complex.inv_I,
    hc, map_one, mul_one] at this
  have h2 : 2 * Complex.I * Complex.exp (-(2 * Real.pi * |u| : ℝ)) = 0 := by
    linear_combination this
  simp [Complex.exp_ne_zero, Complex.I_ne_zero] at h2

end Real.GLTwo
