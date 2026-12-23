import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.GKModule
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section

open Matrix UniversalEnvelopingAlgebra MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Real.GLTwo

/-- The quasi-character `t ↦ |t|^s (t/|t|)^m` of `ℝ^×`, `|t|^s = exp(s log|t|)`, `m ∈ ℤ/2`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-standard-parametrization-of-quasi-characters-of-r-by-s-m-and. -/
def quasiChar (s : ℂ) (m : ZMod 2) : ℝˣ →* ℂˣ where
  toFun t := Units.mk0 (Complex.exp (s * Real.log t) * (((t : ℝ) / |(t : ℝ)| : ℝ) : ℂ) ^ m.val)
    (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.ofReal_ne_zero.2
      (div_ne_zero t.ne_zero (abs_ne_zero.2 t.ne_zero)))))
  map_one' := by
    ext
    simp only [Units.val_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      abs_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, Complex.ofReal_one, one_pow,
      mul_one, Units.mk0_one]
  map_mul' a b := by
    ext
    simp only [Units.val_mul, Units.val_mk0, Real.log_mul a.ne_zero b.ne_zero, abs_mul,
      mul_div_mul_comm, Complex.ofReal_mul, mul_pow, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring

open Classical in
/-- The parameters `(s, m)` with `μ = quasiChar s m` (chosen; `(0, 0)` if there are none).
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-standard-parametrization-of-quasi-characters-of-r-by-s-m-and. -/
def parameters (μ : ℝˣ →* ℂˣ) : ℂ × ZMod 2 :=
  if h : ∃ p : ℂ × ZMod 2, μ = quasiChar p.1 p.2 then h.choose else (0, 0)

/-- `s = s₁ - s₂` for `μᵢ(t) = |t|^{sᵢ} (t/|t|)^{mᵢ}`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-standard-parametrization-of-quasi-characters-of-r-by-s-m-and. -/
def pairExponent (μ₁ μ₂ : ℝˣ →* ℂˣ) : ℂ := (parameters μ₁).1 - (parameters μ₂).1

/-- `m = |m₁ - m₂|`, read in `ℤ/2`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-standard-parametrization-of-quasi-characters-of-r-by-s-m-and. -/
def pairParity (μ₁ μ₂ : ℝˣ →* ℂˣ) : ZMod 2 := (parameters μ₁).2 - (parameters μ₂).2

/-- `[[a₁, x], [0, a₂]] ∈ G_R`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-principal-series-representation-of-gl-2-r. -/
def borelElt (a₁ a₂ : ℝˣ) (x : ℝ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(a₁ : ℝ), x; 0, a₂] (by
    simp only [det_fin_two_of, mul_zero, sub_zero, ne_eq, mul_eq_zero, Units.ne_zero, or_self,
      not_false_eq_true])

/-- The span of the right `SO(2)`-translates `g ↦ f(gk)` of `f`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-principal-series-representation-of-gl-2-r. -/
def rightTranslates (f : GL (Fin 2) ℝ → ℂ) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  Submodule.span ℂ (Set.range fun k : specialOrthogonal => fun g => f (g * k))

/-- `B(μ₁, μ₂)`: continuous `f` on `G_R`, right `SO(2)`-finite, with
`f([[a₁, x], [0, a₂]] g) = μ₁(a₁) μ₂(a₂) |a₁/a₂|^{1/2} f(g)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-principal-series-representation-of-gl-2-r. -/
def principalSeries (μ₁ μ₂ : ℝˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) where
  carrier := {f | Continuous f ∧ (∀ a₁ a₂ x g, f (borelElt a₁ a₂ x * g) =
      μ₁ a₁ * μ₂ a₂ * (Real.sqrt |(a₁ : ℝ) / a₂| : ℂ) * f g) ∧
    FiniteDimensional ℂ (rightTranslates f)}
  zero_mem' := ⟨continuous_const, by simp only [Pi.zero_apply, mul_zero, implies_true],
    Submodule.finiteDimensional_of_le (S₂ := ⊥)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => zero_mem _))⟩
  add_mem' {f h} := fun ⟨hf1, hf2, (_ : FiniteDimensional ℂ (rightTranslates f))⟩
      ⟨hh1, hh2, (_ : FiniteDimensional ℂ (rightTranslates h))⟩ =>
    ⟨hf1.add hh1, fun a₁ a₂ x g => by simp only [Pi.add_apply, hf2, hh2, mul_add],
      Submodule.finiteDimensional_of_le (S₂ := rightTranslates f ⊔ rightTranslates h)
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self k))
            (Submodule.subset_span (Set.mem_range_self k))))⟩
  smul_mem' c f := fun ⟨hf1, hf2, (_ : FiniteDimensional ℂ (rightTranslates f))⟩ =>
    ⟨hf1.const_smul c, fun a₁ a₂ x g => by
      simp only [Pi.smul_apply, hf2, smul_eq_mul, mul_left_comm],
      Submodule.finiteDimensional_of_le (S₂ := rightTranslates f)
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self k))))⟩

/-- `X ∈ 𝔤_ℂ` acting by `f ↦ d/dt f(g exp(tX))|_{t=0}` (complex-linearly in `X`).
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-principal-series-representation-of-gl-2-r-2. -/
def rightLie (X : Matrix (Fin 2) (Fin 2) ℂ) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  lieConvRight (-X.map Complex.re) f g + Complex.I * lieConvRight (-X.map Complex.im) f g

/-- `ρ` is `ρ(μ₁, μ₂)` of `{A, ε}`: `X` acts by `rightLie X`, `ε` by `f ↦ f(· ε)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-principal-series-representation-of-gl-2-r-2. -/
def SystemRep.IsPrincipalSeries {μ₁ μ₂ : ℝˣ →* ℂˣ} (ρ : SystemRep (principalSeries μ₁ μ₂)) :
    Prop :=
  (∀ X f, (ρ.act (ι ℂ X) f : GL (Fin 2) ℝ → ℂ) = rightLie X f) ∧
    ∀ f, (ρ.eps f : GL (Fin 2) ℝ → ℂ) = fun g => f.1 (g * epsilon)

/-- `ρ` is `ρ(μ₁, μ₂)` of `H_R`: `ρ(f dg + ξ du)φ(g) = ∫ φ(gh) f(h) dh + ∫ φ(gu) ξ(u) du`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-principal-series-representation-of-gl-2-r-2. -/
def HeckeRep.IsPrincipalSeries [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]
    {μ : Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure] {μ₁ μ₂ : ℝˣ →* ℂˣ}
    (ρ : HeckeRep μ (principalSeries μ₁ μ₂)) : Prop :=
  ∀ a f g, (ρ.act a f : GL (Fin 2) ℝ → ℂ) g =
    (∫ h, f.1 (g * h) * a.1.1 h ∂μ) + ∫ u, f.1 (g * u) * a.1.2 u ∂orthogonalHaar

/-- `a₂ = √(c² + d²) > 0` in `g = [[1, x], [0, 1]] diag(a₁, a₂) k_θ`, `(c, d)` the bottom row.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-the-functions-n-in-b-1-2. -/
def iwasawaRadius (g : GL (Fin 2) ℝ) : ℝˣ :=
  Units.mk0 (Real.sqrt ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2))
    (by
      have hd := (GeneralLinearGroup.det g).ne_zero
      rw [GeneralLinearGroup.val_det_apply, det_fin_two] at hd
      have hp := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
      rw [Real.sqrt_ne_zero']
      nlinarith [sq_nonneg (g.1 0 0 * g.1 1 0 + g.1 0 1 * g.1 1 1), sq_nonneg (g.1 0 0),
        sq_nonneg (g.1 0 1), sq_nonneg (g.1 1 0), sq_nonneg (g.1 1 1)])

/-- `φ_n([[1, x], [0, 1]] diag(a₁, a₂) k_θ) = μ₁(a₁) μ₂(a₂) |a₁/a₂|^{1/2} e^{inθ}`, computed with
`a₂ = r(g)`, `a₁ = det g / r(g)`, `e^{iθ} = (d - ic)/r(g)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-def-the-functions-n-in-b-1-2. -/
def basisFunction (μ₁ μ₂ : ℝˣ →* ℂˣ) (n : ℤ) (g : GL (Fin 2) ℝ) : ℂ :=
  μ₁ (GeneralLinearGroup.det g * (iwasawaRadius g)⁻¹) * μ₂ (iwasawaRadius g) *
    ((Real.sqrt |(GeneralLinearGroup.det g : ℝ)| / iwasawaRadius g : ℝ) : ℂ) *
    ((((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) - ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) *
      Complex.I) / ((iwasawaRadius g : ℝ) : ℂ)) ^ n

/-- `B₁(μ₁, μ₂) = Σ ℂφ_n` over `n ≥ s + 1`, `n ≡ s + 1 (mod 2)` (and `n ≡ m`: `μ₁μ₂(-1) = (-1)^n`).
See more: jacquet-langlands-gl2, Lemma 5.7(ii)-(iii).
Catalogue: nt-con-the-distinguished-subspaces-b1-b2-bs-special-bf-finite-dimen. -/
def upperSubspace (μ₁ μ₂ : ℝˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ (n : ℤ) (k : ℕ), (n : ℂ) = pairExponent μ₁ μ₂ + 1 + 2 * k ∧
    ((μ₁ (-1) * μ₂ (-1) : ℂˣ) : ℂ) = (-1) ^ n ∧ f = basisFunction μ₁ μ₂ n}

/-- `B₂(μ₁, μ₂) = Σ ℂφ_n` over `n ≤ -s - 1`, `n ≡ s + 1 (mod 2)` (and `n ≡ m`).
See more: jacquet-langlands-gl2, Lemma 5.7(ii)-(iii).
Catalogue: nt-con-the-distinguished-subspaces-b1-b2-bs-special-bf-finite-dimen. -/
def lowerSubspace (μ₁ μ₂ : ℝˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ (n : ℤ) (k : ℕ), (n : ℂ) = -pairExponent μ₁ μ₂ - 1 - 2 * k ∧
    ((μ₁ (-1) * μ₂ (-1) : ℂˣ) : ℂ) = (-1) ^ n ∧ f = basisFunction μ₁ μ₂ n}

/-- `B_s(μ₁, μ₂) = B₁ + B₂` (the special subspace when `s ≥ 0`).
See more: jacquet-langlands-gl2, Lemma 5.7(ii)-(iii).
Catalogue: nt-con-the-distinguished-subspaces-b1-b2-bs-special-bf-finite-dimen. -/
def specialSubspace (μ₁ μ₂ : ℝˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  upperSubspace μ₁ μ₂ ⊔ lowerSubspace μ₁ μ₂

/-- `B_f(μ₁, μ₂) = B₁ ∩ B₂` (the finite-dimensional subspace when `s < 0`).
See more: jacquet-langlands-gl2, Lemma 5.7(ii)-(iii).
Catalogue: nt-con-the-distinguished-subspaces-b1-b2-bs-special-bf-finite-dimen. -/
def finiteSubspace (μ₁ μ₂ : ℝˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  upperSubspace μ₁ μ₂ ⊓ lowerSubspace μ₁ μ₂

/-- `X ↦ X + c tr X`, a Lie map `𝔤_ℂ → A`. The source prints `(c/2) tr X` (p. 85), which looks like a misprint; we read the
coefficient as `c`, as its `H_R` clause `χ ⊗ π(f) = π(χf)` and its p. 113 statement
`χ ⊗ π(μ₁, μ₂) = π(χμ₁, χμ₂)` require.
See more: jacquet-langlands-gl2, p. 85, prose.
Catalogue: nt-con-twist-of-a-representation-by-a-character-2. -/
def twistLie (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ EnvelopingAlgebra where
  toLinearMap := (ι ℂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ EnvelopingAlgebra).toLinearMap +
    Algebra.linearMap ℂ EnvelopingAlgebra ∘ₗ (c • Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  map_lie' {X Y} := by
    have h1 (r : ℂ) (x : EnvelopingAlgebra) : ⁅algebraMap ℂ EnvelopingAlgebra r, x⁆ = 0 := by
      rw [Ring.lie_def, Algebra.commutes, sub_self]
    have h2 (r : ℂ) (x : EnvelopingAlgebra) : ⁅x, algebraMap ℂ EnvelopingAlgebra r⁆ = 0 := by
      rw [Ring.lie_def, Algebra.commutes, sub_self]
    show ι ℂ ⁅X, Y⁆ + algebraMap ℂ EnvelopingAlgebra (c * trace ⁅X, Y⁆) =
      ⁅ι ℂ X + algebraMap ℂ EnvelopingAlgebra (c * trace X),
        ι ℂ Y + algebraMap ℂ EnvelopingAlgebra (c * trace Y)⁆
    rw [LieHom.map_lie, Ring.lie_def X Y, trace_sub, trace_mul_comm X Y, sub_self, mul_zero,
      map_zero, add_zero]
    simp only [lie_add, add_lie, h1, h2, add_zero]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `χ ⊗ σ` on `{A, ε}`: `X ↦ c tr X + σ(X)` (`χ(t) = t^c` for `t > 0`), `ε ↦ χ(-1) σ(ε)`.
The source prints `(c/2) tr X` (p. 85); `c tr X` is our reading of what looks like a misprint, as its `H_R` clause
`χ ⊗ π(f) = π(χf)` and its p. 113 statement `χ ⊗ π(μ₁, μ₂) = π(χμ₁, χμ₂)` require.
See more: jacquet-langlands-gl2, p. 85, prose.
Catalogue: nt-con-twist-of-a-representation-by-a-character-2. -/
def SystemRep.twist (χ : ℝˣ →* ℂˣ) (σ : SystemRep V) : SystemRep V where
  act := σ.act.comp (lift ℂ (twistLie (parameters χ).1))
  eps := (χ (-1) : ℂ) • σ.eps
  eps_mul_eps := by
    rw [smul_mul_smul_comm, σ.eps_mul_eps, ← Units.val_mul, ← map_mul]
    simp only [mul_neg, mul_one, neg_neg, map_one, Units.val_one, one_smul]
  act_adjoint X := by
    have hu : IsUnit ((epsilon : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) :=
      (GeneralLinearGroup.map Complex.ofRealHom epsilon).isUnit
    have ht (Z : Matrix (Fin 2) (Fin 2) ℂ) : twistLie (parameters χ).1 Z =
        ι ℂ Z + algebraMap ℂ EnvelopingAlgebra ((parameters χ).1 * trace Z) := rfl
    have h : (lift ℂ (twistLie (parameters χ).1)).comp (adjoint epsilon) =
        (adjoint epsilon).comp (lift ℂ (twistLie (parameters χ).1)) := by
      ext Y
      simp only [adjoint, AlgHom.toLieHom_comp, LieHom.coe_comp, AlgHom.coe_toLieHom,
        Function.comp_apply, ι_apply, lift_ι_apply', LieEquiv.coe_coe, lieConj_apply,
        GeneralLinearGroup.val_map_apply, ht, Matrix.trace_conj hu, map_mul, map_add,
        AlgHom.commutes]
    have hX := congrArg (fun φ : EnvelopingAlgebra →ₐ[ℂ] EnvelopingAlgebra => σ.act (φ X)) h
    have hχ : ((χ (-1) : ℂˣ) : ℂ) * χ (-1) = 1 := by
      rw [← Units.val_mul, ← map_mul]
      simp only [mul_neg, mul_one, neg_neg, map_one, Units.val_one]
    simp only [AlgHom.comp_apply] at hX ⊢
    rw [hX, σ.act_adjoint]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hχ, one_smul, mul_assoc]

/-- The pointwise product `χf` of `f dg + ξ du ∈ H_R` with `χ ∘ det`; `(χ ⊗ π)(f) = π(χf)`.
See more: jacquet-langlands-gl2, p. 85, prose.
Catalogue: nt-con-twist-of-a-representation-by-a-character-2. -/
def heckeTwist (χ : ℝˣ →* ℂˣ) (a : (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ)) :
    (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ) :=
  (fun g => χ (GeneralLinearGroup.det g) * a.1 g,
    fun u => χ (GeneralLinearGroup.det (u : GL (Fin 2) ℝ)) * a.2 u)

/-- `ρ' = χ ⊗ ρ` on `H_R`: `ρ'(a) = ρ(χa)` for every `a ∈ H_R` with `χa ∈ H_R`.
See more: jacquet-langlands-gl2, p. 85, prose.
Catalogue: nt-con-twist-of-a-representation-by-a-character-2. -/
def HeckeRep.IsTwist [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]
    {μ : Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure] (χ : ℝˣ →* ℂˣ) (ρ ρ' : HeckeRep μ V) : Prop :=
  ∀ (a : heckeAlgebra) (h : heckeTwist χ a ∈ heckeAlgebra), ρ'.act a = ρ.act ⟨heckeTwist χ a, h⟩

namespace SystemRep

/-- `T : V → W` intertwines `σ` and `τ` (on `A` and on `ε`).
See more: jacquet-langlands-gl2, Theorem 5.11(i)-(iii).
Catalogue: nt-def-principal-series-and-special-representations-of-gl-2-r. -/
def IsIntertwining (σ : SystemRep V) (τ : SystemRep W) (T : V →ₗ[ℂ] W) : Prop :=
  (∀ X, T ∘ₗ σ.act X = τ.act X ∘ₗ T) ∧ T ∘ₗ σ.eps = τ.eps ∘ₗ T

/-- `τ` is equivalent to the representation of `σ` on the quotient `V / U`.
See more: jacquet-langlands-gl2, Theorem 5.11(i)-(iii).
Catalogue: nt-def-principal-series-and-special-representations-of-gl-2-r. -/
def IsQuotientRep (σ : SystemRep V) (U : Submodule ℂ V) (τ : SystemRep W) : Prop :=
  ∃ T : V →ₗ[ℂ] W, σ.IsIntertwining τ T ∧ Function.Surjective T ∧ LinearMap.ker T = U

/-- `τ` is equivalent to the restriction of `σ` to `U`.
See more: jacquet-langlands-gl2, Theorem 5.11(i)-(iii).
Catalogue: nt-def-principal-series-and-special-representations-of-gl-2-r. -/
def IsSubRep (σ : SystemRep V) (U : Submodule ℂ V) (τ : SystemRep W) : Prop :=
  ∃ T : W →ₗ[ℂ] V, τ.IsIntertwining σ T ∧ Function.Injective T ∧ LinearMap.range T = U

/-- `τ ≅ π(μ₁, μ₂)`: `ρ(μ₁, μ₂)` unless `μ₁μ₂⁻¹ = t^p sgn t` (`p ≠ 0`); `B/B_s` if `p > 0`; `B_f`
if `p < 0`.
See more: jacquet-langlands-gl2, Theorem 5.11(i)-(iii).
Catalogue: nt-def-principal-series-and-special-representations-of-gl-2-r. -/
def IsPiRep (μ₁ μ₂ : ℝˣ →* ℂˣ) (τ : SystemRep W) : Prop :=
  ∃ ρ : SystemRep (principalSeries μ₁ μ₂), ρ.IsPrincipalSeries ∧
    ((∀ p : ℤ, p ≠ 0 → μ₁ * μ₂⁻¹ ≠ quasiChar p (p + 1)) ∧ ρ.IsQuotientRep ⊥ τ ∨
      (∃ p : ℤ, 0 < p ∧ μ₁ * μ₂⁻¹ = quasiChar p (p + 1)) ∧
        ρ.IsQuotientRep ((specialSubspace μ₁ μ₂).comap (principalSeries μ₁ μ₂).subtype) τ ∨
      (∃ p : ℤ, p < 0 ∧ μ₁ * μ₂⁻¹ = quasiChar p (p + 1)) ∧
        ρ.IsSubRep ((finiteSubspace μ₁ μ₂).comap (principalSeries μ₁ μ₂).subtype) τ)

/-- `τ ≅ σ(μ₁, μ₂)`, for `μ₁μ₂⁻¹ = t^p sgn t`: `B_s` if `p > 0`, `B/B_f` if `p < 0`.
See more: jacquet-langlands-gl2, Theorem 5.11(i)-(iii).
Catalogue: nt-def-principal-series-and-special-representations-of-gl-2-r. -/
def IsSigmaRep (μ₁ μ₂ : ℝˣ →* ℂˣ) (τ : SystemRep W) : Prop :=
  ∃ ρ : SystemRep (principalSeries μ₁ μ₂), ρ.IsPrincipalSeries ∧
    ((∃ p : ℤ, 0 < p ∧ μ₁ * μ₂⁻¹ = quasiChar p (p + 1)) ∧
        ρ.IsSubRep ((specialSubspace μ₁ μ₂).comap (principalSeries μ₁ μ₂).subtype) τ ∨
      (∃ p : ℤ, p < 0 ∧ μ₁ * μ₂⁻¹ = quasiChar p (p + 1)) ∧
        ρ.IsQuotientRep ((finiteSubspace μ₁ μ₂).comap (principalSeries μ₁ μ₂).subtype) τ)

/-- `τ ≅ π(ω)`: with `ω(h) = h^j` on `h h̄ = 1` (`|j| = n + m`) and `ω₀ = ω|ℝ^×`, `η = sgn`:
`π(μ, μη)`, `μ² = ω₀`, if `j = 0`; else `σ(μ₁, μ₂)`, `μ₁(-1) = 1`, `μ₁μ₂ = ηω₀`, `s₁ - s₂ = |j|`.
See more: jacquet-langlands-gl2, p. 90, prose (identification of rω|S0(C,ω) within {A,ε}).
Catalogue: nt-def-discrete-series-representation-of-gl-2-r. -/
def IsDiscreteSeries (ω : ℂˣ →* ℂˣ) (τ : SystemRep W) : Prop :=
  ∃ j : ℤ, (∀ h : ℂˣ, (h : ℂ) * starRingEnd ℂ h = 1 → (ω h : ℂ) = (h : ℂ) ^ j) ∧
    ((j = 0 ∧ ∃ μ : ℝˣ →* ℂˣ, μ * μ = ω.comp (Units.map Complex.ofRealHom.toMonoidHom) ∧
        τ.IsPiRep μ (μ * quasiChar 0 1)) ∨
      (j ≠ 0 ∧ ∃ μ₁ μ₂ : ℝˣ →* ℂˣ, μ₁ (-1) = 1 ∧
        μ₁ * μ₂ = quasiChar 0 1 * ω.comp (Units.map Complex.ofRealHom.toMonoidHom) ∧
        pairExponent μ₁ μ₂ = |j| ∧ τ.IsSigmaRep μ₁ μ₂))

end SystemRep

/-- `S₀(ℂ, ω)`: `Φ(xh) = ω⁻¹(h)Φ(x)` for `h h̄ = 1`, and `Φ(z) = e^{-2π|u| z z̄} P(z, z̄)`.
See more: jacquet-langlands-gl2, Lemma 5.12, statement.
Catalogue: nt-def-s0-c-the-gaussian-times-polynomial-subspace-of-s-c. -/
def gaussianPolynomialSubspace (ω : ℂˣ →* ℂˣ) (u : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {Φ | (∀ (h : ℂˣ) x, (h : ℂ) * starRingEnd ℂ h = 1 →
      Φ (x * h) = ((ω h)⁻¹ : ℂˣ) * Φ x) ∧ ∃ P : MvPolynomial (Fin 2) ℂ, ∀ z, Φ z =
      Complex.exp (-(2 * Real.pi * |u| : ℝ) * (z * starRingEnd ℂ z)) *
        MvPolynomial.eval ![z, starRingEnd ℂ z] P}
  zero_mem' := ⟨fun _ _ _ => by simp only [Pi.zero_apply, Units.val_inv_eq_inv_val, mul_zero], 0,
    fun _ => by
      simp only [Pi.zero_apply, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, map_zero, mul_zero]⟩
  add_mem' := fun ⟨h1, P, hP⟩ ⟨h2, Q, hQ⟩ =>
    ⟨fun h x hh => by
      simp only [Pi.add_apply, h1 h x hh, Units.val_inv_eq_inv_val, h2 h x hh, mul_add], P + Q,
      fun z => by
        simp only [Pi.add_apply, hP, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul,
          Nat.succ_eq_add_one, Nat.reduceAdd, hQ, map_add, mul_add]⟩
  smul_mem' c _ := fun ⟨h1, P, hP⟩ =>
    ⟨fun h x hh => by
      simp only [Pi.smul_apply, h1 h x hh, Units.val_inv_eq_inv_val, smul_eq_mul, mul_left_comm],
      c • P, fun z => by
        simp only [Pi.smul_apply, hP, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_left_comm,
          neg_mul, mul_neg, Nat.succ_eq_add_one, Nat.reduceAdd, smul_eq_mul,
          MvPolynomial.smul_eval]⟩

end Real.GLTwo
