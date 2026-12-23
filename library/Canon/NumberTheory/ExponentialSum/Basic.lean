import Canon.NumberTheory.LocalField.TateThesis
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Fourier.ZMod

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- The Fourier transform on `ℤ_N` of Green–Tao: for `f : ℤ_N → ℂ` and `ξ ∈ ℤ_N`,
`f̂(ξ) = 𝔼_{x ∈ ℤ_N} f(x) e^{-2πixξ/N}`, the average (not the sum) over `x`. It is Mathlib's
unnormalised `ZMod.dft` divided by `N`.
See more: green-tao-primes-ap, footnote 12, §5, p. 13.
Catalogue: nt-def-fourier-transform-on-z-nz. -/
def averagedDFT (f : ZMod N → ℂ) (ξ : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * dft f ξ

/-- The Wiener (algebra) norm on `ℤ_N`: `‖g‖_A = ‖ĝ‖_1 = Σ_{ξ ∈ ℤ_N} |ĝ(ξ)|`, the `ℓ¹` norm of the
averaged Fourier transform `ĝ = ZMod.averagedDFT g`.
See more: green-tao-primes-ap, §6, remark, p. 25, unnumbered.
Catalogue: nt-def-wiener-algebra-norm. -/
def wienerNorm (g : ZMod N → ℂ) : ℝ :=
  ∑ ξ, ‖averagedDFT g ξ‖

end ZMod

namespace Complex

/-- The domain `D^m_σ` of tuples `(z_1, …, z_m, z_1', …, z_m')` in which every coordinate `z_j`
and `z_j'` has real part strictly between `-σ` and `100`. The coordinate `z_j` is `inl j` and
`z_j'` is `inr j`.
See more: green-tao-primes-ap, Definition 10.2, p. 45.
Catalogue: nt-def-the-domain-d-m-and-the-c-k-d-m-norm. -/
def stripDomain (m : ℕ) (σ : ℝ) : Set (Fin m ⊕ Fin m → ℂ) :=
  {z | ∀ i, -σ < (z i).re ∧ (z i).re < 100}

/-- The `C^k(D^m_σ)` norm of `G : ℂ^{2m} → ℂ`: the supremum, over the mixed partial derivatives
`∂_{v_1} ⋯ ∂_{v_j} G` of total order `j ≤ k` in the `2m` variables, of their sup-norm on `D^m_σ`,
valued in `[0, ∞]`.
See more: green-tao-primes-ap, Definition 10.2, p. 45.
Catalogue: nt-def-the-domain-d-m-and-the-c-k-d-m-norm. -/
def stripCkNorm (m : ℕ) (σ : ℝ) (k : ℕ) (G : (Fin m ⊕ Fin m → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨆ (j : ℕ) (_ : j ≤ k) (v : Fin j → Fin m ⊕ Fin m) (z ∈ stripDomain m σ),
    ‖iteratedFDeriv ℂ j G z (fun i => Pi.single (v i) 1)‖ₑ

end Complex

namespace FiniteField

/-- The exponential sum `S_q(V, f) = Σ_{x ∈ V(𝔽_q)} ψ(f(x))` of a regular function `f` on a
scheme `V` of finite type over `𝔽_p`, over a finite field `𝔽_q` (`q = p^n`, an `𝔽_p`-algebra):
`x` runs over the `𝔽_p`-morphisms `Spec 𝔽_q → V`, `f(x) ∈ 𝔽_q` is the pull-back of `f` along `x`,
and `ψ` is the standard additive character `a ↦ exp((2πi/p) Tr_{𝔽_q/𝔽_p} a)` of `𝔽_q`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 199.
See more: Kowalski, Exponential sums over definable subsets of finite fields, arXiv:math/0504316, §3,
equation (7)
Catalogue: nt-def-exponential-sum. -/
def exponentialSum (p : ℕ) [Fact p.Prime] (V : Over (Spec (.of (ZMod p))))
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] (f : Γ(V.left, ⊤))
    (F : Type) [Field F] [Finite F] [Algebra (ZMod p) F] : ℂ :=
  ∑ᶠ x : {x : Spec (.of F) ⟶ V.left //
      x ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) F))},
    standardAddChar p F ((Scheme.ΓSpecIso (.of F)).hom (x.1.appTop f))

end FiniteField
