import Canon.RepresentationTheory.Smooth.Coefficient
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

open MeasureTheory WithZero

namespace AddChar

variable {K R : Type*} [Field K] [Valued K ℤᵐ⁰] [Monoid R]

/-- The conductor `a(ψ) ∈ ℤ` of an additive character `ψ` of a discretely valued field `K`: the
largest `c` such that `ψ` is trivial on
`𝔪^{-c} = ϖ^{-c} 𝒪 = {x | v x ≤ exp c}`.
The set of such `c` is downward closed; for `ψ` nontrivial and continuous on a local field it is
nonempty and bounded above, so the supremum is a maximum. For `ψ` trivial (excluded by the source)
the set is `ℤ` and the value is the junk `sSup ℤ = 0`.
See more: laumon-1987-fourier-weil, p. 182, prose
(defining a(ψ_x) in the functional equation display).
Catalogue: rt-def-conductor-additive-character. -/
noncomputable def conductor (ψ : AddChar K R) : ℤ :=
  sSup {c : ℤ | ∀ x : K, Valued.v x ≤ exp c → ψ x = 1}

end AddChar

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)]

/-- The `ψ`-self-dual rescaling of a measure `μ` on `M_n(K)`: `(μ(L) μ(L^⊥))^{-1/2} • μ` with
`L = M_n(𝒪)` and `L^⊥ = {y | ψ(Tr(xy)) = 1 for all x ∈ L}` its dual lattice. For `μ` a Haar
measure this is the unique Haar measure with `vol(L) vol(L^⊥) = 1`, the one for which the Fourier
transform satisfies `φ̂̂(x) = φ(-x)`; it does not depend on the Haar measure `μ` chosen.
See more: laumon-1987-fourier-weil, p. 182, display defining φ̂ (unnumbered).
Catalogue: rt-def-fourier-transform-matrix-space. -/
noncomputable def selfDualMeasure (ψ : AddChar K Circle) (μ : Measure (Matrix n n K)) :
    Measure (Matrix n n K) :=
  (μ {x | ∀ i j, Valued.v (x i j) ≤ 1} *
      μ {y | ∀ x : Matrix n n K, (∀ i j, Valued.v (x i j) ≤ 1) → ψ (trace (x * y)) = 1}) ^
    (-(1 / 2 : ℝ)) • μ

/-- The Fourier transform on `M_n(K)` relative to an additive character `ψ`:
`φ̂(y) = ∫_{M_n(K)} φ(x) ψ(Tr(xy)) dx`, `dx` the `ψ`-self-dual Haar measure (`selfDualMeasure`).
Mathlib's `VectorFourier.fourierIntegral` integrates against `ψ(-L(x, y))`; with `L` the trace
pairing `(x, y) ↦ Tr(xy)` the source's sign is its value at `-y`.
See more: laumon-1987-fourier-weil, p. 182, display defining φ̂ (unnumbered).
Catalogue: rt-def-fourier-transform-matrix-space. -/
noncomputable def fourierTransform (ψ : AddChar K Circle) (μ : Measure (Matrix n n K))
    (φ : Matrix n n K → ℂ) (y : Matrix n n K) : ℂ :=
  VectorFourier.fourierIntegral ψ (selfDualMeasure ψ μ)
    ((LinearMap.mul K (Matrix n n K)).compr₂ (traceLinearMap n K K)) φ (-y)

/-- The Schwartz–Bruhat space `C_c^∞(M_n(K))`: locally constant, compactly supported functions.
See more: laumon-1987-fourier-weil, p. 182, display defining φ̂ (unnumbered).
Catalogue: rt-def-fourier-transform-matrix-space. -/
def schwartzBruhat : Set (Matrix n n K → ℂ) :=
  {φ | IsLocallyConstant φ ∧ HasCompactSupport φ}

namespace GeneralLinearGroup

open scoped Classical in
/-- The Godement–Jacquet zeta integral
`Z(φ, u; t) = ∫_{GL_n(K)} φ(g) f(g) (t q^{(1-n)/2})^{v(det g)} dg` as a formal Laurent series
in `t`, for `f = f_u = ρ.coefficient u`: the coefficient of `t^m` is
`q^{(1-n)m/2} ∫_{v(det g) = m} φ(g) f(g) dg` (`q^{1/2}` the positive root). For `φ` compactly
supported the levels `m` occurring are bounded below; otherwise the value is the junk `0`.
The normalisation `q^{n/2}` is not used: it contradicts the functional equation `t ↦ 1/(qt)` and
`L(χ; t) = 1/(1 - χ(ϖ) t)` of the same section.
See more: laumon-1987-fourier-weil, Display, p. 182 (unnumbered, between the fixing of p^{1/2}, dx_g
and the definition of L(π_x;t) via (3.1.3)).
Catalogue: rt-def-godement-jacquet-zeta-integral. -/
noncomputable def godementJacquetZeta (μ : Measure (GL n K)) (φ : Matrix n n K → ℂ)
    (f : GL n K → ℂ) : LaurentSeries ℂ :=
  let a : ℤ → ℂ := fun m =>
    (Real.sqrt (Nat.card (Valued.ResidueField K)) : ℂ) ^ ((1 - (Fintype.card n : ℤ)) * m) *
      ∫ g in {g : GL n K | Valued.v (g : Matrix n n K).det = exp (-m)}, φ g * f g ∂μ
  if h : BddBelow (Function.support a) then HahnSeries.ofSuppBddBelow a h else 0

end GeneralLinearGroup

end Matrix

namespace Representation

open Matrix.GeneralLinearGroup

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)] [AddCommGroup V] [Module ℂ V]

/-- `End_f(V)`: the finite-rank endomorphisms `u` of `V` that are smooth, i.e. fixed on both
sides by an open subgroup `H` of `GL_n(K)` (`u ∘ π(h) = u = π(h) ∘ u` for `h ∈ H`).
See more: laumon-1987-fourier-weil, p. 182-183, prose
(defining a(π_x) via a(π_x,ψ_x) = a(π_x) + n a(ψ_x)).
Catalogue: rt-def-conductor-local-representation-gl-n. -/
def smoothFiniteRankEnd (ρ : Representation ℂ (GL n K) V) : Set (Module.End ℂ V) :=
  {u | FiniteDimensional ℂ (LinearMap.range u) ∧ ∃ H : Subgroup (GL n K),
    IsOpen (H : Set (GL n K)) ∧ ∀ h ∈ H, u ∘ₗ ρ h = u ∧ ρ h ∘ₗ u = u}

/-- The Godement–Jacquet local factors of `π`: polynomials `L = L(π; t)⁻¹`, `Lv = L(π̌; t)⁻¹` with
constant term `1`, each the generator of the ideal of `P` making every `P Z` a Laurent
polynomial (for `π̌` the coefficients are `g ↦ f_u(g⁻¹) = f_{uᵗ}(g)`), some `Z ≠ 0`, and the
local functional equation `Lv Z(φ̂, uᵗ)(1/(qt)) = ε t^a · L Z(φ, u)(t)`, read on the coefficient
of `t^k`. The exponent `a = a(π, ψ)`; existence and uniqueness are Godement–Jacquet's theorem.
See more: laumon-1987-fourier-weil, p. 182-183, prose
(defining a(π_x) via a(π_x,ψ_x) = a(π_x) + n a(ψ_x)).
Catalogue: rt-def-conductor-local-representation-gl-n. -/
structure GodementJacquetFactors (ρ : Representation ℂ (GL n K) V) (ψ : AddChar K Circle)
    (μM : Measure (Matrix n n K)) (μ : Measure (GL n K)) where
  /-- `L(π; t)⁻¹`. -/
  L : Polynomial ℂ
  /-- `L(π̌; t)⁻¹`. -/
  Lv : Polynomial ℂ
  /-- The local constant `ε(π, ψ)`. -/
  ε : ℂ
  /-- The exponent `a(π, ψ)` of `ε(π, ψ; t) = ε(π, ψ) t^{a(π, ψ)}`. -/
  exponent : ℤ
  L_coeff_zero : L.coeff 0 = 1
  Lv_coeff_zero : Lv.coeff 0 = 1
  ε_ne_zero : ε ≠ 0
  L_dvd_iff : ∀ P : Polynomial ℂ, L ∣ P ↔ ∀ φ ∈ Matrix.schwartzBruhat, ∀ u ∈ ρ.smoothFiniteRankEnd,
    (HahnSeries.ofPowerSeries ℤ ℂ P * godementJacquetZeta μ φ (ρ.coefficient u)).support.Finite
  Lv_dvd_iff : ∀ P : Polynomial ℂ, Lv ∣ P ↔ ∀ φ ∈ Matrix.schwartzBruhat,
    ∀ u ∈ ρ.smoothFiniteRankEnd, (HahnSeries.ofPowerSeries ℤ ℂ P *
      godementJacquetZeta μ φ (fun g => ρ.coefficient u g⁻¹)).support.Finite
  zeta_ne_zero : ∃ φ ∈ Matrix.schwartzBruhat, ∃ u ∈ ρ.smoothFiniteRankEnd,
    godementJacquetZeta μ φ (ρ.coefficient u) ≠ 0
  functional_equation : ∀ φ ∈ Matrix.schwartzBruhat, ∀ u ∈ ρ.smoothFiniteRankEnd, ∀ k : ℤ,
    (Nat.card (Valued.ResidueField K) : ℂ) ^ k * (HahnSeries.ofPowerSeries ℤ ℂ Lv *
      godementJacquetZeta μ (Matrix.fourierTransform ψ μM φ)
        (fun g => ρ.coefficient u g⁻¹)).coeff (-k) =
    ε * (HahnSeries.ofPowerSeries ℤ ℂ L * godementJacquetZeta μ φ (ρ.coefficient u)).coeff
      (k - exponent)

open scoped Classical in
/-- The conductor `a(π) = a(π, ψ) - n a(ψ)` of a representation `π` of `GL_n(K)`, `a(π, ψ)` the
exponent of the `ε`-factor of any `GodementJacquetFactors` datum (all data share it), for `μM`,
`μ` Haar measures on `M_n(K)`, `GL_n(K)`. For `π` admissible irreducible and `ψ` nontrivial it is
a natural number independent of `ψ`, `μM`, `μ`; without a datum the value is the junk `0`.
See more: laumon-1987-fourier-weil, p. 182-183, prose
(defining a(π_x) via a(π_x,ψ_x) = a(π_x) + n a(ψ_x)).
Catalogue: rt-def-conductor-local-representation-gl-n. -/
noncomputable def conductor (ρ : Representation ℂ (GL n K) V) (ψ : AddChar K Circle)
    (μM : Measure (Matrix n n K)) (μ : Measure (GL n K)) : ℤ :=
  if h : Nonempty (GodementJacquetFactors ρ ψ μM μ) then
    h.some.exponent - Fintype.card n * ψ.conductor
  else 0

end Representation
