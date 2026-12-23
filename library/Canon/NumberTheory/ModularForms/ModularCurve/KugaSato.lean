import Canon.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.Complex.Periodic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory Limits PowerSeries

noncomputable section

universe u

namespace WeierstrassCurve

/-- The universal elliptic curve `E_j : y² + xy = x³ - 36/(j - 1728) x - 1/(j - 1728)` over the
rational function field `K(j)`. The source takes `K = ℚ`. The curve has discriminant
`j² / (j - 1728)³` and `j`-invariant `j`, in every characteristic.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, p. 35, prose.
Catalogue: nt-con-universal-elliptic-curve-over-the-j-line. -/
def universalJLine (K : Type*) [Field K] : WeierstrassCurve (RatFunc K) where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -36 / (RatFunc.X - 1728)
  a₆ := -1 / (RatFunc.X - 1728)

/-- The period lattice `Λ ⊆ ℂ` of a Weierstrass curve `W` over `ℂ` with its invariant differential
`ω`. It is the lattice `Λ` with `g₂(Λ) = c₄(W) / 12` and `g₃(Λ) = c₆(W) / 216`, so that
`z ↦ (℘(z), ℘'(z) / 2)` followed by a change of variables with `u = 1` takes `ℂ / Λ` to `W(ℂ)` and
`dz` to `ω`. By uniformisation there is exactly one such lattice, the lattice of the periods
`∫_γ ω` for `γ ∈ H₁(W(ℂ), ℤ)`. The definition takes the supremum over all such lattices, so a
singular `W` gets `⊥`. Replacing `ω` by `u ω` replaces `Λ` by `u Λ`.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, §1.1, unnumbered, p. 17.
Catalogue: nt-con-period-lattice-of-an-elliptic-curve. -/
def periodLattice (W : WeierstrassCurve ℂ) : Submodule ℤ ℂ :=
  ⨆ (L : PeriodPair) (_ : L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216), L.lattice

end WeierstrassCurve

namespace ModularForm

/-- Tate's `q` as a power series in `j⁻¹`: `q = j⁻¹ + 744 j⁻² + 750420 j⁻³ + ⋯`, the compositional
inverse of `j⁻¹ = q / φ(q)`. Here `φ(q) = q j(q) = 1728 E₄³ / ((E₄³ - E₆²) / q)`,
`E₄ = 1 + 240 Σ σ₃(n) qⁿ` and `E₆ = 1 - 504 Σ σ₅(n) qⁿ`, so `E₄³ - E₆² = 1728 Δ`. The
coefficients are given by Lagrange inversion: `[Jⁿ] q = (1/n) [q^{n-1}] φⁿ`. They are computed
over `ℚ` and are integers.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, equation (1.1.3), p. 19.
Catalogue: nt-con-tate-s-q-as-a-power-series-in-j-1. -/
def tateQSeries : ℚ⟦X⟧ :=
  let e₄ : ℚ⟦X⟧ := mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℚ)
  let e₆ : ℚ⟦X⟧ := mk fun n => if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℚ)
  let qj : ℚ⟦X⟧ := C (1728 : ℚ) * e₄ ^ 3 * (mk fun n => coeff (n + 1) (e₄ ^ 3 - e₆ ^ 2))⁻¹
  mk fun n => if n = 0 then 0 else (n : ℚ)⁻¹ * coeff (n - 1) (qj ^ n)

end ModularForm

namespace UpperHalfPlane

/-- The multiplicative Tate period `q = e^{2πiτ}` of `τ ∈ ℍ`, as a unit of `ℂ`. It satisfies
`|q| < 1`.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, §1.1, unnumbered, p. 17.
Catalogue: nt-con-tate-parametrization-of-an-elliptic-curve-over-c. -/
def tatePeriod (τ : ℍ) : ℂˣ :=
  Units.mk0 (Function.Periodic.qParam 1 τ) (Function.Periodic.qParam_ne_zero _)

/-- The Tate parametrization `ℂ / ⟨1, τ⟩ → ℂ^× / q^ℤ`, `z ↦ e^{2πiz}`, with `q = e^{2πiτ}`. It is
an isomorphism, which together with `E(ℂ) ≃ ℂ / ⟨1, τ⟩` gives `E(ℂ) ≃ ℂ^× / q^ℤ`.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, §1.1, unnumbered, p. 17.
Catalogue: nt-con-tate-parametrization-of-an-elliptic-curve-over-c. -/
def tateParametrization (τ : ℍ) :
    (periodPair τ).Torus →+ Additive (ℂˣ ⧸ Subgroup.zpowers (tatePeriod τ)) :=
  QuotientAddGroup.lift (M := Additive (ℂˣ ⧸ Subgroup.zpowers (tatePeriod τ))) _
    (AddMonoidHom.mk' (fun z => Additive.ofMul (QuotientGroup.mk
      (Units.mk0 (Function.Periodic.qParam 1 z) (Function.Periodic.qParam_ne_zero z)) :
        ℂˣ ⧸ Subgroup.zpowers (tatePeriod τ)))
      fun a b => by
        have e : Units.mk0 (Function.Periodic.qParam 1 (a + b)) (Function.Periodic.qParam_ne_zero _)
            = Units.mk0 (Function.Periodic.qParam 1 a) (Function.Periodic.qParam_ne_zero _) *
              Units.mk0 (Function.Periodic.qParam 1 b) (Function.Periodic.qParam_ne_zero _) :=
          Units.ext (by simp [Function.Periodic.qParam, mul_add, Complex.exp_add])
        simp only [e]
        rfl) <| by
    have key : ∀ z ∈ Submodule.span ℤ {(periodPair τ).ω₁, (periodPair τ).ω₂},
        Units.mk0 (Function.Periodic.qParam 1 z) (Function.Periodic.qParam_ne_zero z) ∈
          Subgroup.zpowers (tatePeriod τ) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · simp [tatePeriod, periodPair]
        · convert (Subgroup.zpowers (tatePeriod τ)).one_mem
          exact Units.ext (by
            simp [periodPair, Function.Periodic.qParam, Complex.exp_two_pi_mul_I])
      | zero =>
        convert (Subgroup.zpowers (tatePeriod τ)).one_mem
        exact Units.ext (by simp [Function.Periodic.qParam])
      | add x y _ _ hx hy =>
        convert (Subgroup.zpowers (tatePeriod τ)).mul_mem hx hy using 1
        exact Units.ext (by simp [Function.Periodic.qParam, mul_add, Complex.exp_add])
      | smul n x _ hx =>
        convert (Subgroup.zpowers (tatePeriod τ)).zpow_mem hx n using 1
        refine Units.ext ?_
        rw [Units.val_mk0, Units.val_zpow_eq_zpow_val, Units.val_mk0, Function.Periodic.qParam,
          Function.Periodic.qParam, ← Complex.exp_int_mul, zsmul_eq_mul]
        congr 1
        ring
    intro z hz
    rw [AddMonoidHom.mem_ker]
    show Additive.ofMul (QuotientGroup.mk (Units.mk0 (Function.Periodic.qParam 1 z)
      (Function.Periodic.qParam_ne_zero z)) : ℂˣ ⧸ Subgroup.zpowers (tatePeriod τ)) = 0
    rw [ofMul_eq_zero, QuotientGroup.eq_one_iff]
    exact key z hz

end UpperHalfPlane

namespace AlgebraicGeometry

/-- The `k`-fold fibre power `E_k = E ×_S ⋯ ×_S E` of a scheme `E` over `S`, as an `S`-scheme: the
product of `k` copies of `E` in `Over S`. With `E` the universal elliptic curve over the modular
curve `M_n ⊗ 𝔽_p` (`n ≥ 3`) it is the Kuga–Sato variety. `E₀ = S` and `E₁ = E`.
See more: Deligne, *Formes modulaires et représentations l-adiques* (Sém. Bourbaki 355), p. 32
(printed p. 169), prose preceding Lemme 5.4.
Catalogue: nt-con-kuga-sato-variety. -/
def kugaSato {S : Scheme.{u}} (E : Over S) (k : ℕ) : Over S :=
  ∏ᶜ fun _ : Fin k => E

end AlgebraicGeometry

namespace Representation

/-- `V_n = W^{K_n}`: the vectors of `W` fixed by the kernel `K_n` of a reduction map
`red : G → GL₂(ℤ/n)`. In the source `G = GL₂(ℤ̂)` acts on `W = lim_m V_m`. For `n ≥ 3` this
recovers `V_n` (3.12), and for `n = 1, 2` it is the definition. Any `G` and any `red` are
allowed.
See more: Deligne, *Formes modulaires et représentations l-adiques* (Sém. Bourbaki 355), §3, p. 21,
prose, unnumbered.
Catalogue: nt-def-ad-hoc-module-v-n-for-n-1-or-2. -/
def levelInvariants {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] {n : ℕ}
    (ρ : Representation k G V) (red : G →* GL (Fin 2) (ZMod n)) : Submodule k V :=
  invariants (MonoidHom.comp ρ red.ker.subtype)

end Representation
