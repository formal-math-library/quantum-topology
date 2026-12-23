import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing
import Mathlib.RingTheory.TensorProduct.Maps

open Polynomial TensorProduct
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime] {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar]

open scoped Classical in
/-- The prolongation of a logarithm `L` on `O_K̄^×` to `K̄^×` fixed by `log p = c`: for `x ∈ K̄^×`
choose `r, s ∈ ℤ`, `r > 0`, with `x^r/p^s ∈ O_K̄^×` (`‖x^r/p^s‖ = 1`) and set
`log x = r⁻¹(s c + L(x^r/p^s))`; `0` when no such `r, s` exist (e.g. at `x = 0`).
See more: fontaine-corps-periodes, n° 4.2.1.
Catalogue: nt-con-a-chosen-galois-equivariant-extension-of-log-to-k. -/
def logExtension (L : Kbar → Kbar) (c x : Kbar) : Kbar :=
  if h : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1 then
    (h.choose : Kbar)⁻¹ * ((h.choose_spec.2.choose : Kbar) * c +
      L (x ^ h.choose / (p : Kbar) ^ h.choose_spec.2.choose))
  else 0

/-- The logarithm `log y = Σ_{n ≥ 1} (-1)^{n+1} (y - 1)^n / n` of a topological `ℚ`-algebra `B`
(`B⁺_dR` or `B_dR`), the sum of the series in the topology of `B` (it converges for
`y ∈ 1 + Fil¹ B⁺_dR`; `0` where it does not converge), with coefficients `(-1)^n / (n + 1) ∈ ℚ`.
The coefficients are those of Mathlib's `PowerSeries.log` (`log(1 + X)`) at `X = y - 1`.
See more: fontaine-corps-periodes, n° 4.2.2.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
def deRhamLog {B : Type*} [CommRing B] [Algebra ℚ B] [TopologicalSpace B] (y : B) : B :=
  ∑' n : ℕ, algebraMap ℚ B ((-1) ^ n / ((n : ℚ) + 1)) * (y - 1) ^ (n + 1)

variable {BdR : Type*} [Field BdR] [Algebra ℚ BdR] [TopologicalSpace BdR]

variable {G : Type} [Group G] [MulSemiringAction G Kbar] {Bcris : Type*} [CommRing Bcris]
  [Algebra Bcris BdR] [Algebra Kbar BdR]

/-- Fontaine's formula `λ(a) + log([b]/b⁽⁰⁾) + log(b⁽⁰⁾)` for `λ_dR(x)`, `x = a b ∈ (Fr R)^×`
(`a ∈ R^×`, `b⁽⁰⁾ ∈ K̄^×`), evaluated at given representatives: an element `a` standing for
`λ(a) ∈ B_cris`, an element `tb` standing for the Teichmüller `[b] ∈ B_dR` and `y` standing for
`b⁽⁰⁾ ∈ K̄`, with `log` the chosen extension on `K̄^×` and `deRhamLog` on `tb / y`. The three
arguments are unrelated here; this is not `λ_dR` as a map on `(Fr R)^×`, since `Fr R`, `[·]`,
`·⁽⁰⁾` and `λ` on `R^×` are not part of this setting.
See more: fontaine-corps-periodes, n° 4.2.2.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
def deRhamLambda (log : GaloisLogarithm p Kbar G) (a : Bcris) (tb : BdR) (y : Kbar) : BdR :=
  algebraMap Bcris BdR a + deRhamLog (tb / algebraMap Kbar BdR y) +
    algebraMap Kbar BdR (log.toFun y)

variable {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris] [Algebra K₀ BdR]
  [IsScalarTower K₀ Bcris BdR]

/-- `ι⁺ : B_t⁺ = B⁺_cris[u] → B_dR`, the `B⁺_cris`-algebra map with `u = λ_t(p̃) ↦ λ_dR(p̃) =
log([p̃]/p) + log p`, `tp = [p̃]` (here `Bst Bplus` plays the role of `B_t⁺`).
See more: fontaine-corps-periodes, n° 4.2.2.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
def Bst.iotaPlus (Bplus : Subalgebra K₀ Bcris) (log : GaloisLogarithm p Kbar G) (tp : BdR) :
    Bst Bplus →ₐ[K₀] BdR :=
  aevalTower ((IsScalarTower.toAlgHom K₀ Bcris BdR).comp Bplus.val)
    (deRhamLambda p log (0 : Bcris) tp (p : Kbar))

variable [Algebra K BdR] [Algebra K₀ K] [IsScalarTower K₀ K BdR]

/-- `ι_K : K ⊗_{K₀} B_st → B_dR`, `a ⊗ b ↦ a ι(b)`, the `K`-linear extension of a `B_cris`-algebra
map `ι : B_st → B_dR`; the source's is `ι = Bst.logEmbedding p log ℓ`.
See more: fontaine-corps-periodes, n° 4.2.3.
Catalogue: nt-con-extension-of-to-b-st-and-to-k-scalar-extensions. -/
def Bst.iotaK (ι : Bst Bcris →ₐ[Bcris] BdR) : K ⊗[K₀] Bst Bcris →ₐ[K] BdR :=
  Algebra.TensorProduct.lift (Algebra.ofId K BdR) (ι.restrictScalars K₀)
    fun _ _ ↦ Commute.all _ _

/-- `ῑ : K ⊗_{K₀} B_t⁺ → B_dR`, `a ⊗ b ↦ a ι⁺(b)`, the `K`-linear extension of `ι⁺`.
See more: fontaine-corps-periodes, n° 4.2.3.
Catalogue: nt-con-extension-of-to-b-st-and-to-k-scalar-extensions. -/
def Bst.iotaBar (Bplus : Subalgebra K₀ Bcris) (log : GaloisLogarithm p Kbar G) (tp : BdR) :
    K ⊗[K₀] Bst Bplus →ₐ[K] BdR :=
  Algebra.TensorProduct.lift (Algebra.ofId K BdR) (Bst.iotaPlus p Bplus log tp)
    fun _ _ ↦ Commute.all _ _

/-- The canonical embedding `ι : B_st → B_dR`, the `ι` of the choice `log p = 0`:
`u = log[p̃] ↦ ℓ = log([p̃]/p)`; the canonical `ι_K` is `Bst.iotaK (Bst.canonicalEmbedding ℓ)`.
See more: fontaine-corps-periodes, n° 4.2.5, Remarque c).
Catalogue: nt-def-canonical-embedding-of-b-st-into-b-dr. -/
def Bst.canonicalEmbedding (ℓ : BdR) : Bst Bcris →ₐ[Bcris] BdR :=
  aeval ℓ

/-- The canonical monodromy operator `N = −d/du` of `B_st = B_cris[u]`: the `N_v = −v(p) d/du` of
the valuation `v = v₀` normalised by `v₀(p) = 1`.
See more: fontaine-corps-periodes, n° 3.2.4, Remarque.
Catalogue: nt-def-canonical-monodromy-operator. -/
def Bst.canonicalMonodromy : Bst Bcris →ₗ[Bcris] Bst Bcris :=
  -derivative

end PAdicHodge
