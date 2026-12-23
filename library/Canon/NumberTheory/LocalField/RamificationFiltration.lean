import Canon.NumberTheory.LocalField.Ramification
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.UniformSpace.Completion

noncomputable section

namespace IsDiscreteValuationRing

variable (B : Type*) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] {G : Type*} [Group G]
  [MulSemiringAction G B]

/-- Artin's function `i_G(σ) = min_{b ∈ B} v_B(σ b - b)` (normalised valuation of `B`, `⊤` for
`σ` acting trivially); when `B = A[x]` is monogenic over `A = B^G` it is `v_B(σ x - x)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, equation (A.13), p. 191.
Catalogue: nt-not-artin-s-i-g-function. -/
def artinFun (σ : G) : ℕ∞ :=
  ⨅ b : B, addVal B (σ • b - b)

end IsDiscreteValuationRing

namespace Ideal

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- The ramification group `G_u` for a real `u`: `G_u = G_i` for `i = ⌈u⌉` the least integer
`≥ u`; so `G_u = G` for `u ≤ -1` and `G_u = G_0` (inertia) for `-1 < u ≤ 0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.3.3, unnumbered prose, p. 192.
Catalogue: nt-not-ramification-groups-indexed-by-a-real-parameter-lower-number. -/
def lowerRamificationGroup (u : ℝ) : Subgroup G :=
  ramificationGroup G P ⌈u⌉

/-- Herbrand's function `φ(u) = ∫_0^u dt / [G_0 : G_t] = ∫_0^u |G_t| / |G_0| dt` (for finite `G`):
continuous, piecewise linear, `φ(u) = u` on `[-1, 0]`, slope `|G_i|/|G_0|` on `(i - 1, i)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, equations
(A.18)-(A.19), p. 193-194.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 200, unnumbered.
Original citation: Milne, Class Field Theory, §4.
See more: Sharifi, Algebraic Number Theory, Definition 9.3.19 (Upper numbering on ramification
groups).
Catalogue: nt-def-ramification-filtration. -/
def herbrandFun (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u,
    (Nat.card (lowerRamificationGroup G P t) : ℝ) / Nat.card (ramificationGroup G P 0)

/-- Herbrand's `ψ`, the inverse of `φ` on `[-1, ∞)`: `ψ(v)` is the least `u ≥ -1` with
`v ≤ φ(u)` (so `ψ(v) = -1` for `v ≤ -1`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, equations
(A.18)-(A.19), p. 193-194.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 200, unnumbered.
Original citation: Milne, Class Field Theory, §4.
See more: Sharifi, Algebraic Number Theory, Definition 9.3.19 (Upper numbering on ramification
groups).
Catalogue: nt-def-ramification-filtration. -/
def herbrandInv (v : ℝ) : ℝ :=
  sInf {u : ℝ | -1 ≤ u ∧ v ≤ herbrandFun G P u}

/-- The upper numbering `G^v = G_{ψ(v)}`, so that `G^{φ(u)} = G_u`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, equations
(A.18)-(A.19), p. 193-194.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 200, unnumbered.
Original citation: Milne, Class Field Theory, §4.
See more: Sharifi, Algebraic Number Theory, Definition 9.3.19 (Upper numbering on ramification
groups).
Catalogue: nt-def-ramification-filtration. -/
def upperRamificationGroup (v : ℝ) : Subgroup G :=
  lowerRamificationGroup G P (herbrandInv G P v)

/-- The last lower-numbering break `u_G = inf {u ≥ 0 | G_{u+ε} = 1 for all ε > 0}`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.1, unnumbered
(equation A.26).
Catalogue: nt-def-last-ramification-break-v-g-u-g-of-a-totally-ramified-extens. -/
def lowerRamificationBreak : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ ∀ ε > 0, lowerRamificationGroup G P (u + ε) = ⊥}

/-- The last upper-numbering break `v_G = inf {v ≥ 0 | G^{v+ε} = 1 for all ε > 0}`, so that
`u_G = ψ_G(v_G)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.1, unnumbered
(equation A.26).
Catalogue: nt-def-last-ramification-break-v-g-u-g-of-a-totally-ramified-extens. -/
def upperRamificationBreak : ℝ :=
  sInf {v : ℝ | 0 ≤ v ∧ ∀ ε > 0, upperRamificationGroup G P (v + ε) = ⊥}

end Ideal

namespace InfiniteGalois

variable (A K L : Type*) [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- The upper numbering `G^v` on `G = Gal(L/K)` for a possibly infinite Galois extension `L/K`
(`A = 𝒪_K`): `σ ∈ G^v` iff `σ|_M ∈ Gal(M/K)^v` for every finite Galois `K ⊆ M ⊆ L`, with
`Gal(M/K)` acting on `B_M = integralClosure A M` and `P_M = rad(𝔪_A B_M)` (the maximal ideal of
`B_M` when `A` is a henselian discrete valuation ring with fraction field `K`).
Wider than the usual definition: the code takes `A` to be any
commutative local ring with `Algebra A K` and a compatible `Algebra A L`. By our reading,
the usual `G^v` is meant only for `A` a henselian discrete valuation ring
with fraction field `K`; for other `A` this is not the usual notion. At `A = K`, `P_M = 0`
and, for `L/K` Galois, `G^v` is trivial for every `v > -1` (not proved here).
Original citation: Milne, Class Field Theory, §4.
See more: Kindler and Rülling, Introductory course on ℓ-adic sheaves, arXiv:1409.6899, Definition 3.54
(filtration on Gal(Ω/K) via upper numbering).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 200, unnumbered.
Catalogue: nt-def-ramification-filtration. -/
def upperRamificationGroup (v : ℝ) : Subgroup Gal(L/K) :=
  ⨅ (M : IntermediateField K L) (_ : IsGalois K M) (_ : FiniteDimensional K M),
    haveI : Normal K M := IsGalois.to_normal
    (Ideal.upperRamificationGroup Gal(M/K)
        (((IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A M))).radical)
        v).comap (AlgEquiv.restrictNormalHom M)

end InfiniteGalois

/-- A Lie filtration `G(1) ⊇ G(2) ⊇ ⋯` of a Hausdorff topological group `G` (the source's
`d`-dimensional `p`-adic Lie group, `p` prime; its analytic structure is not imposed): normal
subgroups forming a basis of neighbourhoods of `1`, `G(1)` compact and nontrivial,
`G(n) = {s | s^p ∈ G(n+1)}`, and `[G(n) : G(n+1)] = p^d` for every `n` from some `n₀` on (the
source has `(G : G(n)) = p^{nd}` only after replacing `G` by `G(n₀)` and `G(n)` by `G(n₀ + n)`).
The source does not define ⸢Lie filtration⸣ on the pages cited: `normal`, `hasBasis_nhds_one` and
`relIndex_eventually` (obtained in the proof of Proposition A.84) are the writer's unpacking of that
term and of ⸢dimension `d`⸣.
The `G(n)` are then open, and `G(1)`, compact Hausdorff with the `p`-groups `G(1)/G(n)` as
quotients by a basis of open normal subgroups, is pro-`p`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.1, unnumbered
(equation A.28).
Catalogue: nt-def-lie-filtration-of-a-p-adic-lie-group. -/
structure LieFiltration (p d : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] where
  /-- The filtration `n ↦ G(n)`, `n ≥ 1`. -/
  toFun : ℕ+ → Subgroup G
  normal : ∀ n, (toFun n).Normal
  hasBasis_nhds_one : (nhds (1 : G)).HasBasis (fun _ : ℕ+ => True) (fun n => (toFun n : Set G))
  isCompact_one : IsCompact (toFun 1 : Set G)
  ne_bot : toFun 1 ≠ ⊥
  mem_iff_pow_mem : ∀ n s, s ∈ toFun n ↔ s ^ p ∈ toFun (n + 1)
  relIndex_eventually : ∃ n₀ : ℕ+, ∀ n ≥ n₀, (toFun (n + 1)).relIndex (toFun n) = p ^ d

/-- A totally ramified `ℤ_p`-extension `K_∞ = L` of `K`: `L/K` Galois with `Γ = Gal(L/K) ≅ ℤ_p`
as topological groups, every `γ ∈ Γ` acting trivially on the residue field of `L`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.2, unnumbered.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
structure ZpExtension (p : ℕ) [Fact p.Prime] (K L : Type*) [NormedField K] [NormedField L]
    [NormedAlgebra K L] where
  /-- `L/K` is Galois (of infinite degree, by `galEquiv`); `K_∞ = L`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.2, unnumbered.
  Catalogue: nt-con-totally-ramified-z-p-extension. -/
  isGalois : IsGalois K L
  /-- `Γ = Gal(L/K) ≅ ℤ_p` as topological groups: Krull topology on `Γ`, the additive group of
  `ℤ_p` written multiplicatively; `γ = galEquiv⁻¹(1)` is a topological generator of `Γ`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.2, unnumbered.
  Catalogue: nt-con-totally-ramified-z-p-extension. -/
  galEquiv : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]
  /-- Total ramification: every `γ ∈ Γ` acts trivially on the residue field of `L`, i.e.
  `‖γ x - x‖ < 1` whenever `‖x‖ ≤ 1`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.2, unnumbered.
  Catalogue: nt-con-totally-ramified-z-p-extension. -/
  totallyRamified : ∀ (σ : Gal(L/K)) (x : L), ‖x‖ ≤ 1 → ‖σ x - x‖ < 1

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  (E : ZpExtension p K L)

/-- `Γ(n) = Γ_n ⊆ Γ`, the subgroup corresponding to `p^n ℤ_p` (generated by `γ^{p^n}`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.2, unnumbered.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
def galSubgroup (n : ℕ) : Subgroup Gal(L/K) :=
  (powMonoidHom (p ^ n) : Multiplicative ℤ_[p] →* _).range.comap E.galEquiv.toMulEquiv.toMonoidHom

/-- The layer `K_n = L^{Γ(n)}`, of degree `p^n` over `K`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.2, unnumbered.
Catalogue: nt-con-totally-ramified-z-p-extension. -/
def layer (n : ℕ) : IntermediateField K L :=
  IntermediateField.fixedField (E.galSubgroup n)

variable [CharZero K]

/-- Tate's normalized trace `R_n : K_∞ → K_n`, `R_n(x) = p^{-m} Tr_{K_{n+m}/K_n}(x)` for
`x ∈ K_{n+m}` (independent of `m`, as `[K_{n+m} : K_n] = p^m`); `R = R_0`. It is Mathlib's
normalized trace `x ↦ [K_n(x) : K_n]⁻¹ Tr_{K_n(x)/K_n}(x)` over `K_n`, a `K_n`-linear retraction
of `L` onto `K_n` (characteristic `0`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.93.
Catalogue: nt-def-tate-s-normalized-trace-map. -/
def normalizedTrace (n : ℕ) : L →ₗ[E.layer n] E.layer n :=
  haveI := E.isGalois
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  Algebra.normalizedTrace (E.layer n) L

/-- The increment `R*_{n+1}(x) = R_{n+1}(x) - R_n(x)` of the normalized traces, a `K`-linear
endomorphism of `K_∞ = L`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.93.
Catalogue: nt-def-tate-s-normalized-trace-map. -/
def normalizedTraceIncr (n : ℕ) : L →ₗ[K] L :=
  (E.layer (n + 1)).val.toLinearMap ∘ₗ (E.normalizedTrace (n + 1)).restrictScalars K -
    (E.layer n).val.toLinearMap ∘ₗ (E.normalizedTrace n).restrictScalars K

/-- `X_n = {x ∈ K̂_∞ | R̂_n(x) = 0}`, `R̂_n` the extension of `R_n` by continuity to `K̂_∞`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.4.2, unnumbered (before
Proposition A.97).
Catalogue: nt-def-kernel-x-n-of-tate-s-normalized-trace-on-the-completed-z-p-t. -/
def normalizedTraceKernel (n : ℕ) : Set (UniformSpace.Completion L) :=
  UniformSpace.Completion.map (fun x : L => (E.normalizedTrace n x : L)) ⁻¹'
    {((0 : L) : UniformSpace.Completion L)}

end ZpExtension
