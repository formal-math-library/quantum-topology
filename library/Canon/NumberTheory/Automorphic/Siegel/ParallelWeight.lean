import Canon.NumberTheory.Automorphic.AutomorphicRepresentation
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

open scoped Manifold ContDiff Matrix
open MeasureTheory AutomorphicRepresentation

noncomputable section

namespace LieAlgebra.Symplectic

variable {𝔤 ι : Type*}

/-- `e : 𝔤 → ∏_{v ∈ ι} M₄(ℝ)` identifies the real Lie algebra `𝔤` with `∏_{v ∈ ι} 𝔤𝔰𝔭₄(ℝ)`:
`e` is injective, preserves brackets (`e⁅X, Y⁆ = [e X, e Y]` placewise), and its image is the
family of `Y` with `(Y v)ᵀ J + J (Y v) = c_v J` for some scalars `c_v`, where `J` is Mathlib's
`Matrix.J (Fin 2) ℝ`. It is the Lie algebra of `G(F'_∞) = ∏_{v real} GSp₄(ℝ)`.
Catalogue: nt-def-parallel-weight-two-automorphic-representation. -/
structure IsGSpFourFrame [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (e : 𝔤 →ₗ[ℝ] ι → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Prop where
  map_lie : ∀ (X Y : 𝔤) (w : ι), e ⁅X, Y⁆ w = e X w * e Y w - e Y w * e X w
  injective : Function.Injective e
  mem_range_iff : ∀ Y : ι → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, Y ∈ Set.range e ↔
    ∀ w, ∃ c : ℝ, (Y w)ᵀ * Matrix.J (Fin 2) ℝ + Matrix.J (Fin 2) ℝ * Y w = c • Matrix.J (Fin 2) ℝ

/-- `v` is a holomorphic vector of `K`-type `det²` with trivial infinitesimal central character
at every place `w ∈ ι`, for the action `lie` of `𝔤` and the frame `e`. For `X, Y` with
`e X, e Y` supported at `w`: (i) `𝔭⁻` kills `v`, i.e. `π(X)v - iπ(Y)v = 0` when
`e X = [[S, 0], [0, -S]]` and `e Y = [[0, S], [S, 0]]` with `Sᵀ = S`; (ii) `𝔨` acts by `d det²`,
i.e. `π(X)v = 2i tr(B) v` when `e X = [[A, B], [-B, A]]` with `Aᵀ = -A` and `Bᵀ = B`;
(iii) `π(X)v = 0` when `e X = 1`.
Catalogue: nt-def-parallel-weight-two-automorphic-representation. -/
def IsHolomorphicWeightTwoVector [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : 𝔤 → ι → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (lie : 𝔤 → Module.End ℂ V)
    (v : V) : Prop :=
  (∀ (w : ι) (S : Matrix (Fin 2) (Fin 2) ℝ) (X Y : 𝔤), S.IsSymm →
    e X = Pi.single w (Matrix.fromBlocks S 0 0 (-S)) →
      e Y = Pi.single w (Matrix.fromBlocks 0 S S 0) → lie X v - Complex.I • lie Y v = 0) ∧
  (∀ (w : ι) (A B : Matrix (Fin 2) (Fin 2) ℝ) (X : 𝔤), Aᵀ = -A → B.IsSymm →
    e X = Pi.single w (Matrix.fromBlocks A B (-B) A) →
      lie X v = (2 * Complex.I * (B.trace : ℂ)) • v) ∧
  ∀ (w : ι) (X : 𝔤), e X = Pi.single w 1 → lie X v = 0

end LieAlgebra.Symplectic

namespace GKModule

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : Type*} [Group K] [TopologicalSpace K]
  {Ad : Representation ℝ K 𝔤} {𝔨 : LieSubalgebra ℝ 𝔤} {exp : 𝔨 → K} {V : Type*}
  [AddCommGroup V] [Module ℂ V]

/-- The `(𝔤, K)`-module `M` has parallel weight 2 for the frame `e`. The data `𝔤`, `K`, `Ad`,
`𝔨` and `exp` are abstract: only `𝔤` is identified, through `e`, with `∏_{v ∈ ι} 𝔤𝔰𝔭₄(ℝ)`, and
`K` need not be a subgroup of `∏_{v ∈ ι} GSp₄(ℝ)`. The predicate says: `e` is a `𝔤𝔰𝔭₄`-frame
of `𝔤` (`IsGSpFourFrame`) with `e⁻¹(∏_v 𝔰𝔬₄) = 𝔨`; `M` is irreducible (no `𝔤`- and
`K`-stable subspace other than `0` and `M`); and `M` has a nonzero holomorphic vector of
`K`-type `det²` with trivial infinitesimal central character at every place
(`IsHolomorphicWeightTwoVector`). When `K` is a maximal compact subgroup of
`∏_{v ∈ ι} GSp₄(ℝ)` and `e` the derivative of the inclusion, this is BCGP's notion: `M` is
`⊠_v π_v`, with each `π_v` the holomorphic limit of discrete series of weight `(2, 2)`.
Catalogue: nt-def-parallel-weight-two-automorphic-representation. -/
def IsParallelWeightTwo (M : GKModule 𝔤 K Ad 𝔨 exp V) {ι : Type*} [DecidableEq ι]
    (e : 𝔤 →ₗ[ℝ] ι → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  LieAlgebra.Symplectic.IsGSpFourFrame e ∧ (∀ X : 𝔤, X ∈ 𝔨 ↔ ∀ w, (e X w)ᵀ = -e X w) ∧
    (∀ W : Submodule ℂ V, (∀ (X : 𝔤), ∀ x ∈ W, M.lie X x ∈ W) →
      (∀ (k : K), ∀ x ∈ W, M.rep k x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∃ v : V, v ≠ 0 ∧ LieAlgebra.Symplectic.IsHolomorphicWeightTwoVector e (fun X => M.lie X) v

end GKModule

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] [MeasurableSpace Ginf]
  [BorelSpace Ginf] {Kinf : Subgroup Ginf} [CompactSpace Kinf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] [MeasurableSpace Gfin] [BorelSpace Gfin]
  [SecondCountableTopologyEither Ginf Gfin] {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi]
  [AddCommGroup Vf] [Module ℂ Vf] {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf}

/-- Parallel weight 2 for `π = π_∞ ⊗ π^∞` (archimedean `(𝔤, K_∞)`-module `Mi`, finite part
`ρf`) on the library's abstract carrier. `Ginf`, `Kinf`, `Gfin`, `Γ`, `A` and the measures are
arbitrary carrier data, not tied to `GSp₄` over `F'`. `GSp₄` enters only through the frame `e`,
which identifies `Lie Ginf` with `∏_{v real} 𝔤𝔰𝔭₄(ℝ)`, and the totally real field `F'` enters
only through its real places, which index `e`. The predicate says: `π` is cuspidal automorphic
(`IsCuspidalAutomorphicRepresentation`, with all of that definition's data) and `Mi` has
parallel weight 2 for `e` (`GKModule.IsParallelWeightTwo`). When the carrier data are those of
`GSp₄` over `F'` (`Ginf = GSp₄(F' ⊗ ℝ)`, `Gfin = GSp₄(𝔸_{F'}^∞)`, `Γ = GSp₄(F')`, `e` the
derivative of the inclusion), this is BCGP's notion: `π` is a cuspidal automorphic
representation of `GSp₄(𝔸_{F'})` whose component `π_v` at every real place `v` of `F'` is the
holomorphic limit of discrete series of weight `(2, 2)`.
Catalogue: nt-def-parallel-weight-two-automorphic-representation. -/
def IsParallelWeightTwoAutomorphicRepresentation (F' : Type*) [Field F'] [NumberField F']
    [NumberField.IsTotallyReal F'] [DecidableEq (NumberField.InfinitePlace F')]
    (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi)
    (ρf : Representation ℂ Gfin Vf) (Γ : Subgroup (Ginf × Gfin)) (A : Subgroup Ginf)
    (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
    (hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ) (𝒩 : Set (Subgroup (Ginf × Gfin)))
    (μN : ∀ N : Subgroup (Ginf × Gfin),
      Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
    (hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N))
    (ν : Measure (Ginf × Gfin)) [ν.IsHaarMeasure]
    (e : GroupLieAlgebra 𝓜 Ginf →ₗ[ℝ] {w : NumberField.InfinitePlace F' // w.IsReal} →
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  IsCuspidalAutomorphicRepresentation D Mi ρf Γ A μ hμ 𝒩 μN hμN ν ∧ Mi.IsParallelWeightTwo e

end
