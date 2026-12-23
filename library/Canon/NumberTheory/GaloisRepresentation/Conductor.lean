import Canon.NumberTheory.GaloisRepresentation.Unramified
import Canon.NumberTheory.LocalField.Inertia
import Canon.NumberTheory.LocalField.RamificationFiltration
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.JordanHolder
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A *mod `ℓ` representation* of `G_ℚ` of dimension `d`: a continuous homomorphism
`G_ℚ → GL_d(k)`, `k` a finite field (of characteristic `ℓ = ringChar k`) whose topology is
required to be discrete (`[DiscreteTopology k]`). Its image is finite.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered (list of three types of representation of G_Q).
Catalogue: nt-def-mod-galois-representation. -/
abbrev ModGaloisRepresentation (k : Type*) [Field k] [Finite k] [TopologicalSpace k]
    [DiscreteTopology k] (d : ℕ) : Type _ :=
  GaloisRepresentation k d

/-- An *Artin representation* of `G_ℚ` of dimension `d`: a continuous homomorphism
`G_ℚ → GL_d(ℂ)`, `ℂ` with its usual topology (the image is then finite).
See more: darmon-diamond-taylor-flt, §2.1, unnumbered (list of three types of representation of G_Q).
Catalogue: nt-def-artin-representation. -/
abbrev ArtinRepresentation (d : ℕ) : Type :=
  GaloisRepresentation ℂ d

namespace GaloisRepresentation

variable {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}

/-- The underlying module `kⁿ` of `ρ : G_ℚ → GL_n(k)` as a `k`-linear representation of `G_ℚ`:
`σ` acts on column vectors by `v ↦ ρ(σ) v`.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered (top of page 53).
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
def toRepresentation (ρ : GaloisRepresentation k n) :
    Representation k Gal(AlgebraicClosure ℚ/ℚ) (Fin n → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] _).toRingEquiv.toMonoidHom.comp
    ((Units.coeHom _).comp ρ.toMonoidHom)

/-- The `H`-invariants `ρ^H = {v ∈ kⁿ | ρ(h) v = v for all h ∈ H}` of `ρ`, for a subgroup `H`.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered (top of page 53).
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
def invariants (ρ : GaloisRepresentation k n) (H : Subgroup Gal(AlgebraicClosure ℚ/ℚ)) :
    Submodule k (Fin n → k) :=
  Representation.invariants (ρ.toRepresentation.comp H.subtype)

/-- The `H`-coinvariants `ρ_H = kⁿ / ⟨ρ(h) v - v | h ∈ H, v ∈ kⁿ⟩` of `ρ`, for a subgroup `H`.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered (top of page 53).
Catalogue: nt-def-invariants-and-coinvariants-of-a-group-representation. -/
abbrev coinvariants (ρ : GaloisRepresentation k n) (H : Subgroup Gal(AlgebraicClosure ℚ/ℚ)) :
    Type _ :=
  Representation.Coinvariants (ρ.toRepresentation.comp H.subtype)

end GaloisRepresentation

namespace GaloisRepresentation

variable {K : Type*} [Field K] [TopologicalSpace K] {d : ℕ}

/-- `ρ̄` is *a residual representation* of `ρ : G_ℚ → GL_d(K)` with respect to the valuation ring
`O` of `K` (for `K/ℚ_ℓ` finite, its ring of integers, with maximal ideal `λ` and residue field
`k = O/λ`): for some `g ∈ GL_d(K)` every entry of `g ρ(σ) g⁻¹` lies in `O` and reduces mod `λ` to
the corresponding entry of `ρ̄(σ)`, `k` with a discrete topology. It depends on the chosen
conjugate, hence a relation.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered paragraph.
Catalogue: nt-def-residual-mod-representation. -/
def IsResidualRepresentation (O : ValuationSubring K) [Finite (IsLocalRing.ResidueField O)]
    [TopologicalSpace (IsLocalRing.ResidueField O)] [DiscreteTopology (IsLocalRing.ResidueField O)]
    (ρ : GaloisRepresentation K d)
    (ρbar : ModGaloisRepresentation (IsLocalRing.ResidueField O) d) : Prop :=
  ∃ g : GL (Fin d) K, ∀ σ i j, ∃ x : O,
    (x : K) = ((g * ρ σ * g⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) i j ∧
      IsLocalRing.residue O x = (ρbar σ : Matrix (Fin d) (Fin d) _) i j

end GaloisRepresentation

namespace Representation

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- `σ` is *a semisimplification* of `ρ`: `σ` is semisimple (as a `k[G]`-module) and has the same
Jordan–Hölder factors as `ρ`, i.e. composition series `0 = V₀ ⋖ ⋯ ⋖ V_r = V` of `ρ` and
`0 = W₀ ⋖ ⋯ ⋖ W_r = W` of `σ` whose factors agree up to a permutation. For `ρ̄` residual it is
`ρ̄^ss`, unique up to isomorphism.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered paragraph.
Catalogue: nt-def-semisimplification-of-a-representation. -/
def IsJordanHolderSemisimplification (ρ : Representation k G V) (σ : Representation k G W) :
    Prop :=
  IsSemisimpleModule (MonoidAlgebra k G) σ.asModule ∧
    ∃ (s : CompositionSeries (Submodule (MonoidAlgebra k G) ρ.asModule))
      (t : CompositionSeries (Submodule (MonoidAlgebra k G) σ.asModule))
      (e : Fin s.length ≃ Fin t.length),
      s.head = ⊥ ∧ s.last = ⊤ ∧ t.head = ⊥ ∧ t.last = ⊤ ∧ ∀ i, Nonempty
        ((s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[MonoidAlgebra k G]
          (t (e i).succ ⧸ (t (e i).castSucc).comap (t (e i).succ).subtype))

/-- The conductor exponent `∫_{-1}^∞ codim ρ^{F(u)} du ∈ [0, ∞]` of `ρ` along a filtration
`u ↦ F(u)` of `G` (a lower Lebesgue integral: `∞` when it diverges). With `F` the upper-numbering
inertia filtration `I_p^u` it is the local conductor `m_p(ρ)`.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered.
Catalogue: nt-def-artin-conductor-2. -/
def conductorExponent (ρ : Representation k G V) (F : ℝ → Subgroup G) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (-1 : ℝ), (Module.finrank k (V ⧸ invariants (ρ.comp (F u).subtype)) : ℝ≥0∞)

end Representation

namespace GaloisRepresentation

variable {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}

/-- The *conductor of `ρ` at `p`*, `m_p(ρ) = ∫_{-1}^∞ codim ρ^{I_p^u} du`, where `I_p^u ⊂ G_ℚ`
is the transport along the place `ι : ℚ̄ → ℚ̄_p` of the upper-numbering ramification group
`G_{ℚ_p}^u` (so `I_p^u = I_p` for `-1 < u ≤ 0`, and `m_p = codim ρ^{I_p} + ∫_0^∞`).
See more: darmon-diamond-taylor-flt, §2.1, unnumbered.
Catalogue: nt-def-artin-conductor-2. -/
def localConductor (ρ : GaloisRepresentation k n) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) : ℝ≥0∞ :=
  ρ.toRepresentation.conductorExponent fun u =>
    Rat.galoisTransport ι (InfiniteGalois.upperRamificationGroup ℤ_[p] ℚ_[p] (PadicAlgCl p) u)

/-- The *conductor* `N(ρ) = ∏_{p ∉ S} p^{m_p(ρ)}` over the primes outside `S`: `S = ∅` for an
Artin representation, `S = {ℓ}` for an `ℓ`-adic or mod `ℓ` one. `m_p` is taken at the worst
place above `p` (all agree), and a factor with `m_p = ∞` is `∞`.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered.
Catalogue: nt-def-artin-conductor. -/
def conductor (ρ : GaloisRepresentation k n) (S : Set ℕ) : ℝ≥0∞ :=
  ∏ᶠ (p : ℕ) (hp : p.Prime ∧ p ∉ S),
    haveI : Fact p.Prime := ⟨hp.1⟩
    letI m := ⨆ ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p, ρ.localConductor p ι
    if m = ⊤ then ⊤ else (p : ℝ≥0∞) ^ m.toReal

end GaloisRepresentation

end
