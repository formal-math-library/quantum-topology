import Mathlib.LinearAlgebra.RootSystem.Base

noncomputable section

namespace RootPairing
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- `S ⊆ Φ` is a positive system (a polarization): the positive roots of some base.
See more: glc-ii-kac-moody-fle, footnote 11 (p. 22).
Catalogue: rt-def-choice-positive-roots. -/
def IsPositiveSystem [CharZero R] (S : Set ι) : Prop := ∃ b : P.Base, S = {i | b.IsPos i}

/-- A polarization of `P`: a choice of positive roots. (Mathlib's `RootPairing.Polarization` is
the unrelated map `M → N` of the canonical bilinear form.)
See more: glc-ii-kac-moody-fle, footnote 11 (p. 22).
Catalogue: rt-def-choice-positive-roots. -/
def PositiveSystem [CharZero R] : Type _ := {S : Set ι // P.IsPositiveSystem S}

/-- `h ∈ N` is regular: `⟨α, h⟩ ≠ 0` for every root `α`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
def IsRegularCoweight (h : N) : Prop := ∀ i, P.toLinearMap (P.root i) h ≠ 0

/-- The positive system `{α | ⟨α, h⟩ > 0}` cut out by `h ∈ N`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
def positiveSystemOf [LT R] (h : N) : Set ι := {i | 0 < P.toLinearMap (P.root i) h}

/-- The dominant chamber `{λ ∈ N | ⟨α, λ⟩ ≥ 0 for α ∈ S}` of a set `S` of positive roots.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.
Catalogue: rt-def-dominant-chamber. -/
def dominantChamber [LE R] (S : Set ι) : Set N := {l | ∀ i ∈ S, 0 ≤ P.toLinearMap (P.root i) l}

namespace Base
variable {P} [CharZero R] (b : P.Base)

/-- The dominant chamber `ᴳD^∨ = X_•(T)^+` of the base `b`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered (p. 70).
Catalogue: rt-def-dominant-chamber. -/
def dominantChamber [LE R] : Set N := P.dominantChamber {i | b.IsPos i}

/-- `λ ∈ M` is anti-dominant: `⟨λ, α^∨⟩ ∉ ℤ_{>0}` for every positive root `α`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.
Catalogue: rt-def-anti-dominant-weight. -/
def IsAntidominant (l : M) : Prop :=
  ∀ i, b.IsPos i → ∀ n : ℕ, P.toLinearMap l (P.coroot i) ≠ ((n + 1 : ℕ) : R)

/-- The dominance order on `N`: `μ` lies below `λ` iff `λ - μ` is a sum of positive coroots.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 71, prose.
Catalogue: rt-def-dominance-order. -/
def DominanceLE (m l : N) : Prop := l - m ∈ AddSubmonoid.closure (P.coroot '' {i | b.IsPos i})

end Base
end RootPairing
