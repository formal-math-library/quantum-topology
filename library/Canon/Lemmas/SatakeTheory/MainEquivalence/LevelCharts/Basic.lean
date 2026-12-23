import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationConnection

/-!
# Level charts

The bundle of a comatrix on a family of torsors over a curve with two charts restricts to the
`N`-fold zeros of the coordinate.  A level frame is a basis of this restriction over the polynomials
in the coordinate modulo its `N`-th power.  A family with a level frame and functions `x` is a level
chart if derivations along maps out of it are the pairs of a change of the frame and a change of
`x`.

## Main definitions

* `SatakeTheory.MainEquivalence.IsLevelFrame`: frames on the `N`-fold zeros of the coordinate.
* `SatakeTheory.MainEquivalence.IsLevelChart`: families which are etale over the level frames and an
  affine space.
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n ℓ N r : ℕ} {c : Fin n → Fin n → H}

/-- **Level frames**: bases of the bundle on the `N`-fold zeros of the coordinate over the
polynomials in the coordinate modulo its `N`-th power. -/
def IsLevelFrame (T : TwoChartTorsor H C R)
    (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})) : Prop :=
  ∃ b : Module.Basis (Fin N × Fin ℓ) R (EvalModule T.P₀ c (Ideal.span {C.t ^ N})),
    ∀ i, b i = ((1 : R) ⊗ₜ[k] C.t ^ (i.1 : ℕ)) • φ i.2

/-- **Level charts**: the derivations along the maps out of the family are the pairs of a change of
the level frame `φ` and a change of the functions `x`. -/
structure IsLevelChart (T : TwoChartTorsor H C R)
    (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})) (x : Fin r → R) : Prop where
  /-- The frame is one. -/
  isLevelFrame : IsLevelFrame T φ
  /-- The derivations along maps out of the family. -/
  bijective {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S}
    (h : TwoChartTorsor.Hom f T T') : Function.Bijective fun D : FamilyDerivation h ↦
      ((fun j ↦ D.eval₀ (φ j) : Fin ℓ → EvalModule T'.P₀ c (Ideal.span {C.t ^ N})),
        fun i ↦ D.base (x i))

end SatakeTheory.MainEquivalence
