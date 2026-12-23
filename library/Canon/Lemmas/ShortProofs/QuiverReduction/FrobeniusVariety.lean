/-
The projective spectrum of the semi-invariants of the centre.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralSheaf
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusSections
import Canon.QuantumGroup.QuantumQuiver.Stability

/-!
# The variety of the centre

The semi-invariants of the fibre in `FramedCoordinateRing`, the centre of `D_q(Mat(Q, d))°`, form a
graded algebra.  Its `Proj` is the open part of the multiplicative quiver variety over which the
matrices of the loops are invertible.

## Main definitions

* `QuantumGroup.frobeniusVariety Q d g θ`: this scheme.
* `QuantumGroup.frobeniusStableLocus Q d g θ`: its stable locus.
* `QuantumGroup.IsFrobeniusReductionSheaf hℓ hℓ1 hq ξ θ A ι`: the sheaf of reduced algebras on it.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace QuantumGroup

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ}

variable (Q d) in
/-- The grading of the algebra of semi-invariants of the fibre over `g` in the centre. -/
abbrev frobeniusGrading (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) :
    ℕ → Submodule ℂ ((FramedCoordinateRing.action Q d).semiInvariantAlgebra
      (FramedCoordinateRing.fibreIdeal ℂ Q d g) θ) :=
  (FramedCoordinateRing.action Q d).semiInvariantGrading
    (FramedCoordinateRing.fibreIdeal ℂ Q d g) θ

variable (Q d) in
/-- The projective spectrum of the semi-invariants of the fibre over `g` in the centre. -/
abbrev frobeniusVariety (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) : Scheme :=
  Proj (frobeniusGrading Q d g θ)

variable (Q d) in
/-- The union of the basic open sets of the semi-invariants that vanish at every point of the fibre
that is not stable. -/
def frobeniusStableLocus [Fintype Q.I₀] (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) :
    (frobeniusVariety Q d g θ).Opens :=
  ⨆ (m : ℕ) (f : (FramedCoordinateRing.action Q d).semiInvariants
      (FramedCoordinateRing.fibreIdeal ℂ Q d g) θ m)
    (_ : 0 < m) (_ : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedCoordinateRing.fibreIdeal ℂ Q d g, x z = 0) → x f.1 ≠ 0 →
        FramedCoordinateRing.IsStablePoint θ x),
    basicLocus f

/-- The sheaf of reduced algebras on the spectrum of the centre. -/
abbrev IsFrobeniusReductionSheaf (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) (θ : Q.I₀ → ℤ)
    (A : TopCat.Sheaf RingCat (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
    (ι : (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A) : Prop :=
  IsCentralReductionSheaf hℓ hℓ1 hq ξ (FramedCoordinateRing.action Q d) (reductionFibre ℓ ξ) θ
    (frobeniusEmbedding_comm hℓ hℓ1 hq) A ι

end QuantumGroup

end
