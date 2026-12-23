import Canon.Lemmas.Soergel.Yified.Lefschetz.Defs

/-!
# The cone of a crossing change in terms of the resolution

For a word `w` and the transposition `s` of two strands `lo`, `hi`, the cone of the change of a
crossing in front of `w` is two copies of the complex of `w`, with the differential of the labels
read through `s`, joined by the multiplications by `x lo - x hi` and by `y (lab lo) - y (lab hi)`.

## Main definitions

* `Soergel.resolutionDifferential`, `Soergel.resolutionClass`, `Soergel.resolutionPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k] {κ ι : Type} [Fintype κ] [DecidableEq κ]
  {V : Type} [AddCommGroup V] [Module k V] (x η : κ → Module.End k V) (lo hi : κ)

/-- The differential `(a, b) ↦ (D' a + δ b, X a - D' b)`, with `δ = y (lab lo) - y (lab hi)`,
`X = x lo - x hi` and `D' = d + ∑ i, y (lab (s i)) η i`. -/
def resolutionDifferential (lab : κ → ι) (d : Module.End k V) :
    Module.End k ((MvPolynomial ι k ⊗[k] V) × (MvPolynomial ι k ⊗[k] V)) :=
  let D := extensionDifferential (lab ∘ Equiv.swap lo hi) d η
  let δ := coeffMulX V (lab lo) - coeffMulX V (lab hi)
  LinearMap.prod (D ∘ₗ LinearMap.fst k _ _ + δ ∘ₗ LinearMap.snd k _ _)
    (scalarEnd ι (x lo - x hi) ∘ₗ LinearMap.fst k _ _ - D ∘ₗ LinearMap.snd k _ _)

/-- The coefficient of `η (s i)` in the off-diagonal part of the tautological operator. -/
def crossCoeff (A : κ → κ → k) (i : κ) : k :=
  (A hi i - A i hi) - (A lo i - A i lo) +
    (Pi.single hi 1 : κ → k) i - (Pi.single lo 1 : κ → k) i

/-- The operator `(a, b) ↦ (F a + L b, F b)`, with `F` that of the datum read through the
transposition and `L = ∑ i, crossCoeff A i η (s i)`. -/
def resolutionClass [Fintype ι] (u : Module.End k V) (G : ι → κ → k) (A : κ → κ → k) :
    Module.End k ((MvPolynomial ι k ⊗[k] V) × (MvPolynomial ι k ⊗[k] V)) :=
  let F := classOperator x η u G fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)
  LinearMap.prod
    (F ∘ₗ LinearMap.fst k _ _ +
      scalarEnd ι (∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i)) ∘ₗ LinearMap.snd k _ _)
    (F ∘ₗ LinearMap.snd k _ _)

/-- The tridegrees: the first copy is shifted by `(1, 0, -1)`, the second by `(-1, 0, 0)`. -/
def resolutionPiece (P : ℤ → ℤ → ℤ → Submodule k V) (a j b : ℤ) :
    Submodule k ((MvPolynomial ι k ⊗[k] V) × (MvPolynomial ι k ⊗[k] V)) :=
  (extensionPiece (fun a b => P a j b) (a - 1) (b + 1)).prod
    (extensionPiece (fun a b => P a j b) (a + 1) b)

end Soergel
