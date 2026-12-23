/-
The complex of foam state spaces of a drawn link diagram.
-/
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.LinkPoly.FoamEvaluation.Membrane
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The complex of a link diagram

The chains of a drawn coloured diagram in homological degree `i` are the state spaces of its
resolutions of that degree, moved up by their powers of `q`.  The differential changes the choice
at one crossing by one step, by the membrane foam in the square of the crossing, with the sign of
the parity of the choices at the earlier crossings.

## Main definitions

* `GlFoam.DrawnDiagram.Chain`, `GlFoam.DrawnDiagram.chainPart`: the chains and their grading.
* `GlFoam.DrawnDiagram.differential`: the differential.
* `GlFoam.IsGradedComplex`: maps form a complex of graded modules: they raise the height by one,
  compose to zero in succession and keep the degrees, the modules being the sums of their pieces.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- Modules `C i`, maps `d i i'` and submodules `P i j`, the pieces of degree `j`, form a cochain
complex of graded modules: two successive maps from `i` to `i + 1` to `i + 2` compose to zero, the
maps have degree zero for the grading `j`, each `C i` is the direct sum of its pieces, and a map
`d i i'` with `i' ≠ i + 1` is zero.

See more: bar-natan-khovanov-2002 p.4
See more: loday-vallette-algebraic-operads p.36
Convention: the differential raises the height by one and has degree 0 for the second grading; modules over commutative rings replace vector spaces, and the pieces are submodules over a ring below that of the maps, as for modules over a graded algebra. -/
def IsGradedComplex {R k : Type*} [CommRing R] [CommRing k] [Algebra k R] {C : ℤ → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module k (C i)]
    [∀ i, IsScalarTower k R (C i)] (d : ∀ i i', C i →ₗ[R] C i')
    (P : ∀ i, ℤ → Submodule k (C i)) : Prop :=
  (∀ i, (d (i + 1) (i + 1 + 1)).comp (d i (i + 1)) = 0) ∧
    (∀ i j, (P i j).map ((d i (i + 1)).restrictScalars k) ≤ P (i + 1) j) ∧
    (∀ i, DirectSum.IsInternal (P i)) ∧ ∀ i i', i' ≠ i + 1 → d i i' = 0

namespace DrawnDiagram

variable (D : DrawnDiagram)

open Classical in
/-- The choice `r'` is one step after `r` at the crossing `c`: it agrees with `r` elsewhere and at
`c` it is one less at a positive and one more at a negative crossing. -/
def IsStepAt (c : Fin D.numCrossings) (r r' : D.State) : Prop :=
  (∀ d, d ≠ c → r' d = r d) ∧
    if D.IsPositive c then (r c : ℕ) = r' c + 1 else (r' c : ℕ) = r c + 1

open Classical in
/-- The elementary foam of a step at a crossing: the membrane of thickness one in the square of
the crossing, with walls over the two resolutions. -/
noncomputable def stepFoam {c : Fin D.numCrossings} {r r' : D.State} (h : D.IsStepAt c r r') :
    FoamBetween (D.resolution r) (D.resolution r') :=
  if hp : D.IsPositive c then
    FoamBetween.membrane (D.isSquareStep_resolution_symm (fun d hd => (h.1 d hd).symm)
      ((if_pos hp).mp h.2))
  else FoamBetween.membrane (D.isSquareStep_resolution h.1 ((if_neg hp).mp h.2))

/-- The sign of a step at the crossing `c` from the choice `r`: the parity of the choices at the
crossings before `c`. -/
noncomputable def stepSign (c : Fin D.numCrossings) (r : D.State) : ℤ :=
  (((∑ d ∈ Finset.univ.filter (· < c), ((r d : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ)

variable (N : ℕ) (k : Type) [CommRing k]

open Classical in
/-- The part of the differential between two resolutions. -/
noncomputable def transition (r r' : D.State) :
    StateSpace N k (D.resolution r) →ₗ[SymPoly N k] StateSpace N k (D.resolution r') :=
  ∑ c, if h : D.IsStepAt c r r' then
    D.stepSign c r • StateSpace.foamMap N k (D.stepFoam h) else 0

/-- The chains of a diagram in homological degree `i`, as a module over symmetric polynomials:
the direct sum of the state spaces of the resolutions of that degree.  A shift `M{q ^ n}` is the
same module with the degrees moved up by `n` (RW p. 39), so the powers of `q` of the resolutions
change the grading only: the graded module of the sources is `Chain` with the pieces `chainPart`.

See more: mww-invariants-4-manifolds p.11
See more: robert-wagner-closed-formula-evaluation p.40
See more: robert-wagner-closed-formula-evaluation p.69
See more: robert-wagner-closed-formula-evaluation p.39
Convention: equivariant gl_N universal-construction state spaces over symmetric polynomials; a crossing of colours a, b has min(a, b)+1 resolutions, for colour 1 the thick one in degree -1 if positive, 1 if negative; the module M under M{q^n}, shifts carried by `chainPart` (degree k of M{q^n}: k-n of M). -/
abbrev Chain (i : ℤ) : Type :=
  ∀ r : {r : D.State // D.stateDegree r = i}, StateSpace N k (D.resolution r.1)

/-- The chains of degree `j` in homological degree `i`: at each resolution the degree in the
state space is `j` less the power of `q` of the resolution.

See more: mww-invariants-4-manifolds p.11
See more: robert-wagner-closed-formula-evaluation p.39
See more: robert-wagner-closed-formula-evaluation p.40
Convention: degree `d` at a state with the factor `q ^ s` gives `d + s`; normalised as Khovanov–Rozansky's, (N-1)w away from MWW's: colour 1 has `q ^ N` thick, `q ^ (N - 1)` oriented at a positive crossing, inverse powers at a negative one; other colours as in `colouredMOYInvariant`. -/
noncomputable def chainPart (i j : ℤ) : Submodule k (D.Chain N k i) :=
  Submodule.pi Set.univ fun r =>
    StateSpace.part N k (D.resolution r.1) (j - D.stateShift N r.1)

/-- The differential from homological degree `i` to `i'`, which is zero unless `i' = i + 1`: the
signed sum of the maps of the elementary foams of all steps at the crossings.  Such a foam is the
`FoamBetween.membrane` in the square of the crossing between walls, a zip or an unzip.

See more: mww-invariants-4-manifolds p.11
See more: robert-wagner-closed-formula-evaluation p.40
See more: robert-wagner-closed-formula-evaluation p.69
Convention: degrees rise: thick to oriented at a positive crossing, oriented to thick at a negative one; signs as in the tensor product of the crossing complexes in their order, parities of earlier degrees; for other colours a step changes one choice by one, by a membrane of thickness one. -/
noncomputable def differential (i i' : ℤ) : D.Chain N k i →ₗ[SymPoly N k] D.Chain N k i' :=
  LinearMap.pi fun r' => ∑ r : {r : D.State // D.stateDegree r = _},
    (D.transition N k r.1 r'.1).comp (LinearMap.proj r)

/-- The chains in one homological degree form a group, named for use in statements. -/
noncomputable instance chainAddCommGroup (i : ℤ) : AddCommGroup (D.Chain N k i) := inferInstance

/-- The chains in one homological degree form a module over symmetric polynomials. -/
noncomputable instance chainModule (i : ℤ) : Module (SymPoly N k) (D.Chain N k i) := inferInstance

/-- The chains in one homological degree form a module over the coefficients. -/
noncomputable instance chainBaseModule (i : ℤ) : Module k (D.Chain N k i) := inferInstance

instance chainScalarTower (i : ℤ) : IsScalarTower k (SymPoly N k) (D.Chain N k i) := inferInstance

end DrawnDiagram

end GlFoam
