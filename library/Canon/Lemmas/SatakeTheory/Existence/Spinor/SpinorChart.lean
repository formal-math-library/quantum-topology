import Canon.Lemmas.SatakeTheory.Existence.Spinor.InvariantForm
import Canon.Lemmas.SatakeTheory.Existence.Spinor.OuterForm
import Canon.Lemmas.SatakeTheory.Existence.Spinor.VectorGroup

/-!
# Charts with spinors of chains at one point

A chart of the half forms gives a quadratic form on the adjoint sections of a chain off its point.
The chart is one with spinors when the bundles of the chain have frames and products of vectors move
their sections to each other.

## Main definitions

* `SatakeTheory.AdjointForm`: an invariant form on the Lie algebra.
* `SatakeTheory.chartForm`: the quadratic form of a chart.
* `SatakeTheory.IsSpinorChart`

## Main results

* `SatakeTheory.nonempty_adjointForm`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.ChainMoves (Disc)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open SatakeTheory.OneLabel (wholeDisc)

namespace SatakeTheory

/-- A basis of the Lie algebra of a group with the matrix of an invariant form. -/
structure AdjointForm (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] where
  /-- The dimension. -/
  rank : ℕ
  /-- The basis. -/
  basis : Module.Basis (Fin rank) k (adjointComodule k H)
  /-- The matrix of the form. -/
  matrix : Matrix (Fin rank) (Fin rank) k
  isSymm : matrix.IsSymm
  isUnit_det : IsUnit matrix.det
  invariant : (Matrix.of (FDComod.coeff (adjointComodule k H) basis)).transpose *
      matrix.map (algebraMap k H) * Matrix.of (FDComod.coeff (adjointComodule k H) basis) =
    matrix.map (algebraMap k H)

/-- Connected reductive groups have one. -/
theorem nonempty_adjointForm {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) : Nonempty (AdjointForm k H) :=
  let b := Module.finBasis k (adjointComodule k H)
  (exists_invariantForm hH b).elim fun β h => ⟨⟨_, b, β, h.1, h.2.1, h.2.2⟩⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (A : ChainPoint.{u, w} X (hopfGroup k H))

/-- The quadratic form of a chart on the sections off the points. -/
abbrev chartForm (hA : (colour A.operation).isHecke = true) (i : 𝒜.Chart) :
    QuadraticForm A.algebra (OuterSections A hA) :=
  outerForm 𝒜 A hA i F.basis F.invariant

variable {A} in
/-- The sections of a bundle around the points, as ones off the points. -/
def outerRange (hA : (colour A.operation).isHecke = true) (n : ChainNode A.operation) :
    Submodule A.algebra (OuterSections A hA) :=
  LinearMap.range (nodeRestrict (A := A) (n := n.around Set.univ) (le_topNode hA n ∅))

/-- The chart is one around the point of a chain whose bundles have frames, and products of vectors
move the sections of the bundles to each other. -/
structure IsSpinorChart (i : 𝒜.Chart) : Prop where
  subsingleton : Subsingleton (Label A.operation)
  isHecke : (colour A.operation).isHecke = true
  mem : 𝒜.mem i (wholeDisc A)
  exists_frame (n : ChainNode A.operation) :
    ∃ s : Disc A (n.around Set.univ) ⟶ (A.torsor (n.around Set.univ)).tot,
      s ≫ (A.torsor (n.around Set.univ)).proj = 𝟙 _
  exists_spinor (n n' : ChainNode A.operation) : ∃ c ∈ vectorGroup (chartForm 𝒜 F A isHecke i),
    ∃ ρ ν ε, IsSpinor (chartForm 𝒜 F A isHecke i) ρ ν ε c ∧
      (outerRange isHecke n).map (ρ : _ →ₗ[A.algebra] _) = outerRange isHecke n'

end SatakeTheory
