/-
The big cell of a classical group, with its own root datum.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FrameDecomposition
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame
import Canon.Lemmas.StatementNotions.GenusOne.TriangularPoints

/-!
# The cell datum of a classical group

Lemmas only.  A root decomposition of the Lie algebra of a reductive group gives its big cell.  The
classical group of a reductive datum has one for the root datum and the torus of its weights.

## Main definition

* `HopfAlgebra.RootDecomposition.cellDatum`: the cell datum.

## Main result

* `StatementNotions.GenusOne.exists_classicalRootDecomposition`: the root decomposition of a classical
  group.
-/

noncomputable section

open HopfAlgebra RootPairing

universe u

/-- The cell datum of a root decomposition and a base. -/
def HopfAlgebra.RootDecomposition.cellDatum {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type u} [Finite ι] [AddCommGroup Y]
    {R : RootDatum ι X Y} [R.IsReduced] (F : RootDecomposition φ R) (b : R.Base) :
    CellDatum k H ι X Y :=
  letI := Fintype.ofFinite ι
  letI := Classical.decPred b.IsPos
  { P := R
    torus := φ
    root := F.rootCurve
    lneg := (Finset.univ.filter fun i ↦ ¬ b.IsPos i).toList
    lpos := (Finset.univ.filter b.IsPos).toList
    isRootHom := F.isRootHom_rootCurve
    relation := F.rootCurve_relation
    lneg_nodup := Finset.nodup_toList _
    lpos_nodup := Finset.nodup_toList _
    mem_lneg_iff := fun i ↦ by simp
    cell := F.isDenseBasicOpenImmersion_bigCellMap b _ _ (Finset.nodup_toList _)
      (Finset.nodup_toList _) (fun i ↦ by simp) fun i ↦ by simp }


namespace StatementNotions.GenusOne

/-- The positive roots of the cell datum are those of the base. -/
theorem mem_lpos_cellDatum {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type u} [Finite ι]
    [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced] (F : RootDecomposition φ R) (b : R.Base)
    {i : ι} :
    i ∈ (F.cellDatum b).lpos ↔ b.IsPos i := by
  simp [RootDecomposition.cellDatum]

open QuantumGroup ChainFactorization ShortProofs.GoodLocus

/-- **Classical groups** have root decompositions for the torus of the weights. -/
theorem exists_classicalRootDecomposition {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) :
    ∃ φ₀, IsWeightTorus G φ₀ ∧
      Nonempty (RootDecomposition φ₀ (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G)) := by
  obtain ⟨φ₀, hφ₀, ⟨T⟩⟩ := CommutingPairs.exists_triangularFrame G
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  exact ⟨φ₀, hφ₀, T.nonempty_rootDecomposition⟩

end StatementNotions.GenusOne
