import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection
import Canon.MainEquivalence.RationalPoint
import Canon.MainEquivalence.SliceDatum

/-!
# Deformations of a bundle with connection under a Levi subgroup

Let `M` be the centraliser of a cocharacter `l` of a reductive group `G`. A bundle with connection
under `M` gives one under `G`, and regular forms of weights `1` and `-1` with values in its adjoint
bundle deform the connection.

## Main definitions

* `MainEquivalence.SliceBundle`: a bundle under `M` and three connections on the induced bundle.
-/

noncomputable section

open ClassicalLanglands.BunG HopfAlgebra LanglandsSpectral SatakeTheory.Parabolic TensorProduct
  TrivSqZeroExt
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection RationalPoint)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {C : TwoChartCurve k} {F : Type u} [Field F]
  [Algebra k F]

/-- A torsor on a curve under the centraliser of a cocharacter `l`, and three connections on the
induced torsor. At a rational point of the first torsor they are an irreducible connection under the
centraliser and its deformations of weights `1` and `-1`. -/
structure SliceBundle (E : C.CoordinateFields) (ψ : k ⊗[k] C.A →ₐ[k] F) (D : Derivation k F F)
    (V : WeightRep P.torus n) (l : Λ →+ ℤ) where
  /-- The torsor under the centraliser. -/
  levi : TwoChartTorsor (H ⧸ fixedIdeal (innerAction P.torus) l) C k
  /-- The induced torsor. -/
  torsor : TwoChartTorsor H C k
  /-- The first torsor is a reduction of the second one. -/
  reduction : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction P.torus) l)) torsor levi
  /-- The connections, by their weights. -/
  conn : SignType → FamilyConnection E torsor
  /-- A rational point. -/
  point : levi.RationalPoint ψ
  /-- The connections at the rational point. -/
  elem : SignType → Points k H (DualNumber F)
  isConnectionAt : ∀ i, IsConnectionAt torsor.P.isAlgebraCoaction (conn i).conn D
    (point.eval.comp reduction.hom.toAlgHom) (elem i)
  isSliceDatum : IsSliceDatum V D l (elem 0)
    ((V.mat (elem 1)).map snd - (V.mat (elem 0)).map snd)
    ((V.mat (elem (-1))).map snd - (V.mat (elem 0)).map snd)

end MainEquivalence

end
