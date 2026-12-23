/-
Connections on families of torsors on two charts.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Model
import Canon.Lemmas.MainEquivalence.Connected.Vertical

/-!
# Connections on families of torsors

A connection along the curve on a family of torsors on a two-chart curve is a pair of connections
over the charts with one restriction to the overlap. The connections on the members of the family
are the solutions of linear equations whose coefficients are functions of the parameters.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection`: a connection on a family.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.IsHorizontal`: maps of families with connection.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.IsCombination`: the connection of a
  solution.
-/

noncomputable section

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (E : C.CoordinateFields)

/-- A connection on a family of torsors: connections over both charts with one restriction to the
overlap. -/
structure FamilyConnection (T : TwoChartTorsor H C R) where
  /-- The connection over the first chart. -/
  conn₀ : Derivation k T.P₀.A T.P₀.A
  /-- The connection over the second chart. -/
  conn₁ : Derivation k T.P₁.A T.P₁.A
  /-- The connection over the overlap. -/
  conn : Derivation k T.P.A T.P.A
  isConnection₀ : T.P₀.IsConnectionOver (baseDerivation R E.D₀) conn₀
  isConnection₁ : T.P₁.IsConnectionOver (baseDerivation R E.D₁) conn₁
  isConnection : T.P.IsConnectionOver (baseDerivation R E.D) conn
  isRestriction₀ : T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (E.g : C.A)) conn₀ conn
  isRestriction₁ : T.ι₁.IsRestriction 1 conn₁ conn

variable {E} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {f : R →ₐ[k] R'}

/-- A map of families carries one connection to the other. -/
structure Hom.IsHorizontal (h : Hom f T T') (c : FamilyConnection E T) (c' : FamilyConnection E T') :
    Prop where
  isRestriction₀ : h.hom₀.IsRestriction 1 c.conn₀ c'.conn₀
  isRestriction₁ : h.hom₁.IsRestriction 1 c.conn₁ c'.conn₁

variable [Algebra.FiniteType k H] {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)} {a p : ℕ}
  {φ : (Fin a → R) →ₗ[R] T.P.rows (adjointCoeff e)}
  (A : AdjustedConnections E T (FDComod.coact_basis (adjointComodule k H) e) φ)
  (w : Basis (Fin p) R (LinearMap.ker ((T.scaledCech (adjointCoeff e) E.g).coprod φ)))

/-- The connection `c` is the adjusted one, changed by the combination `x` of the basis `w`. -/
structure AdjustedConnections.IsCombination (h : Hom f T T') (x : Fin p → R')
    (c : FamilyConnection E T') : Prop where
  apply₀ : ∀ b, c.conn₀ (h.map₀ b) = h.map₀ (A.conn₀ b) +
    ∑ j, algebraMap (R' ⊗[k] C.A₀) T'.P₀ (x j ⊗ₜ 1) *
      h.map₀ (T.P₀.rowDerivation (FDComod.coact_basis (adjointComodule k H) e) (w j).1.1.1 b)
  apply₁ : ∀ b, c.conn₁ (h.map₁ b) = h.map₁ (A.conn₁ b) +
    ∑ j, algebraMap (R' ⊗[k] C.A₁) T'.P₁ (x j ⊗ₜ 1) *
      h.map₁ (T.P₁.rowDerivation (FDComod.coact_basis (adjointComodule k H) e) (w j).1.1.2 b)

end ClassicalLanglands.BunG.TwoChartTorsor
