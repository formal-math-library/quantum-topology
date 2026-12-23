/-
The part of a Seifert fibred manifold over a disc with finitely many of its fibres left out.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeClasses
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures

/-!
# The disc part

A chart `J` of the space of fibres has the centres of the tubes at `0, …, n - 1`.  Over the chart
less these points a section carries the lassos of the plane to the loops of the cones and one
fibre, with one direction for the whole chart, gives the fibre class.  On the torus of a small
tube round a centre the fibre and the meridian are conjugates, with one sign, of that fibre and
of the relator of the cone.

## Main definitions

* `NormalSurfaces.SeifertClass.discSpace`: the space over the chart less the centres.
* `NormalSurfaces.SeifertClass.coneLoop`: the loop of a cone.
* `NormalSurfaces.SeifertClass.DiscPart`: the data.

This file contains auxiliary definitions only.
-/

open Set Manifold3 FundamentalGroup
open scoped Manifold

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {n : ℕ}

/-- The space over the chart less the points `0, …, n - 1`. -/
abbrev discSpace (S : SeifertFibration M) (J : ℂ → Quotient S.fibres) (n : ℕ) : Set M :=
  S.fibreMk ⁻¹' (J '' Canon.AxisPunctures.complement n)

/-- The loop of a cone: the image of a lasso. -/
def coneLoop {S : SeifertFibration M} {J : ℂ → Quotient S.fibres}
    (L : C(Canon.AxisPunctures.complement n, ↥(discSpace S J n))) (k : Fin n) :
    FundamentalGroup ↥(discSpace S J n) (L (Canon.AxisPunctures.base n)) :=
  FundamentalGroup.map L _ (Canon.AxisPunctures.lasso n k)

/-- The data of the part over a disc. -/
structure DiscPart (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M)
    (J : ℂ → Quotient S.fibres) (s : Quotient S.fibres → M) (α : Fin n → ℕ) (β : Fin n → ℤ) where
  /-- The section over the chart less the centres. -/
  sectionMap : C(Canon.AxisPunctures.complement n, ↥(discSpace S J n))
  coe_sectionMap : ∀ z, (sectionMap z : M) = s (J z)
  /-- The fibre through the base point, with one direction. -/
  fibreMap : C(Circle, ↥(discSpace S J n))
  fibreMap_one : fibreMap 1 = sectionMap (Canon.AxisPunctures.base n)
  injective_fibreMap : Function.Injective fibreMap
  fibreMk_fibreMap : ∀ u, S.fibreMk (fibreMap u : M) = J (Canon.AxisPunctures.base n : ℂ)
  /-- The class of the fibre. -/
  fibreClass : FundamentalGroup ↥(discSpace S J n) (sectionMap (Canon.AxisPunctures.base n))
  representsLoop_fibreClass : RepresentsLoop fibreClass fibreMap
  fibreClass_commute : ∀ c, Commute fibreClass c
  /-- The small tubes. -/
  tube : Fin n → S.FibredTube
  tube_α : ∀ k, (tube k).α = α k
  tube_isPositive : ∀ k, (tube k).IsPositive o
  tube_centre : ∀ k, S.fibreMk (tube k).centre = J ((k : ℕ) : ℂ)
  tube_range : ∀ k, range (tube k).toFun ⊆
    S.fibreMk ⁻¹' (J '' Metric.ball ((k : ℕ) : ℂ) (1 / 4))
  /-- The small tubes off their cores lie in the space. -/
  tube_mem : ∀ (k : Fin n) (x : Metric.closedBall (0 : ℂ) 1 × Circle), (x.1 : ℂ) ≠ 0 →
    (tube k).toFun x ∈ discSpace S J n
  /-- The tether of each small tube. -/
  tether : ∀ k, Path (boundaryMap (tube k) (boundaryPoint_mem (tube k) (tube_mem k)) (1, 1))
    (sectionMap (Canon.AxisPunctures.base n))
  /-- The conjugating element of each small tube. -/
  conj : Fin n → FundamentalGroup ↥(discSpace S J n) (sectionMap (Canon.AxisPunctures.base n))
  /-- The sign of each small tube. -/
  sign : Fin n → ℤˣ
  map_tubeFibre : ∀ k, fundamentalGroupMulEquivOfPath (tether k)
      (FundamentalGroup.map (boundaryMap (tube k) (boundaryPoint_mem (tube k) (tube_mem k)))
        (1, 1) (torusClass (1, 1) (tube k).p (tube k).α)) =
    conj k * fibreClass ^ (-(sign k : ℤ)) * (conj k)⁻¹
  map_meridian : ∀ k, fundamentalGroupMulEquivOfPath (tether k)
      (FundamentalGroup.map (boundaryMap (tube k) (boundaryPoint_mem (tube k) (tube_mem k)))
        (1, 1) (torusClass (1, 1) 1 0)) =
    conj k * (coneLoop sectionMap k ^ α k * fibreClass ^ β k) ^ (sign k : ℤ) * (conj k)⁻¹
  /-- With the fibre, the curve of the section spans the group of the torus of a small tube. -/
  map_sectionCurve : ∀ k, ∃ a : ℤ, a * ((α k : ℕ) : ℤ) - β k * (tube k).p = 1 ∧
    fundamentalGroupMulEquivOfPath (tether k)
      (FundamentalGroup.map (boundaryMap (tube k) (boundaryPoint_mem (tube k) (tube_mem k)))
        (1, 1) (torusClass (1, 1) a (β k))) =
      conj k * coneLoop sectionMap k ^ (sign k : ℤ) * (conj k)⁻¹

end NormalSurfaces.SeifertClass
