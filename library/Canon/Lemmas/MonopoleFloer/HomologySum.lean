/-
Direct sums of monopole Floer groups over sets of spin-c structures.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ClosureHomology
import Canon.MonopoleFloer.SuturedHomology

/-!
# Sums of monopole Floer groups

The homology of a closure and the summands of the homology of a knot are direct sums of the monopole
Floer groups over sets of spin-c structures.  Here the set is arbitrary.

## Main definition

* `MonopoleFloer.IsHomologySum o S V`: `V` is the sum of the groups of the classes in `S`.

## Main results

* `Sutured.SuturedManifold.Closure.mem_spincStructures_iff`: the structures of a closure.
* `Sutured.SuturedManifold.Closure.isMonopoleHomology_iff`: its homology is a sum.
* `Sutured.KnotClosure.isMonopoleSummand_iff`: so are the summands for a knot.
-/

open scoped Manifold ContDiff Polynomial DirectSum

universe w

namespace MonopoleFloer

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The abelian group `V` is the direct sum of the “to” monopole Floer groups with integer
coefficients of the spin-c structures in the set `S`. -/
def IsHomologySum (o : Manifold.Orientation (𝓡 3) Y)
    (S : Set (Manifold.VectorFieldClass (𝓡 3) Y)) (V : ModuleCat.{w} ℤ) : Prop :=
  ∃ A : S → ModuleCat.{w} ℤ[X], (∀ s : S, IsCheckHomology o s.1 (A s)) ∧
    Nonempty ((⨁ s : S, A s) ≃ₗ[ℤ] V)

end MonopoleFloer

open MonopoleFloer

namespace Sutured

section Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The structures of a closure in terms of its map and its genus. -/
theorem SuturedManifold.Closure.mem_spincStructures_iff (C : γ.Closure oY)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} :
    s ∈ C.spincStructures ↔ HasChernValue oY s C.dual (2 * C.genus - 2) := by
  rw [← C.genus_fibreSurface]
  rfl

/-- In genus at least two, with a connected surface, the homology of a closure is the sum over these
structures. -/
theorem SuturedManifold.Closure.isMonopoleHomology_iff (C : γ.Closure oY) (V : ModuleCat.{w} ℤ) :
    C.IsMonopoleHomology V ↔ IsConnected C.surface ∧ 1 < C.genus ∧
      IsHomologySum oY {s | HasChernValue oY s C.dual (2 * C.genus - 2)} V := by
  rw [← C.genus_fibreSurface, ← C.carrier_fibreSurface]
  rfl

/-- The homology of a closure is such a sum. -/
theorem SuturedManifold.Closure.IsMonopoleHomology.isHomologySum {C : γ.Closure oY}
    {V : ModuleCat.{w} ℤ} (h : C.IsMonopoleHomology V) :
    IsHomologySum oY {s | HasChernValue oY s C.dual (2 * C.genus - 2)} V :=
  ((C.isMonopoleHomology_iff V).1 h).2.2

end Closure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- In genus at least two a summand of the homology of a knot is the sum over its structures. -/
theorem KnotClosure.isMonopoleSummand_iff (C : KnotClosure K oZ) (i : ℤ) (V : ModuleCat.{0} ℤ) :
    C.IsMonopoleSummand i V ↔
      1 < C.closure.genus ∧ IsHomologySum C.orientation (C.summandStructures i) V :=
  Iff.rfl

end Sutured
