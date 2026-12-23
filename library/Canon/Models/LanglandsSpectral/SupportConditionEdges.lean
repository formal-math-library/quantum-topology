import Canon.DerivedGeometry.SupportCompatibility
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting

/-!
# A support condition constrains every smooth map

Every edge of dg algebras is the edge of a map of algebras, so compatibility of a support
condition along the maps whose edge is the given one is compatibility along every smooth map
of affines smooth over the stack.

## Main results

* `LanglandsSpectral.exists_isPullbackLocus_of_edge`
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {Y : Prestack k} {N : Prestack.SupportCondition Y}

/-- Along every map of affines smooth over the stack, a closed conical support condition on the
source algebra and the one on the target algebra have the same pullback: a point of the
singularities of the target that lies over one of the source is in the support condition exactly
when the latter is. -/
theorem exists_isPullbackLocus_of_edge (hN : Prestack.IsConicalSupportCondition Y N)
    {y y' : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y') :
    ∃ φ : (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y')).1,
      (algebraEdge φ).edge = (Prestack.smoothPoints.algebra Y).app _ e.edge ∧
        ∀ (q : Prestack.ChartSingularities Y y') (p : Prestack.ChartSingularities Y y),
          DG.LiesOver φ q p → (p ∈ N y ↔ q ∈ N y') :=
  let ⟨φ, hφ⟩ := exists_algebraEdge_eq
    ((e.map (Prestack.smoothPoints.algebra Y)).ofEq (algebraVertex_algebraOf _).symm
      (algebraVertex_algebraOf _).symm)
  ⟨φ, hφ, fun q p h => by
    have h' : Prestack.chartPoint y p = Prestack.chartPoint y' q :=
      Quot.sound ⟨e, φ, hφ, h⟩
    change Prestack.chartPoint y p ∈ N.points ↔ Prestack.chartPoint y' q ∈ N.points
    rw [h']⟩

end LanglandsSpectral
