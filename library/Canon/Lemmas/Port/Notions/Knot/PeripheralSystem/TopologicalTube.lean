import Canon.Lemmas.Port.Notions.Knot.PeripheralSystem

/-!
# Topological tubes and their peripheral systems

An orientation-preserving topological embedding of the solid torus in the 3-sphere, with no
condition on its boundary torus, has a base point at each point of that torus and a meridian and
preferred longitude there, as a tube with a collar has.
-/

noncomputable section

namespace Port

open Topology SphereThree

variable {τ : SolidTorus → SphereThree}

/-- The map of the cylinder `S¹ × ℂ` that is `τ` on the solid torus and constant outside it. -/
def solidTorusExtend (τ : SolidTorus → SphereThree) : Circle × ℂ → SphereThree :=
  Function.extend (fun p : SolidTorus => (p.1, (p.2 : ℂ))) τ fun _ => northPole

/-- An orientation-preserving topological embedding of `S¹ × D²` in the 3-sphere: at every point
of the open solid torus it has local degree `+1`, the solid torus being oriented as a product and
read in the coordinates `(exp (i t), x + i y)`, and the sphere as the boundary of the ball.
-/
structure IsTopologicalTube (τ : SolidTorus → SphereThree) : Prop where
  isEmbedding : IsEmbedding τ
  orientation : ∀ v : EuclideanSpace ℝ (Fin 3), ‖(⟨v 1, v 2⟩ : ℂ)‖ < 1 →
    solidTorusExtend τ (Circle.exp (v 0), ⟨v 1, v 2⟩) ≠ northPole →
      IsOrientationPreservingAt
        (fun u => ofSphereThree (solidTorusExtend τ (Circle.exp (u 0), ⟨u 1, u 2⟩))) v

lemma IsTopologicalTube.boundaryMap_notMem_tubeCore (hτ : IsTopologicalTube τ) (p : Torus) :
    τ (SolidTorus.boundaryMap p) ∉ tubeCore τ := by
  rintro ⟨z, hz⟩
  exact Circle.coe_ne_zero p.2
    (congrArg (fun q : SolidTorus => (q.2 : ℂ)) (hτ.isEmbedding.injective hz)).symm

/-- A point of the boundary torus of a topological tube, given by its coordinates, as a base point
for the fundamental group of the complement of the core.
-/
def IsTopologicalTube.torusBasePoint (hτ : IsTopologicalTube τ) (p : Torus) :
    ↥(tubeCore τ)ᶜ :=
  ⟨τ (SolidTorus.boundaryMap p), hτ.boundaryMap_notMem_tubeCore p⟩

/-- The boundary torus of a topological tube, seen in the complement of the core. -/
def IsTopologicalTube.torusToCompl (hτ : IsTopologicalTube τ) : C(Torus, ↥(tubeCore τ)ᶜ) :=
  ⟨hτ.torusBasePoint, by
    have := hτ.isEmbedding.continuous
    have := SolidTorus.continuous_boundaryMap
    unfold IsTopologicalTube.torusBasePoint
    fun_prop⟩

/-- The class, based at the point `p` of the boundary torus, of the loop on that torus which winds
`a` times round the meridian and `b` times along the circle factor. -/
def IsTopologicalTube.peripheralClass (hτ : IsTopologicalTube τ) (p : Torus) (a b : ℤ) :
    FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) :=
  FundamentalGroup.mapOfEq
    ((hτ.torusToCompl.comp (ContinuousMap.mk (p * ·) (continuous_const_mul p))).comp
      (torusCurve a b))
    (by simp [torusCurve, ← Prod.one_eq_mk]; rfl) (FundamentalGroup.fromPath ⟦circlePath⟧)

/-- `μ` and `ℓ` are the meridian and the preferred longitude, based at a point of the boundary
torus, of the knot at the core of an orientation-preserving topological tube: `μ` runs once
positively round the meridian and `ℓ` is the push-off, running once along the core, which is
null-homologous in the complement of the knot.
-/
def IsTopologicalTube.IsPeripheralPair (hτ : IsTopologicalTube τ) (p : Torus)
    (μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)) : Prop :=
  μ = hτ.peripheralClass p 1 0 ∧ ∃ k, ℓ = hτ.peripheralClass p k 1 ∧ IsNullHomologous ℓ

end Port
