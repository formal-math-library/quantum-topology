/-
Straightened simplices and geodesic cones in hyperbolic 3-space.
-/
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Basic
import Canon.Lemmas.SingularHomology.Bounded.ConvexCone

/-!
# Straightened simplices and geodesic cones

The straightening of a singular simplex is the straight simplex on its vertices, and the geodesic
cone over a singular simplex is the radial projection of the convex cone in the hyperboloid
model. Both commute with the face maps and with every isometry.

## Main results

* `Manifold3.Straighten.straighten_comp_face`, `Manifold3.Straighten.comp_straighten`:
  naturality of straightening.
* `Manifold3.Straighten.cone_comp_face_zero`, `Manifold3.Straighten.cone_comp_face_succ`,
  `Manifold3.Straighten.comp_cone`: faces and images of cones.
-/

open Set Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision

noncomputable section

namespace Manifold3.Straighten

variable {n : ℕ}

/-- An isometry of hyperbolic space as a continuous map. -/
abbrev isometryMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : C(UpperHalfSpace, UpperHalfSpace) :=
  ⟨g, g.continuous⟩

/-- The straight simplex on the vertices of a singular simplex. -/
def straighten (σ : C(Splx n, UpperHalfSpace)) : C(Splx n, UpperHalfSpace) :=
  straightSimplex fun i => σ (stdSimplex.vertex i)

/-- Straightening commutes with the faces. -/
theorem straighten_comp_face (σ : C(Splx (n + 1), UpperHalfSpace)) (i : Fin (n + 2)) :
    (straighten σ).comp (face n i) = straighten (σ.comp (face n i)) := by
  refine ContinuousMap.ext fun t => (straightPoint_map i.succAbove _ t).trans ?_
  refine congrArg (straightPoint · t) (funext fun j => congrArg σ ?_)
  exact (stdSimplex.map_vertex i.succAbove j).symm

/-- Straightening commutes with isometries. -/
theorem comp_straighten (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (σ : C(Splx n, UpperHalfSpace)) :
    (isometryMap g).comp (straighten σ) = straighten ((isometryMap g).comp σ) :=
  ContinuousMap.ext fun t => (straightPoint_isometryEquiv g _ t).symm

/-- A point is straight. -/
theorem straighten_eq_self (σ : C(Splx 0, UpperHalfSpace)) : straighten σ = σ := by
  refine ContinuousMap.ext fun t => ?_
  obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  exact straightPoint_vertex _ 0

/-- The hyperboloid points along a singular simplex. -/
def hyperboloidMap (σ : C(Splx n, UpperHalfSpace)) : C(Splx n, Fin 4 → ℝ) :=
  ⟨fun t => toHyperboloid (σ t), continuous_toHyperboloid.comp σ.continuous⟩

/-- The weights of the apex and of the base in a cone. -/
def coneWeights (t : Splx (n + 1)) : stdSimplex ℝ (Fin 2) :=
  ⟨![t 0, 1 - t 0], ⟨fun i => by fin_cases i <;> simp [stdSimplex.le_one t 0],
    by simp [Fin.sum_univ_two]⟩⟩

/-- A point of the convex cone is a weighted sum of the apex and a point of the base. -/
theorem convexCone_eq_weightedSum (b : UpperHalfSpace) (σ : C(Splx n, UpperHalfSpace))
    (t : Splx (n + 1)) :
    convexCone (toHyperboloid b) (hyperboloidMap σ) t =
      weightedSum ![b, σ (tailPoint t)] (coneWeights t) := by
  change _ = ∑ i, (![t 0, 1 - t 0] i) • toHyperboloid (![b, σ (tailPoint t)] i)
  simp [Fin.sum_univ_two, convexCone, hyperboloidMap]

/-- The geodesic cone from `b` over a singular simplex. -/
def cone (b : UpperHalfSpace) (σ : C(Splx n, UpperHalfSpace)) : C(Splx (n + 1), UpperHalfSpace) :=
  ⟨fun t => rayPoint (convexCone (toHyperboloid b) (hyperboloidMap σ) t),
    continuousOn_rayPoint.comp_continuous
      (convexCone (toHyperboloid b) (hyperboloidMap σ)).continuous
      fun t => convexCone_eq_weightedSum b σ t ▸ weightedSum_mem_futureCone _ _⟩

/-- A point of a cone lies on the segment from the apex to a point of the base. -/
theorem cone_apply (b : UpperHalfSpace) (σ : C(Splx n, UpperHalfSpace)) (t : Splx (n + 1)) :
    cone b σ t = straightPoint ![b, σ (tailPoint t)] (coneWeights t) :=
  congrArg rayPoint (convexCone_eq_weightedSum b σ t)

/-- The face of a cone opposite its apex is the simplex. -/
theorem cone_comp_face_zero (b : UpperHalfSpace) (σ : C(Splx n, UpperHalfSpace)) :
    (cone b σ).comp (face n 0) = σ :=
  ContinuousMap.ext fun t => (congrArg rayPoint (ContinuousMap.congr_fun
    (convexCone_comp_face_zero (toHyperboloid b) (hyperboloidMap σ)) t)).trans
      (rayPoint_toHyperboloid (σ t))

/-- The other faces of a cone are the cones over the faces. -/
theorem cone_comp_face_succ (b : UpperHalfSpace) (σ : C(Splx (n + 1), UpperHalfSpace))
    (i : Fin (n + 2)) :
    (cone b σ).comp (face (n + 1) i.succ) = cone b (σ.comp (face n i)) :=
  ContinuousMap.ext fun t => congrArg rayPoint
    (ContinuousMap.congr_fun (convexCone_comp_face_succ (toHyperboloid b) (hyperboloidMap σ) i) t)

/-- An isometry maps a cone to the cone over the image. -/
theorem comp_cone (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (b : UpperHalfSpace)
    (σ : C(Splx n, UpperHalfSpace)) :
    (isometryMap g).comp (cone b σ) = cone (g b) ((isometryMap g).comp σ) := by
  refine ContinuousMap.ext fun t => ?_
  refine ((congrArg g (cone_apply b σ t)).trans (straightPoint_isometryEquiv g _ _).symm).trans
    (Eq.trans ?_ (cone_apply _ _ t).symm)
  refine congrArg (straightPoint · (coneWeights t)) (funext fun i => ?_)
  fin_cases i <;> rfl

end Manifold3.Straighten
