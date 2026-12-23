/-
The equation of a holomorphic nodal map on all tangent vectors.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Published3.Manifold.Pseudoholomorphic

/-!
# Holomorphic nodal maps between almost complex manifolds

## Main result

* `SkeinsOnBranes.NodalMap.isHolomorphicOn_univ_iff_isPseudoholomorphic`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- **Holomorphic curves.**  For an almost complex structure `J` a nodal map is `J`-holomorphic on
its whole domain exactly if it is a holomorphic map of almost complex manifolds: its derivative
takes the product with `i` of every tangent vector of the domain to the product with `J`. -/
theorem isHolomorphicOn_univ_iff_isPseudoholomorphic (u : NodalMap E X)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J x (J x v) = -v) :
    u.IsHolomorphicOn J univ ↔ Published3.IsPseudoholomorphic
      (show ∀ p : u.carrier, TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p from
        fun _ => SkeinCount.turn) J u.toFun := by
  have h1 (v : EuclideanSpace ℝ (Fin 2)) :
      v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h2 (v : EuclideanSpace ℝ (Fin 2)) :
      SkeinCount.turn v = v 1 • EuclideanSpace.single 0 1 - v 0 • EuclideanSpace.single 1 1 := by
    simp [SkeinCount.turn]
  have h3 : SkeinCount.turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    simp [SkeinCount.turn]
  refine ⟨fun h => ⟨u.contMDiff_toFun, fun p => ?_⟩, fun h p _ =>
    (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) h3.symm).trans
      (h.2 p (EuclideanSpace.single 1 (1 : ℝ)))⟩
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
  let A : E →L[ℝ] E := J (u.toFun p)
  have h4 : D (EuclideanSpace.single 0 1) = A (D (EuclideanSpace.single 1 1)) := h p trivial
  have h5 : A (D (EuclideanSpace.single 0 1)) = -D (EuclideanSpace.single 1 1) :=
    (congrArg A h4).trans (hJ _ _)
  have h6 (v : EuclideanSpace ℝ (Fin 2)) : D (SkeinCount.turn v) = A (D v) := by
    rw [h2, map_sub, map_smul, map_smul]
    conv_rhs => rw [h1 v, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h5, ← h4]
    module
  exact h6

end SkeinsOnBranes.NodalMap
