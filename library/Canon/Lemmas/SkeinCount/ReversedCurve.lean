/-
Curves on the opposite surface.
-/
import Canon.Lemmas.Manifold.FundamentalCycleNeg
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.FurtherNotions.SkeinCountTests.CurveClass
import Canon.Lemmas.RiemannSurface.OppositeBordered

/-!
# The reverse of a curve

A map of a Riemann surface with boundary is also one of the surface with the opposite complex
structure, and its class is then the negative one.

## Main results

* `SkeinCount.HasClass.opposite`: the class of a map of the opposite surface.
* `SkeinsOnBranes.NodalMap.HasClass.reverse`: the class of the reverse of a curve.
-/

open AlgebraicTopology BorderedRiemannSurface Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The identity to the opposite surface reverses the complex orientation. -/
theorem reverses_toOpposite : (BorderedRiemannSurface.orientation S).Reverses
    (BorderedRiemannSurface.orientation (OppositeSurface S)) (toOpposite S) := by
  intro p
  have h : (reflection : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis !![1, 0; 0, -1] := by
    ext v i
    fin_cases i <;> simp [reflection_apply, Matrix.toLin_apply, Matrix.mulVec, dotProduct]
  have hdet : LinearMap.det
      (reflection : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0 := by
    rw [h, LinearMap.det_toLin, Matrix.det_fin_two_of]
    norm_num
  let A := LinearMap.equivOfDetNeZero _ hdet.ne
  exact ⟨A, fun v => (DFunLike.congr_fun (hasMFDerivAt_toOpposite p).mfderiv v).symm,
    (Manifold.Orientation.reindex_finCongr_self A.finrank_eq _).trans
      ((Orientation.map_eq_neg_iff_det_neg _ A (Fintype.card_fin _)).2 hdet)⟩

variable {X : Type} [TopologicalSpace X] {L : Set X} {u : S → X}
  {A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2}

/-- **A map of the opposite surface** has the negative class. -/
theorem HasClass.opposite (h : HasClass L u A) :
    HasClass L (u ∘ (toOpposite S).symm) (-A) := by
  obtain ⟨hu, hL, z, hz, rfl⟩ := hasClass_iff.1 h
  have he : Continuous (toOpposite S).symm := (toOpposite S).symm.continuous
  refine hasClass_iff.2 ⟨hu.comp he, fun p hp => hL ?_, _, isFundamentalCycle_push
    (o := -BorderedRiemannSurface.orientation S) (e := toOpposite S) (fun p _ =>
      Manifold.Orientation.neg_preserves_iff.2 reverses_toOpposite p) hz.neg_orientation, ?_⟩
  · exact ((toOpposite S).symm.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp) |>.1 hp
  · rw [← singularChainPush_comp, map_neg]
    have h := relChainClass_zsmul (n := 2) (push_mem hu hL hz) (-1)
    rw [neg_one_zsmul, neg_one_zsmul] at h
    exact h.symm

end SkeinCount

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- **The reverse** of a map, without nodes: the same map of the opposite surface. -/
abbrev reverse (u : NodalMap E X) : NodalMap E X where
  carrier := OppositeSurface u.carrier
  orientation := SkeinCount.BorderedRiemannSurface.orientation _
  orientation_eq _ := rfl
  toFun := u.toFun ∘ (toOpposite u.carrier).symm
  contMDiff_toFun := u.contMDiff_toFun.comp (toOpposite u.carrier).symm.contMDiff
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- The boundary of the reverse is mapped where that of the map is. -/
theorem mapsTo_boundary_reverse {u : NodalMap E X} {L : Set X}
    (h : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) L) :
    MapsTo u.reverse.toFun ((𝓡∂ 2).boundary u.reverse.carrier) L := fun p hp =>
  h ((((toOpposite u.carrier).symm.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).1 hp)

/-- The reverse of an embedded curve is embedded. -/
theorem IsEmbedded.reverse {u : NodalMap E X} (h : u.IsEmbedded) : u.reverse.IsEmbedded := by
  let e := (toOpposite u.carrier).symm
  refine ⟨rfl, h.2.1.comp e.injective, fun p => ?_⟩
  have h1 := (u.contMDiff_toFun.mdifferentiable (by simp) (e p)).hasMFDerivAt.comp p
    (e.mdifferentiable (by simp) p).hasMFDerivAt
  rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.reverse.toFun p = _ from h1.mfderiv]
  exact (h.2.2 _).comp (e.mfderivToContinuousLinearEquiv (by simp) p).injective

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The area of the only component of a connected curve. -/
theorem componentArea_eq_area {u : NodalMap E X} [ConnectedSpace u.carrier]
    {σ : SymplecticForm 𝓘(ℝ, E) X} (p : u.carrier) : u.componentArea σ p = u.area σ := by
  classical
  refine congrArg (Manifold.integral (𝓡∂ 2) _) (funext fun q => if_pos ?_)
  exact (PreconnectedSpace.connectedComponent_eq_univ p).symm ▸ mem_univ q

/-- **The class of the reverse.** -/
theorem HasClass.reverse {u : NodalMap E X} {P N : Type} [TopologicalSpace P]
    {Y : P → SymplecticForm 𝓘(ℝ, E) X × (N → X)} {t : P}
    {A : relativeHomology ℤ (univ : Set (X × P)) (track fun t => (Y t).2) (subset_univ _) 2}
    (h : u.HasClass Y t A) : u.reverse.HasClass Y t (-A) :=
  FurtherNotions.SkeinCountTests.hasClass_iff_hasClass_track.2
    (FurtherNotions.SkeinCountTests.hasClass_iff_hasClass_track.1 h).opposite

end SkeinsOnBranes.NodalMap
