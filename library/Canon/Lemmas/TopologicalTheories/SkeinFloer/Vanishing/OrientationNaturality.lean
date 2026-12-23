/-
Orienting roots along maps of families.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.CoordDerivMatrix

/-!
# Orienting roots and maps of families

A map of families does not change the coordinates, so the derivatives along the two Lagrangians,
the derivatives of a function of the coordinates pulled back, and the orienting roots agree.

## Main results

* `FarTopology.SkeinFloer.ChartFamily.Hom.orientingRoot_critMap`
* `FarTopology.SkeinFloer.ChartFamily.Hom.coordDerivMatrix_comp`
-/

open Matrix Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer.ChartFamily.Hom

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {c' c : ChartFamily L} (g : Hom c' c)

/-- The derivatives of the charts in the coordinates agree. -/
theorem fderiv_map_eq {x : Coord c'.paramDim × Coord L.halfDim × Coord L.halfDim}
    (hx : x ∈ c'.domain) (a : Coord L.halfDim × Coord L.halfDim) :
    fderiv ℂ c'.map x (0, a) = fderiv ℂ c.map (g.param x.1, x.2) (0, a) := by
  have hp : HasFDerivAt
      (fun w : Coord c'.paramDim × Coord L.halfDim × Coord L.halfDim => (g.param w.1, w.2))
      (((fderiv ℂ g.param x.1).comp (ContinuousLinearMap.fst ℂ _ _)).prod
        (ContinuousLinearMap.snd ℂ _ _)) x :=
    ((g.differentiableAt_param hx).hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h : HasFDerivAt c'.map _ x :=
    ((c.analyticOn_map _ (g.mem_domain x hx)).differentiableAt.hasFDerivAt.comp x hp
      ).congr_of_eventuallyEq (eventually_of_mem (c'.isOpen_domain.mem_nhds hx) g.map_eq)
  rw [h.fderiv]
  simp

/-- The second derivatives agree. -/
theorem hessian_critMap (z : c'.crit) : c.hessian (g.critMap z) = c'.hessian z := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [hessian_mulVec, hessian_mulVec]
  have hp : HasFDerivAt (fun w : Coord c'.paramDim × Coord L.halfDim => (g.param w.1, w.2))
      (((fderiv ℂ g.param z.1.1.1).comp (ContinuousLinearMap.fst ℂ _ _)).prod
        (ContinuousLinearMap.snd ℂ _ _)) z.1.1 :=
    ((g.differentiableAt_param z.1.2).hasFDerivAt.comp z.1.1 hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  have h : HasFDerivAt (coordGradient c'.gen) _ z.1.1 :=
    ((c.analyticAt_coordGradient (g.mem_zeroSection z.1.2)).differentiableAt.hasFDerivAt.comp
      (g := coordGradient c.gen) z.1.1 hp).congr_of_eventuallyEq
      (eventually_of_mem (c'.isOpen_zeroSection.mem_nhds z.1.2) fun w hw => g.coordGradient_eq hw)
  rw [h.fderiv]
  simp
  rfl

/-- The points of the manifold agree. -/
theorem critPoint_critMap (z : c'.crit) : c.critPoint (g.critMap z) = c'.critPoint z :=
  (g.map_eq _ z.1.2).symm

/-- The derivatives along the first Lagrangian agree. -/
theorem fstTangent_critMap (z : c'.crit) (a : Coord L.halfDim) :
    c.fstTangent (g.critMap z) a = c'.fstTangent z a := by
  rw [fstTangent_apply, fstTangent_apply, g.fderiv_map_eq z.1.2]
  rfl

/-- The volumes along the second Lagrangian agree. -/
theorem sndJacobian_critMap (z : c'.crit) :
    c.sndJacobian (g.critMap z) = c'.sndJacobian z := by
  simp only [sndJacobian, sndTangent_apply, g.hessian_critMap]
  simp only [g.fderiv_map_eq z.1.2, g.map_eq _ z.1.2]
  rfl

variable {k m : ℕ} (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) (ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ)

/-- **The orienting roots agree.** -/
theorem orientingRoot_critMap (z : c'.crit) (Y : Matrix (Fin m) (Fin L.halfDim) ℂ) :
    c.orientingRoot e ν (g.critMap z) Y = c'.orientingRoot e ν z Y := by
  simp only [orientingRoot, orientingValue, g.critPoint_critMap, g.fstTangent_critMap,
    g.sndJacobian_critMap]

/-- The matrix of a function of the coordinates pulled back along the map. -/
theorem coordDerivMatrix_comp {η : Coord c.paramDim × Coord L.halfDim → Fin m → ℂ} {z : c'.crit}
    (hη : DifferentiableAt ℂ η (g.critMap z).1.1) :
    coordDerivMatrix (fun w => η (g.param w.1, w.2)) z.1.1 =
      coordDerivMatrix η (g.critMap z).1.1 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [coordDerivMatrix_mulVec, coordDerivMatrix_mulVec]
  have hp : HasFDerivAt (fun w : Coord c'.paramDim × Coord L.halfDim => (g.param w.1, w.2))
      (((fderiv ℂ g.param z.1.1.1).comp (ContinuousLinearMap.fst ℂ _ _)).prod
        (ContinuousLinearMap.snd ℂ _ _)) z.1.1 :=
    ((g.differentiableAt_param z.1.2).hasFDerivAt.comp z.1.1 hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  have h : HasFDerivAt (fun w : Coord c'.paramDim × Coord L.halfDim => η (g.param w.1, w.2)) _
      z.1.1 := (show DifferentiableAt ℂ η (g.param z.1.1.1, z.1.1.2) from hη).hasFDerivAt.comp
        z.1.1 hp
  rw [h.fderiv]
  simp
  rfl

end FarTopology.SkeinFloer.ChartFamily.Hom

end
