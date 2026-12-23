/-
The normal operators of cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndPhase
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitGraph

/-!
# The normal operators of the cylinders of a current

The surfaces of a current are curves for the structure of the contact form, and surfaces for the
structure of the data. In a tube the linearised flow of the contact form gives the normal operator
of the cylinder over the closed orbit.

## Main result

* `SeibergWitten.VortexSurface.IsOrbitGraph.limit_eq`: **the limits** of the normal operator.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Manifold Manifold3
open SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}

/-- **The limits** of the normal operator of the cylinder over a closed orbit. -/
theorem IsOrbitGraph.limit_eq (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) {C : NormalGraph α J X E}
    {i : ι} {A : ℝ → ℂ →L[ℝ] ℂ} {p q : C.curve.Domain} (h : IsOrbitGraph C (T i) A p q)
    {x : C.curve.Domain} (hx : x ∈ C.curve.punctures) :
    C.limit x = framedLoop (T i).period 0 1 fun t => R.flow i (0, t) := by
  obtain ⟨ρ, H, hH, hR⟩ := R.exists_flow_zero i
  have h1 : IsTubeEnd α J C.curve C.side C.frame (T i) ((1 : ℕ) * (T i).period) 0 1 x := by
    simpa using (h.hasTubeEnd x hx).isTubeEnd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2⟩ := h1.exists_eq_framedLoop hα hn hJ C.isFramedCurve hH
    (T i).period_pos (structure_modelDeriv hP R i) hx
  rw [h2, Nat.cast_one, one_mul, funext hR]

end SeibergWitten.VortexSurface
