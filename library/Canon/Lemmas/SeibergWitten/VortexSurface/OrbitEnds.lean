/-
The ends of surfaces near closed orbits, and unknowns and equations given by functions there.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.PolygonPath
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSystem

/-!
# Ends of surfaces and functions near closed orbits

At each end a surface of a current is near a cylinder over a closed orbit, and its linearised
equation tends to one on the cylinder. Functions on the cylinders over the orbits give unknowns and
equations on the product and on the ends of the surfaces.

## Main definitions

* `SeibergWitten.VortexSurface.OrbitEnds G T`: the orbits at the ends of the surfaces `G`.
* `SeibergWitten.VortexSurface.tubeBorders T f l`: the functions `f` at the orbits in the list `l`.
* `SeibergWitten.VortexSurface.limitPath R k p`: the limits at an end, on the way from `J` to `X`.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Manifold Set SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}

/-- The functions on the cylinder over the orbit as functions on the product. -/
def tubeBorder (T : LinearTube e) (b : ValueBorder (ℝ × ℝ)) : FunctionBorder Y :=
  let f (n : ℕ) (g : ℝ × ℝ → ℂ) : ℝ → Y → ℍ[ℝ] := tubeFunction T fun p =>
    ((T.period ^ n : ℝ) : ℂ)⁻¹ * g (p.1 / T.period, p.2 / T.period)
  ⟨b.m, b.n, fun i => f 1 (b.unknown i), fun i => f 2 (b.equation i)⟩

/-- The functions on the cylinders over the orbits in a list as functions on the product. -/
def tubeBorders (T : ι → LinearTube e) (f : ι → ValueBorder (ℝ × ℝ)) (l : List ι) :
    FunctionBorder Y :=
  l.foldl (fun b i => b.append (tubeBorder (T i) (f i))) ⟨0, 0, Fin.elim0, Fin.elim0⟩

variable [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}

/-- The orbits at the ends of the surfaces `G`, and the positions of the ends in the tubes. -/
structure OrbitEnds {n : ℕ} (G : Fin n → NormalGraph α J X E) (T : ι → LinearTube e) where
  /-- The orbits. -/
  orbit : (graphsCurve G).Domain → ι
  /-- Their multiplicities. -/
  cover : (graphsCurve G).Domain → ℕ
  /-- The phases. -/
  phase : (graphsCurve G).Domain → ℝ
  /-- The heights. -/
  height : (graphsCurve G).Domain → ℝ
  /-- The turns of the frames. -/
  twist : (graphsCurve G).Domain → ℝ → ℂ
  hasTubeEnd (k : Fin n) (p : (G k).curve.Domain) : p ∈ (G k).curve.punctures →
    let q : (graphsCurve G).Domain := toSum (.refl _) (fun k => (G k).curve) k p
    HasTubeEnd (G k) (T (orbit q)) (cover q * (T (orbit q)).period) (phase q) (height q) (twist q) p

namespace OrbitEnds

variable {n : ℕ} {G : Fin n → NormalGraph α J X E} {T : ι → LinearTube e} (N : OrbitEnds G T)
  (p : (graphsCurve G).Domain)

/-- The period of the end. -/
def period : ℝ := N.cover p * (T (N.orbit p)).period

/-- The limit of the linearised equation at the end, if the linear flows at the orbits are the
`B i`. -/
def limit (B : ι → ℝ → ℂ →L[ℝ] ℂ) : ℝ → ℂ →L[ℝ] ℂ :=
  framedLoop (N.period p) (N.phase p) (N.twist p) (B (N.orbit p))

/-- The functions at an end that covers its orbit once, if those on the cylinders over the orbits
are the `f i`: they are read from the phase of the end on and in its frame. An end with
`cover p > 1` runs through its orbit `cover p` times as fast; the functions are not read faster for
it, so there they are not those of the orbit. -/
def border (f : ι → ValueBorder (ℝ × ℝ)) : ValueBorder (ℝ × ℝ) :=
  (f (N.orbit p)).turn (N.phase p / N.period p) (N.twist p)

end OrbitEnds

/-- The limits of the linearised equation at the ends of a current, on the way from `J` to `X`. -/
def limitPath {α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {L : ℝ}
    {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)} {d : OrientationData α J}
    {T : ι → LinearTube e} (R : RigidCurrents d Γ L α' X T) (k : Fin R.card)
    (p : (R.current k).curve.Domain) (x t : ℝ) : ℂ →L[ℝ] ℂ :=
  let C := R.current k
  polygonPath ((0 :: R.steps.reverse ++ [1]).map fun s =>
    framedLoop (C.cover p * (T (C.orbit p)).period) (C.phase p) (C.twist p)
      (fun t => R.flow (C.orbit p) (s, t)) t) x

end SeibergWitten.VortexSurface
