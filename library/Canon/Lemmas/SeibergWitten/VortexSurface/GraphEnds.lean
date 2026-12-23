/-
Surfaces of a current near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CurrentGraphs
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Ends of surfaces in tubes

The ends of the surfaces of a current are near cylinders over closed orbits. The linearised
equations get further unknowns and equations that are given by functions near these orbits.

## Main definitions

* `SeibergWitten.VortexSurface.tubeFunction T g`: functions on the product near an orbit.
* `SeibergWitten.VortexSurface.HasTubeEnd`: the position of a surface at a puncture.
* `SeibergWitten.VortexSurface.IsOrbitGraph`: cylinders over closed orbits, in the frame of a tube.
* `SeibergWitten.VortexSurface.IsCurrentGraphs`: the surfaces of a current.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold Manifold3 Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The function on the product whose values along the orbit are given by `g`. -/
def tubeFunction (T : LinearTube e) (g : ℝ × ℝ → ℂ) (t : ℝ) : Y → ℍ[ℝ] :=
  T.extend fun p => T.cutoff p.2 • ⟨0, 0, -(g (t, p.1)).im, (g (t, p.1)).re⟩

variable [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}

/-- At the puncture `p` the graph is near the cylinder over the core of the tube: the point with the
coordinate `s + i t` is near the point at the height `c s + a` and the time `c t + θ`. There the
frame is `u t` in the discs of the tube. -/
structure HasTubeEnd (C : NormalGraph α J X E) (T : LinearTube e) (c θ a : ℝ) (u : ℝ → ℂ)
    (p : C.curve.Domain) : Prop where
  mem_punctures : p ∈ C.curve.punctures
  isTubeEnd : IsTubeEnd α J C.curve C.side C.frame T c θ u p
  tendsto_fieldJet : Tendsto (fieldJet C.field C.function) (𝓝[≠] p) (𝓝 0)
  tendsto_height : Tendsto (fun z => (C.map z).1 - c * (endCoordinate C.curve p (C.side p) z).re)
    (𝓝[≠] p) (𝓝 a)

/-- The graph is the cylinder over the core of the tube, with the punctures `p` and `q`. In the
frame of the tube its linearised equation is `∂k/∂s + i ∂k/∂t + A t k = 0`, and its normal operator
depends only on the time as well. -/
structure IsOrbitGraph (C : NormalGraph α J X E) (T : LinearTube e) (A : ℝ → ℂ →L[ℝ] ℂ)
    (p q : C.curve.Domain) : Prop where
  punctures_eq : (C.curve.punctures : Set C.curve.Domain) = {p, q}
  chart_eq : (chartAt ℂ p).source = {q}ᶜ ∧ (chartAt ℂ p).target = univ
  source_eq : (chartAt ℂ q).source = {p}ᶜ
  field_eq (w : ℂ) : w ≠ chartAt ℂ p p →
    fieldInChart C.curve C.field p w = -(2 * Real.pi) * (w - chartAt ℂ p p)
  side_eq : C.side p = 1 ∧ C.side q = -1
  turn_eq : C.turn p = 0 ∧ C.turn q = 0
  function_eq : C.function = 0
  hasTubeEnd (x : C.curve.Domain) : x ∈ C.curve.punctures → HasTubeEnd C T T.period 0 0 1 x
  exp_eq (z : C.curve.Domain) : z ∈ C.curve.interior →
    exp (2 * Real.pi * endCoordinate C.curve p 1 z) =
      exp (2 * Real.pi * endCoordinate C.curve q (-1) z)
  potential_eq (z : C.curve.Domain) : z ∈ C.curve.interior →
    C.potential z = C.limit p (endCoordinate C.curve p 1 z).im
  map_eq (z : C.curve.Domain) : z ∈ C.curve.interior → let ζ := endCoordinate C.curve p 1 z
    C.map z = (T.period * ζ.re, T (T.period * ζ.im, 0))
  curveDeriv_eq (z : C.curve.Domain) : z ∈ C.curve.interior →
    curveDeriv C.curve z (C.field z) = (T.period, 0)
  fderiv_eq (z : C.curve.Domain) (w : ℂ × ℂ × ℂ) : z ∈ C.curve.interior →
    fderiv ℝ (graphTerm α J X E C.curve C.frame C.field z) 0 w =
      -A (endCoordinate C.curve p 1 z).im w.1
  graphPart_eq (δ : ℝ) (z : C.curve.Domain) (w : ℂ) : z ∈ C.curve.interior →
    let A := A (endCoordinate C.curve p 1 z).im
    graphPart α J X E C.curve C.frame C.field C.function δ z w =
      1 / 2 * (A w + I * A (I * w)) + δ * T.period * w

/-- The surfaces `G` of the current: its curve, and the cylinders over the orbits `i j`, which are
those of multiplicity one. -/
structure IsCurrentGraphs {ι : Type*} {d : OrientationData α J}
    {α' : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T : ι → LinearTube e}
    {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set Y →₀ ℕ}
    (D : RigidCurrent d α' X E T B η l p m) {n : ℕ} (G : Fin (n + 1) → NormalGraph α J X E)
    (i : Fin n → ι) : Prop where
  zero_eq {o : Manifold.Orientation (𝓡 3) Y} (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hX : IsInvariantStructure X) : G 0 = D.toNormalGraph hα hJ hX
  injective : Function.Injective i
  mem_range_iff (j : ι) : j ∈ range i ↔ D.rest (T j).orbit = 1
  exists_isOrbitGraph (j : Fin n) : ∃ p q, IsOrbitGraph (G j.succ) (T (i j))
    (framedLoop (T (i j)).period 0 1 fun t => B (i j) (1, t)) p q

end SeibergWitten.VortexSurface
