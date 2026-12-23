/-
Holomorphic curves with plain walls behind the edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCurves

/-!
# Plain walls

Over the rays of the handles the walls of the wide strip are those of the rays, and functions along
the curve are complex linear. The curves of discs, of slides and of lines have this in common, also
if their points over the rays are not known.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasPlainWalls`

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsRayCurve.hasPlainWalls`: curves that are explicit over
  the rays have plain walls.
-/

open Complex Manifold SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ}

/-- **Functions along the curve `X` are complex linear**, and over the rays of the handles the walls
are those of the rays. -/
structure AlignedField.HasPlainWalls (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (Z : StripSize g) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : M) → TangentSpace (𝓡 3) y) (X : WideCurve M g) : Prop where
  lift_smul {t : ℝ} {y : M} (h0 : X.σ t y = 0) {i : Fin g}
    (h : X.π (t, y) ∈ stripPart Z.r X.Z Z.q' i) (b : EuclideanSpace ℂ (Fin g)) :
    X.L (t, y) (I • b) = -(X.L (t, y) b * imQ (direction he u y)) ∧
      X.L' (t, y) (I • b) = -(X.L' (t, y) b * imQ (direction he u y))
  wall_eq (i : Fin g) (e : Bool) {x : ℝ}
    (hx : x ≤ N.rayPlace s (s.right + s.room) (edgeHandle i e)) (t : ℝ) :
    let k := (1 - 2 * ε) / μ
    let r := max (s.strip - 4 * (1 - 2 * ε))
      (s.right + k * (x - N.rayPlace s s.right (edgeHandle i e)))
    let x' := if e then 1 - x else x
    X.m i (x', t) = -zeroSign (edgeHandle i e) * (k * H.rate r) ∧ X.c i (x', t) = 0

/-- Curves that are explicit over the rays have plain walls. -/
theorem AlignedField.IsRayCurve.hasPlainWalls {N : AlignedField F A H P ν ε δ μ B}
    {s : FineScale w d} {Z : StripSize g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {X : WideCurve M g} (h : N.IsRayCurve s Z he u X) :
    N.HasPlainWalls s Z he u X :=
  ⟨h.lift_smul, h.wall_eq⟩

end SeibergWitten.HeegaardPlug
