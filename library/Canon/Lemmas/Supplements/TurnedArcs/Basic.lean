/-
Rectangles of a relative framed link turned about their centre lines.
-/
import Canon.Lemmas.Skein.Relative.GermTube
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Turned rectangles

The rectangles of a relative framed link in an oriented 3-manifold are turned about their centre
lines.  The direction into which a rectangle is turned is given by a *push* of the manifold, a
smooth family `D (s, τ, ·)` of maps of the manifold with `D (s, 0, x) = x`.  The rectangle `a`
turned by the angles `θ s` is `(s, t) ↦ D (s, t sin (θ s), a (s, t cos (θ s)))`.  It has the centre
line of `a`, and where `θ s` is a multiple of `π` it is `a` itself, run through across the band in
one of the two directions.

A turned rectangle need not be embedded, but a thin band about its centre line is.  So it has a
class in the skein module of the bands with given directions at the framed points, the class of this
thin band (`Supplements.TurnedArcs.IsGermClass`).

## Main definitions

* `Supplements.TurnedArcs.IsPush I D`: the maps `D (s, τ, ·)` push the manifold.
* `Supplements.TurnedArcs.thicken D a`: the rectangle `a` thickened by a push.
* `Supplements.TurnedArcs.turnRect D θ a`: the rectangle `a` turned by the angles `θ`.
* `Supplements.TurnedArcs.IsTurn o ξ a D θ η`: the rectangles `a j` are turned to rectangles which
  run through the framed points `ξ` as they should.
* `Supplements.TurnedArcs.IsGermClass o N ξ R A b a x`: the class of a germ of a relative framed
  link.
* `Supplements.TurnedArcs.IsTurned o N ξ R A b a z x`: the class of the rectangles `a` turned by
  `z` half turns in all.
-/

open scoped Manifold ContDiff
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

variable (I) in
/-- The maps `D (s, τ, ·)` of the manifold `W` into itself *push* it: they depend smoothly on all
variables, and the map of time `τ = 0` is the identity for every `s`. -/
structure IsPush (D : ℝ × ℝ × W → W) : Prop where
  /-- The maps depend smoothly on all variables. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞ D
  /-- The map of time `0` is the identity. -/
  zero : ∀ s x, D (s, 0, x) = x

/-- The rectangle `a` thickened by the push `D`: the point `(s, t, τ)` is sent to the point
`a (s, t)` pushed for the time `τ`. -/
def thicken (D : ℝ × ℝ × W → W) (a : ℝ × ℝ → W) (q : EuclideanSpace ℝ (Fin 3)) : W :=
  D (q 0, q 2, a (q 0, q 1))

/-- The rectangle `a` turned about its centre line by the angles `θ s`, in the direction of the push
`D`. -/
def turnRect (D : ℝ × ℝ × W → W) (θ : ℝ → ℝ) (a : ℝ × ℝ → W) (p : ℝ × ℝ) : W :=
  D (p.1, p.2 * Real.sin (θ p.1), a (p.1, p.2 * Real.cos (θ p.1)))

/-- A thickened rectangle is smooth at the points of the rectangle. -/
theorem contMDiffAt_thicken {D : ℝ × ℝ × W → W} (hD : IsPush I D) {a : ℝ × ℝ → W} {s : ℝ}
    (ha : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (s, 0)) :
    ContMDiffAt (𝓡 3) I ∞ (thicken D a) !₂[s, 0, 0] := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContMDiffAt (𝓡 3) I ∞ (fun q : EuclideanSpace ℝ (Fin 3) => a (q 0, q 1))
      !₂[s, 0, 0] :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (g := a)
      (f := fun q : EuclideanSpace ℝ (Fin 3) => ((q 0, q 1) : ℝ × ℝ)) _ (by simpa using ha)
      ((hp 0).prodMk (hp 1)).contMDiff.contMDiffAt
  exact hD.contMDiff.contMDiffAt.comp _ ((hp 0).contMDiff.contMDiffAt.prodMk
    ((hp 2).contMDiff.contMDiffAt.prodMk h1))

variable [IsManifold I ∞ W]

/-- The push `D` moves the rectangle `a` *to its positive side* at the parameter `s` of its centre
line: the rectangle thickened by the push preserves orientation there. -/
def IsPositiveAt (o : Manifold.Orientation I W) (D : ℝ × ℝ × W → W) (a : ℝ × ℝ → W) (s : ℝ) :
    Prop :=
  (Manifold.Orientation.euclidean 3).PreservesAt o (thicken D a) !₂[s, 0, 0]

/-- The rectangles `a j`, turned by the angles `θ j` in the direction of the pushes `D j`, run
through the framed points `ξ` as they should: the first end against the direction of a framed point,
the second along it.  The angles do not change on the collars of size `η`, where they are multiples
of `π`, and the pushes move the rectangles to their positive sides wherever the angle is not a
multiple of `π`. -/
structure IsTurn {k m : ℕ} (o : Manifold.Orientation I W) (ξ : Fin k → ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (D : Fin m → ℝ × ℝ × W → W) (θ : Fin m → ℝ → ℝ) (η : ℝ) : Prop where
  /-- The collars have positive size. -/
  pos : 0 < η
  /-- The collars are smaller than the halves of the rectangles. -/
  lt : η < 1 / 2
  /-- The maps `D j` are pushes. -/
  push : ∀ j, IsPush I (D j)
  /-- The angles depend smoothly on the parameter. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (θ j)
  /-- The angle does not change on the first collar. -/
  left : ∀ j, ∀ s ≤ η, θ j s = θ j 0
  /-- The angle does not change on the second collar. -/
  right : ∀ j, ∀ s, 1 - η ≤ s → θ j s = θ j 1
  /-- The angle on the first collar is a multiple of `π`. -/
  sin_left : ∀ j, Real.sin (θ j 0) = 0
  /-- The angle on the second collar is a multiple of `π`. -/
  sin_right : ∀ j, Real.sin (θ j 1) = 0
  /-- The rectangles are pushed to their positive sides. -/
  positive : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Real.sin (θ j s) ≠ 0 → IsPositiveAt o (D j) (a j) s
  /-- The turned rectangles run through the framed points as they should. -/
  ends : ∀ j, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1,
    a j (0, t * Real.cos (θ j 0)) = ξ i (-t) ∧ a j (1, t * Real.cos (θ j 1)) = ξ i' t
  /-- Every framed point is an end. -/
  surjective : ∀ i, ∃ j, a j (0, 0) = ξ i 0 ∨ a j (1, 0) = ξ i 0

/-- The numbers `c` and the functions `w j` are *widths*: they lie in `(0, 1]`, and the functions
are smooth and equal to `1` at the two ends. -/
structure IsWidth {m : ℕ} (c : ℝ) (w : Fin m → ℝ → ℝ) : Prop where
  /-- The width of the closed bands is positive. -/
  pos : 0 < c
  /-- The width of the closed bands is at most `1`. -/
  le_one : c ≤ 1
  /-- The widths of the rectangles are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (w j)
  /-- The widths of the rectangles are positive. -/
  width_pos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < w j s
  /-- The widths of the rectangles are at most `1`. -/
  width_le_one : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, w j s ≤ 1
  /-- The rectangles have full width at their ends. -/
  width_ends : ∀ j, w j 0 = 1 ∧ w j 1 = 1

variable [T2Space W]

/-- The element `x` of the skein module is the *class of the germ* of the relative framed link
`(b, a)`: the bands, made narrower, parametrise a relative framed link, and `x` is its class. -/
def IsGermClass {k n m : ℕ} (o : Manifold.Orientation I W) (N : Set W) (ξ : Fin k → ℝ → W)
    (R : Type*) [CommRing R] (A : Rˣ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (x : Directed.RelSkeinModule o N ξ R A) : Prop :=
  ∃ (c : ℝ) (w : Fin m → ℝ → ℝ), IsWidth c w ∧
    IsRelLinkParam I N ξ (thinBand c b) (narrowArc w a) ∧
    x = Directed.RelSkeinModule.mk o N ξ R A (bandSet (thinBand c b) ∪ arcSet (narrowArc w a))

/-- The element `x` of the skein module is the class of the closed bands `b` and the rectangles `a`
*turned by `z` half turns* in all: the rectangles `a j` can be turned, to rectangles which run
through the framed points `ξ` as they should, by angles which grow by `z π` in all from the first
ends to the second ends, and `x` is the class of the turned rectangles. -/
def IsTurned {k n m : ℕ} (o : Manifold.Orientation I W) (N : Set W) (ξ : Fin k → ℝ → W)
    (R : Type*) [CommRing R] (A : Rˣ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (z : ℤ)
    (x : Directed.RelSkeinModule o N ξ R A) : Prop :=
  ∃ (D : Fin m → ℝ × ℝ × W → W) (θ : Fin m → ℝ → ℝ) (η : ℝ), IsTurn o ξ a D θ η ∧
    ∑ j, (θ j 1 - θ j 0) = z * Real.pi ∧
    IsGermClass o N ξ R A b (fun j => turnRect (D j) (θ j) (a j)) x

end Supplements.TurnedArcs
