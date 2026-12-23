/-
Chord systems: loops of a surface made of chords of discs and of arcs outside the discs.
-/
import Canon.Lemmas.Surface.ChordPath
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.StandardHole
import Canon.FundamentalGroup.FreeLoop
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Chord systems on a surface

Let `W k` be charts of a space `S`, maps from the plane, and let each chart carry four points
`P k 0, …, P k 3` of the unit circle.  A *chord system* consists of arcs `ca k` from `W k (P k 2)`
to `W k (P k 0)` and `cb k` from `W k (P k 3)` to `W k (P k 1)` that run through planar points,
meet the closed unit discs of the charts only at their ends and are pairwise disjoint, such that
the loops made of the chord from `P k 0` to `P k 2` followed by `ca k`, and of the chord from
`P k 1` to `P k 3` followed by `cb k`, generate the abelianised fundamental group of `S`.

* `Surface.axisPoints`: the points `(-1, 0)`, `(0, 1)`, `(1, 0)`, `(0, -1)` of the unit circle.
* `Surface.chordLoopA`, `Surface.chordLoopB`: the two loops of the chart `W k`.
* `Surface.IsArcSystem`: the conditions on the arcs.
* `Surface.IsChordSystem`: an arc system whose loops generate the abelianised fundamental group.

For the standard surface of genus `g` cut by a half-space, `Surface.StandardCut.carrier g`:

* `Surface.StandardCut.holeCircle g k`: the boundary circle of the `k`-th hole;
* `Surface.StandardCut.sheetLoop δ hu hv`: the loop that runs along the lift to the upper sheet
  of a path `δ` of the cut holed disc and back along its lift to the lower sheet.
-/

open Metric Set

noncomputable section

namespace Surface

/-- The points `(-1, 0)`, `(0, 1)`, `(1, 0)`, `(0, -1)` of the unit circle of the plane, in this
order: the ends of the horizontal diameter have the indices `0` and `2`, those of the vertical
diameter the indices `1` and `3`. -/
def axisPoints : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![-EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 0 1,
    -EuclideanSpace.single 1 1]

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The loop based at `W k (P k 0)` that runs along the chord of the chart `W k` from `P k 0` to
`P k 2` and back along the arc `ca k`. -/
def chordLoopA (W : Fin g → EuclideanSpace ℝ (Fin 2) → S) (hW : ∀ k, Continuous (W k))
    (P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (k : Fin g) :
    Path (W k (P k 0)) (W k (P k 0)) :=
  (chordPath (W k) (hW k) (P k 0) (P k 2)).trans (ca k)

/-- The loop based at `W k (P k 1)` that runs along the chord of the chart `W k` from `P k 1` to
`P k 3` and back along the arc `cb k`. -/
def chordLoopB (W : Fin g → EuclideanSpace ℝ (Fin 2) → S) (hW : ∀ k, Continuous (W k))
    (P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))) (k : Fin g) :
    Path (W k (P k 1)) (W k (P k 1)) :=
  (chordPath (W k) (hW k) (P k 1) (P k 3)).trans (cb k)

/-- The arcs `ca k` and `cb k`, joining the images under the charts `W k` of the points `P k 2`
and `P k 0`, resp. `P k 3` and `P k 1`, form an *arc system*: they run through planar points,
they meet the images of the closed unit disc under the charts only at their ends, in their own
chart, and they are pairwise disjoint. -/
def IsArcSystem (W : Fin g → EuclideanSpace ℝ (Fin 2) → S)
    (P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))) :
    Prop :=
  (∀ k t, IsPlanarAt (ca k t)) ∧ (∀ k t, IsPlanarAt (cb k t)) ∧
    (∀ k l t, ca k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
    (∀ k l t, cb k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
    (∀ k l t t', ca k t ≠ cb l t') ∧
    ∀ k l, k ≠ l → ∀ t t', ca k t ≠ ca l t' ∧ cb k t ≠ cb l t'

/-- The arcs `ca k` and `cb k` form a *chord system* with the charts `W k` and the points
`P k i`: they form an arc system, and the loops made of a chord and an arc, carried to any base
point along any paths, generate the abelianised fundamental group of the space. -/
def IsChordSystem (W : Fin g → EuclideanSpace ℝ (Fin 2) → S) (hW : ∀ k, Continuous (W k))
    (P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))) :
    Prop :=
  IsArcSystem W P ca cb ∧
    ∀ (x₀ : S) (qa : ∀ k, Path x₀ (W k (P k 0))) (qb : ∀ k, Path x₀ (W k (P k 1))),
      Subgroup.closure
        (Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((qa k).trans
              ((chordLoopA W hW P ca k).trans (qa k).symm))))) ∪
          Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((qb k).trans
              ((chordLoopB W hW P cb k).trans (qb k).symm)))))) = ⊤

namespace StandardCut

open StandardModel

/-- The boundary circle of the `k`-th hole of the standard surface of genus `g`, as a closed
curve of the surface cut by the half-space `x ≤ level g`: it lies to the left of the cut. -/
def holeCircle (g : ℕ) (k : Fin g) : C(Circle, ↥(carrier g)) :=
  ⟨fun z => ⟨holeParam g k z, holeParam_mem g k z, by
    have h1 := centre_add_radius_lt_level k
    have h2 : (z : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (Circle.norm_coe z).le
    have h3 := holeRadius_pos k
    have h4 : (holeParam g k z) 0 = holeCentre g k + holeRadius g * (z : ℂ).re := rfl
    rw [h4]
    unfold holeCentre holeRadius at *
    nlinarith⟩,
    (continuous_holeParam g k).subtype_mk _⟩

/-- The loop of the cut surface that runs along the lift to the upper sheet of a path `δ` of the
cut holed disc and back along its lift to the lower sheet, for a path whose two ends lie on the
zero set of the profile, where the two sheets agree. -/
def sheetLoop {g : ℕ} {u v : ↥(disc g)} (δ : Path u v)
    (hu : profile g (u : ℂ).re (u : ℂ).im = 0) (hv : profile g (v : ℂ).re (v : ℂ).im = 0) :
    Path (sheetMap g 1 (by norm_num) u) (sheetMap g 1 (by norm_num) u) :=
  (δ.map (sheetMap g 1 (by norm_num)).continuous).trans
    ((δ.map (sheetMap g (-1) (by norm_num)).continuous).symm.cast
      (sheetMap_eq_of_profile_eq_zero hv) (sheetMap_eq_of_profile_eq_zero hu))

end StandardCut

end Surface
