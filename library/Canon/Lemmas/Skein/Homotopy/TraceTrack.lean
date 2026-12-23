/-
Homotopy classes of the images of paths of a simply connected space.
-/
import Canon.Lemmas.Skein.Homotopy.TraceLoopValue
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Tracks: images of paths of a simply connected space

Let `F : Y → X` be a continuous map from a simply connected space, for instance a curve
`ℝ → X` or a chart `ℝ³ → X`.  The image under `F` of a path of `Y` from `a` to `b` has a homotopy
class in `X` that depends only on `a` and `b`; this file calls it the *track*
`Path.Homotopic.Quotient.track F a b`.  Tracks compose, and a track of a curve which runs inside
the image of a chart is a track of the chart.  The end points of a track are named, with proofs
that they are the images of `a` and `b`, so that tracks of different maps can be composed without
casts.

## Main definitions and results

* `Path.push`: the image of a path, with named end points.
* `Path.Homotopic.Quotient.track`: the class of the image of any path between two points.
* `Path.Homotopic.Quotient.track_eq_mk`, `track_trans`, `track_symm`, `track_self`,
  `track_eq_track`: the calculus of tracks.
-/

open unitInterval

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Path

/-- The image of the path `γ` under the continuous map `F`, as a path between two named points
`x` and `y` which are the images of the end points of `γ`. -/
def push {a b : Y} (γ : Path a b) (F : C(Y, X)) {x y : X} (hx : F a = x) (hy : F b = y) :
    Path x y :=
  (γ.map F.continuous).cast hx.symm hy.symm

@[simp]
theorem push_apply {a b : Y} (γ : Path a b) (F : C(Y, X)) {x y : X} (hx : F a = x)
    (hy : F b = y) (t : I) : γ.push F hx hy t = F (γ t) :=
  rfl

/-- The image of a path sweeps out the image of the set swept out by the path. -/
theorem range_push {a b : Y} (γ : Path a b) (F : C(Y, X)) {x y : X} (hx : F a = x)
    (hy : F b = y) : Set.range (γ.push F hx hy) = F '' Set.range γ := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨γ t, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩

/-- The image of an injective path under a map that is injective on the set swept out by the
path is an injective path. -/
theorem push_injective {a b : Y} {γ : Path a b} (hγ : Function.Injective γ) {F : C(Y, X)}
    (hF : Set.InjOn F (Set.range γ)) {x y : X} (hx : F a = x) (hy : F b = y) :
    Function.Injective (γ.push F hx hy) := fun s t h =>
  hγ (hF ⟨s, rfl⟩ ⟨t, rfl⟩ h)

/-- The image of the reversed path is the reversed image. -/
theorem push_symm {a b : Y} (γ : Path a b) (F : C(Y, X)) {x y : X} (hx : F a = x)
    (hy : F b = y) : γ.symm.push F hy hx = (γ.push F hx hy).symm :=
  rfl

end Path

namespace Path.Homotopic.Quotient

/-- The track of the continuous map `F : Y → X` from `a` to `b`: the homotopy class of the image
under `F` of a path from `a` to `b` in the path-connected space `Y`, as a class of paths between
two named points `x` and `y` which are the images of `a` and `b`.  If `Y` is simply connected,
this is the class of the image of every path from `a` to `b`
(`Path.Homotopic.Quotient.track_eq_mk`). -/
noncomputable def track [PathConnectedSpace Y] (F : C(Y, X)) (a b : Y) {x y : X} (hx : F a = x)
    (hy : F b = y) : Path.Homotopic.Quotient x y :=
  mk ((PathConnectedSpace.somePath a b).push F hx hy)

variable [SimplyConnectedSpace Y]

/-- The track of a map from a simply connected space is the class of every path that is the image
of a path between the two points. -/
theorem track_eq_mk (F : C(Y, X)) {a b : Y} {x y : X} (hx : F a = x) (hy : F b = y)
    (γ : Path a b) (p : Path x y) (h : ∀ t, p t = F (γ t)) : track F a b hx hy = mk p := by
  subst hx hy
  have hp : p = γ.map F.continuous := by
    ext t
    exact h t
  rw [hp]
  exact Quotient.sound
    (Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic _ _) F)

/-- The class of the image of a path of a simply connected space is the track between its end
points. -/
theorem mk_push (F : C(Y, X)) {a b : Y} {x y : X} (hx : F a = x) (hy : F b = y)
    (γ : Path a b) : mk (γ.push F hx hy) = track F a b hx hy :=
  (track_eq_mk F hx hy γ _ fun _ => rfl).symm

/-- Tracks compose: the track from `a` to `b` followed by the track from `b` to `c` is the track
from `a` to `c`. -/
@[simp]
theorem track_trans (F : C(Y, X)) {a b c : Y} {x y z : X} (hx : F a = x) (hy : F b = y)
    (hz : F c = z) : (track F a b hx hy).trans (track F b c hy hz) = track F a c hx hz := by
  subst hx hy hz
  rw [track_eq_mk F rfl rfl ((PathConnectedSpace.somePath a b).trans
    (PathConnectedSpace.somePath b c)) (((PathConnectedSpace.somePath a b).map F.continuous).trans
      ((PathConnectedSpace.somePath b c).map F.continuous)) fun t => by
        rw [← Path.map_trans]; rfl]
  rfl

/-- Tracks compose, with a further class on the right. -/
@[simp]
theorem track_trans_assoc (F : C(Y, X)) {a b c : Y} {x y z w : X} (hx : F a = x) (hy : F b = y)
    (hz : F c = z) (q : Path.Homotopic.Quotient z w) :
    (track F a b hx hy).trans ((track F b c hy hz).trans q) = (track F a c hx hz).trans q := by
  rw [← trans_assoc, track_trans]

/-- The track from a point to itself is the class of the constant path. -/
@[simp]
theorem track_self (F : C(Y, X)) {a : Y} {x : X} (hx : F a = x) :
    track F a a hx hx = refl x :=
  track_eq_mk F hx hx (Path.refl a) (Path.refl x) fun _ => hx.symm

/-- The reverse of the track from `a` to `b` is the track from `b` to `a`. -/
@[simp]
theorem track_symm (F : C(Y, X)) {a b : Y} {x y : X} (hx : F a = x) (hy : F b = y) :
    (track F a b hx hy).symm = track F b a hy hx := by
  rw [← mk_push F hx hy (PathConnectedSpace.somePath a b), ← mk_symm, ← Path.push_symm, mk_push]

/-- Two maps from simply connected spaces have the same track between the end points of two
paths along which they agree: a curve that runs inside a chart has the track of the chart. -/
theorem track_eq_track [SimplyConnectedSpace Z] (F : C(Y, X)) (G : C(Z, X)) {a b : Y}
    {a' b' : Z} {x y : X} (hx : F a = x) (hy : F b = y) (hx' : G a' = x) (hy' : G b' = y)
    (γ : Path a b) (γ' : Path a' b') (h : ∀ t, F (γ t) = G (γ' t)) :
    track F a b hx hy = track G a' b' hx' hy' := by
  rw [← mk_push F hx hy γ]
  exact (track_eq_mk G hx' hy' γ' _ fun t => h t).symm

end Path.Homotopic.Quotient
