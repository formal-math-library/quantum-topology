/-
The Conley–Zehnder index of a path of plane linear maps.
-/
import Canon.GoldmanTuraev.Operations

/-!
# The Conley–Zehnder index in dimension two

A path `Φ` of linear maps of the plane that starts at the identity turns each direction `v` by
some number of turns.  When the determinants are positive these numbers form an interval of
length below one half, and the Conley–Zehnder index records where this interval lies among the
integers.  The linearised Reeb flow along a closed orbit, written in a frame of the contact
planes, is such a path.

## Main definitions

* `Manifold3.turns Φ T v`: the turns of `t ↦ Φ t v` for `t` from `0` to `T`.
* `Manifold3.conleyZehnderIndex Φ T`: the Conley–Zehnder index.
-/

open Set

noncomputable section

namespace Manifold3

/-- The number of turns that the vector `Φ t v` of the plane makes as `t` runs from `0` to `T`:
the change of a continuous argument, divided by `2π`. -/
def turns (Φ : ℝ → ℂ →L[ℝ] ℂ) (T : ℝ) (v : ℂ) : ℝ :=
  GoldmanTuraev.rotationNumber (fun t => !₂[(Φ t v).re, (Φ t v).im]) 0 T

/-- The **Conley–Zehnder index** of a path `Φ` of linear maps of the plane on `[0, T]` from the
identity: with `S` the set of the turns of all unit vectors it is `⌊inf S⌋ + ⌈sup S⌉`.  For a
nondegenerate path this is `2k` if some vector turns exactly `k` times and `2k + 1` if all turns
lie strictly between `k` and `k + 1`.

See more: Hofer–Wysocki–Zehnder, Properties of pseudo-holomorphic curves in symplectisations II, §3
See more: standard textbooks
Convention: the plane is `ℂ` with anticlockwise turns positive; the path is a linearised flow, so continuous of positive determinant with determinant `1` and no eigenvalue `1` at `T`, and on other paths the same formula is kept as a value without meaning. -/
def conleyZehnderIndex (Φ : ℝ → ℂ →L[ℝ] ℂ) (T : ℝ) : ℤ :=
  ⌊sInf (turns Φ T '' Metric.sphere 0 1)⌋ + ⌈sSup (turns Φ T '' Metric.sphere 0 1)⌉

end Manifold3

end
