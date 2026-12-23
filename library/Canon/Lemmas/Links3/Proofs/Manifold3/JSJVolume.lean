import Canon.Bridge.Proofs.JSJ.Decompositions
import Canon.Bridge.Proofs.Manifold.Orientable

/-!
# The total hyperbolic volume of a torus decomposition

A number that the proofs call a total hyperbolic volume of a connected orientable three-manifold
without boundary is the official volume of its torus decomposition. In particular the manifold has
at most one such number, whichever minimal decomposition computes it.

## Main results

* `Published3.Links.jsjVolume_eq_ofReal`
* `Published3.Links.hasJSJVolume_unique`
-/

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] [ConnectedSpace M]

/-- If a connected orientable three-manifold without boundary has total hyperbolic volume `v` along
some minimal decomposition into Seifert fibred and hyperbolic pieces, then `v` is the official
volume of its torus decomposition. -/
theorem jsjVolume_eq_ofReal (hM : Manifold3.IsOrientableManifold M)
    (hb : TopManifold.boundary 3 M = ∅) {v : ℝ} (h : Canon.HasJSJVolume M v) :
    Manifold3.jsjVolume M = ENNReal.ofReal v := by
  have hM' : Canon.IsOrientableManifold 3 M := by
    obtain ⟨_, _, _, _, ho⟩ := hM
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace ho
  have := hM.1
  exact Manifold3.jsjVolume_eq_of_hasJSJVolume h (.ofOther hM'.1) hb hM' hM

/-- A connected orientable three-manifold without boundary has at most one total hyperbolic
volume. -/
theorem hasJSJVolume_unique (hM : Manifold3.IsOrientableManifold M)
    (hb : TopManifold.boundary 3 M = ∅) {v w : ℝ} (h : Canon.HasJSJVolume M v)
    (h' : Canon.HasJSJVolume M w) : v = w :=
  (ENNReal.ofReal_eq_ofReal_iff h.nonneg h'.nonneg).1 <|
    (jsjVolume_eq_ofReal hM hb h).symm.trans (jsjVolume_eq_ofReal hM hb h')

end Published3.Links
