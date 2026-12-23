/-
Double coverings branched along a one-dimensional subset, as a relation between a map and a set.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Double branched covers

A double covering of a three-dimensional space `X` branched along a one-dimensional subset `B`
(for instance the three-sphere and a link in it) is a map `p : M → X` which is an ordinary
two-sheeted covering away from `B` and which, near every point of `B`, looks like the map of
`ℂ × ℝ` that doubles the angle around the axis `z = 0`: with the plane `ℂ` in polar coordinates
`(r, θ)`, the map `((r, θ), t) ↦ ((r, 2θ), t)`.  A point of `B` then has one preimage, every
other point of `X` has two, and going once round `B` exchanges the two sheets.

## Main definitions

* `Manifold3.angleDoubling`: the model map `((r, θ), t) ↦ ((r, 2θ), t)` of `ℂ × ℝ`.
* `Manifold3.IsDoubleBranchedCover p B`: the map `p` is a double covering branched along `B`.

This is a relation, not a construction: a statement about the double branched cover of a link
`L` in the three-sphere quantifies over all maps `p` into the sphere with
`IsDoubleBranchedCover p L.carrier`.
-/

namespace Manifold3

/-- The map of `ℂ × ℝ` to itself that doubles the angle around the axis `z = 0`: with the plane
`ℂ` in polar coordinates `(r, θ)` it is `((r, θ), t) ↦ ((r, 2θ), t)`, so that a point `(z, t)`
goes to `(|z| exp (2 i arg z), t)`.  It is two-to-one away from the axis and one-to-one on the
axis. -/
noncomputable def angleDoubling (q : ℂ × ℝ) : ℂ × ℝ :=
  ((‖q.1‖ : ℂ) * Complex.exp ((2 * Complex.arg q.1 : ℝ) * Complex.I), q.2)

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The map `p : M → X` is a **double covering branched along** the subset `B` of `X`.

* Away from `B` it is a two-sheeted covering: every `x ∉ B` has an open neighbourhood `U` whose
  preimage is open and homeomorphic to `U × {0, 1}`, compatibly with `p`.
* Along `B` it is modelled on `angleDoubling`, the map `((r, θ), t) ↦ ((r, 2θ), t)` of `ℂ × ℝ`:
  every `b ∈ B` has an open neighbourhood `U` with a homeomorphism `e'` from `U` onto an open set
  `V'` of `ℂ × ℝ` and a homeomorphism `e` from the whole of `p ⁻¹' U` onto the whole of
  `angleDoubling ⁻¹' V'`, such that `e' ∘ p = angleDoubling ∘ e` and such that the points of `B`
  in `U` are exactly those sent by `e'` to the axis `z = 0`.

So `X` is three-dimensional near `B` and `B` is locally a line in it.  In the sources `X` is the
three-sphere, `B` is a knot or a link in it and `M` is written `M_{2,L}`, `Σ_2(K)` or `Σ(L)`.
Only topological spaces are assumed, and `B` may be empty (then `p` is a two-sheeted covering).

See more: clay-rolfsen-ordered-groups p.65
Convention: only the case `n = 2` of the source's maps `(r, θ) ↦ (r, nθ)`, and as a relation between a map and its branch set: the map of the solid torus is the local model, its circle coordinate read as a real one. -/
def IsDoubleBranchedCover (p : M → X) (B : Set X) : Prop :=
  (∀ x ∉ B, IsEvenlyCovered p x (Fin 2)) ∧
    ∀ b ∈ B, ∃ (e : OpenPartialHomeomorph M (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧ e.target = angleDoubling ⁻¹' e'.target ∧
        (∀ y ∈ e.source, e' (p y) = angleDoubling (e y)) ∧
          ∀ x ∈ e'.source, x ∈ B ↔ (e' x).fst = 0

end Manifold3
