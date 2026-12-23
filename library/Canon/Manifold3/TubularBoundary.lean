/-
The boundary of a tubular (interval bundle) neighbourhood of a surface in a 3-manifold.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.Basic

/-!
# The boundary of a tubular neighbourhood of a surface

A surface `S` in a 3-manifold `M` has a neighbourhood that is a bundle over `S` with fibre an
interval, written `S × I` even when the bundle is twisted.  The part of its boundary made of the
end points of the fibres, written `∂(S × I)`, is a surface `D` that covers `S` twice.  If `S` is
two-sided, the neighbourhood is a product and `D` is two parallel copies of `S`.  If `S` is
one-sided, for instance a Möbius band in a solid torus, the bundle is twisted; over a connected
such `S` the surface `D` is connected, and in an orientable 3-manifold it is orientable whether
or not `S` is, which is why it is called the orientable double of `S`.

The neighbourhood is described as a mapping cylinder: it is swept by the segments that join each
point of `D` to the point of `S` below it, two segments ending at every point of `S`.  It is
tame: `D` also has a collar on the side away from the neighbourhood, so that `D` is bicollared in
`M`, as the boundary of a regular neighbourhood is, and cannot be a wild surface.

## Main definitions

* `Manifold3.IsTubularBoundary S D`: `D` is the boundary `∂(S × I)` of an interval bundle
  neighbourhood of `S`.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- `D` is the boundary `∂(S × I)` of a tubular neighbourhood of the subset `S` of the space `M`
(a surface in a 3-manifold): the neighbourhood is an interval bundle over `S`, possibly twisted,
and `D` consists of the end points of its fibres.

Precisely, there are a continuous involution `τ` of `D` without fixed points and a continuous
closed map `h : D × [0, 1] → M` with `h (x, 1) = x`, such that two points `h (x, s)` and
`h (y, t)` coincide exactly when `s = t` and either `x = y`, or `s = 0` and `y = τ x`; the points
`h (x, 0)` make up `S`; `D` is the frontier in `M` of the image of `h`, the neighbourhood; and
there is a closed embedding `g` of `D × [0, 1]` in `M` with `g (x, 0) = x`, the outer collar,
whose image meets the neighbourhood in `D` only and makes up with it a neighbourhood of `D`.
So `x ↦ h (x, 0)` maps `D` onto `S` with fibres the pairs `{x, τ x}`, the image of `h` is the union
of the segments `t ↦ h (x, t)`, which meet only at their end points on `S`, and all the points of
the segments but the ends in `D` are interior to the image in `M`.  In particular the image is a
neighbourhood of `S`, and in a manifold with boundary a segment over a point of `∂S` cannot leave
the boundary: the neighbourhood meets `∂M` in the fibres over `∂S`.  The outer collar excludes a frontier that
is wildly embedded from outside.

See more: kalfagianni-tran-knot-cabling p.5
Convention: the interval bundle neighbourhood is given in mapping cylinder form, by the segments from `D` to `S`; `∂(S × I)` is the frontier of the neighbourhood in `M`, so its part on `∂M` (the fibres over `∂S`) is not counted; neighbourhoods are tame, that is, `D` has a collar outside; that `τ ∘ τ = id` follows from the other conditions. -/
def IsTubularBoundary (S D : Set M) : Prop :=
  ∃ (τ : D → D) (h : D × unitInterval → M),
    Continuous τ ∧ (∀ x, τ x ≠ x) ∧ Continuous h ∧ IsClosedMap h ∧ (∀ x, h (x, 1) = x) ∧
    (∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))) ∧
    Set.range (fun x => h (x, 0)) = S ∧ frontier (Set.range h) = D ∧
    ∃ g : D × unitInterval → M, Continuous g ∧ IsClosedMap g ∧ Function.Injective g ∧
      (∀ x, g (x, 0) = x) ∧ Set.range g ∩ Set.range h = D ∧
      D ⊆ interior (Set.range g ∪ Set.range h)

end Manifold3
