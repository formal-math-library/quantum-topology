/-
Oriented Dehn surgery on an oriented 3-manifold along a link with a tubular neighbourhood.
-/
import Canon.Knot.Tube
import Canon.Knot.Complement
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# Oriented Dehn surgery

Let `L` be a link in an oriented 3-manifold `Y` and let `T` be a tubular neighbourhood of `L`.
Dehn surgery removes the components of `L` and puts a circle back into each tube in another way:
the new manifold `M` contains a copy of the complement of `L`, and around the `i`-th new circle a
solid torus whose meridian discs are bounded by curves which, seen in `Y`, wind `p i` times around
the `i`-th component and `q i` times along it.  The orientation of `M` is the one which agrees
with that of `Y` on the complement of `L`.

## Main definitions

* `Knot.Tube.PreservesOrientation T oY`: the tube `T` is positively oriented in `(Y, oY)`.
* `Manifold3.IsOrientedDehnSurgery oY T p q oM`: the oriented manifold `(M, oM)` is obtained from
  `(Y, oY)` by surgery along the tube `T` with coefficients `p i / q i`.

The last one is a relation between oriented manifolds, not a construction.
-/

open scoped Manifold ContDiff

open Module

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {L : Knot.Link (𝓡 3) Y n}

/-- The tube `T` preserves orientation: each parametrization `T i : ℝ × ℂ → Y` of a solid torus
has invertible differential everywhere and carries the standard orientation of `ℝ × ℂ` (the
direction of the component, followed by the counterclockwise orientation of the meridian disc) to
the orientation `oY` of `Y`.

See more: standard textbooks
Convention: `ℝ × ℂ` carries the orientation of the ordered basis `(1, 0)`, `(0, 1)`, `(0, i)`: the direction along the component first, then the counterclockwise orientation of the meridian disc. -/
def PreservesOrientation (T : Knot.Tube L) (oY : Manifold.Orientation (𝓡 3) Y) : Prop :=
  ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
    oY (T i)

end Knot.Tube

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- `IsOrientedDehnSurgery oY T p q oM` says that the oriented manifold `(M, oM)` is obtained from
the oriented 3-manifold `(Y, oY)` by Dehn surgery along the link `L` with tubular neighbourhood
`T` and surgery coefficients `p i / q i`.

The manifold `M` has to be Hausdorff and the tube `T` has to preserve orientation.  The relation
asks for an open embedding `e` of the
complement of `L` into `M` and for maps `h i : ℝ × ℂ → M` which parametrize solid tori in `M`,
the first coordinate running along the core and the second one being the coordinate of a meridian
disc.  The map `e` and the maps `h i` are smooth and preserve orientation, where `ℝ × ℂ` carries
its standard orientation; the image of `e` and the solid tori cover `M`; and away from its core
the `i`-th solid torus is the image under `e` of the punctured tube around the `i`-th component
of `L`, with the two angular coordinates changed by an integral matrix of determinant one: for
some integers `r i` and `s i` with `s i * p i - q i * r i = 1`, the point
`h i (t, exp (u + θ * I))` is the image under `e` of the point
`T i (q i * θ + s i * t, exp (u + (p i * θ + r i * t) * I))`.

So the meridian `θ ↦ h i (t, exp (u + θ * I))` of the `i`-th new solid torus, which bounds a disc
in `M`, is the image of a curve on a torus around the `i`-th component that winds `p i` times
around the component, in the direction of the meridian of `T`, and `q i` times along it, in the
direction of the parallel of `T`.  The relation can hold only if `p i` and `q i` are coprime.  The
coefficient `1 / 0` gives `(Y, oY)` back, and the coefficient `0 / 1` is the surgery on the link
framed by the parallels of the tube `T`.

See more: kegel-legendrian-knot-complement p.4
See more: kegel-legendrian-knot-complement p.5
See more: lyubashenko-invariants-mcg p.52
Convention: the coefficient `p / q` refers to the meridian and the parallel of the tube `T`, which has to preserve orientation; pieces are glued along open collars: the link complement and open solid tori cover `M`, instead of the exterior and closed solid tori meeting in tori. -/
def IsOrientedDehnSurgery (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n}
    (T : Knot.Tube L) (p q : Fin n → ℤ) (oM : Manifold.Orientation I' M) : Prop :=
  T2Space M ∧ T.PreservesOrientation oY ∧
  ∃ (e : L.complement → M) (h : Fin n → ℝ × ℂ → M) (r s : Fin n → ℤ),
    Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 3) I' ∞ e ∧
    (∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oM e) ∧
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) I' ∞ (h i)) ∧
    (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oM (h i)) ∧
    (Set.range e ∪ ⋃ i, Set.range (h i)) = Set.univ ∧
    (∀ i, s i * p i - q i * r i = 1) ∧
    ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))

end Manifold3
