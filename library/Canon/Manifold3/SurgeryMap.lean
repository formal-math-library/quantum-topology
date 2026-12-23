/-
Oriented Dehn surgery given by a map of the ambient manifold.
-/
import Canon.Manifold3.OrientedSurgery

/-!
# The map from a manifold to the result of a surgery on it

The relation `Manifold3.IsOrientedDehnSurgery` says that an oriented manifold `M` is obtained
from an oriented 3-manifold `Y` by Dehn surgery along a link `L`; it asks for an embedding of the
complement of `L` into `M`.  When something that lies in `Y` away from `L`, such as a graph or a
cohomology class, has to be carried to `M`, that embedding must be named.  Here it is named as
the restriction of a map defined on the whole of `Y`.

## Main definitions

* `Manifold3.IsSurgeryMap oY T p q oM g`: the map `g : Y → M`, restricted to the complement of
  `L`, exhibits `(M, oM)` as the result of the surgery on `(Y, oY)` along the tube `T` with
  coefficients `p i / q i`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- The map `g : Y → M` exhibits the oriented manifold `(M, oM)` as the result of Dehn surgery on
the oriented 3-manifold `(Y, oY)` along the link `L` with tubular neighbourhood `T` and surgery
coefficients `p i / q i`: the conditions of `Manifold3.IsOrientedDehnSurgery` hold with the
restriction of `g` to the complement of `L` as the embedding of the link complement, and the
new solid tori are embedded, which these conditions imply when `M` is a 3-manifold.

The manifold `M` is Hausdorff and the tube `T` preserves orientation.  The restriction of `g` to
the complement of `L` is a smooth open embedding into `M` which preserves orientation.  There
are maps `h i : ℝ × ℂ → M`, smooth and orientation-preserving, which parametrize solid tori in
`M`; the image of the complement of `L` and these solid tori cover `M`; and away from its core
the `i`-th solid torus is the image under `g` of the punctured tube around the `i`-th component
of `L`, with the two angular coordinates changed by an integral matrix of determinant one: for
some integers `r i` and `s i` with `s i * p i - q i * r i = 1`, the point
`h i (t, exp (u + θ * I))` is the image under `g` of the point
`T i (q i * θ + s i * t, exp (u + (p i * θ + r i * t) * I))`.  The new solid tori are embedded
and pairwise disjoint: two points of them with the same image lie in the same solid torus, have
the same disc coordinate, and their core coordinates differ by a multiple of `2π`; and their
cores `t ↦ h i (t, 0)` lie outside the image of the complement of `L`.  So `M` is the complement
of `L` with the solid tori glued in.

The values of `g` at the points of `L` play no role.  The coefficient `0 / 1` is the surgery on
the link framed by the parallels of the tube. -/
def IsSurgeryMap (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n}
    (T : Knot.Tube L) (p q : Fin n → ℤ) (oM : Manifold.Orientation I' M) (g : Y → M) : Prop :=
  T2Space M ∧ T.PreservesOrientation oY ∧
  ∃ (h : Fin n → ℝ × ℂ → M) (r s : Fin n → ℤ),
    Topology.IsOpenEmbedding (fun y : L.complement => g y) ∧
    ContMDiff (𝓡 3) I' ∞ (fun y : L.complement => g y) ∧
    (∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oM (fun y : L.complement => g y)) ∧
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) I' ∞ (h i)) ∧
    (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oM (h i)) ∧
    (Set.range (fun y : L.complement => g y) ∪ ⋃ i, Set.range (h i)) = Set.univ ∧
    (∀ i, s i * p i - q i * r i = 1) ∧
    (∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      g y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) ∧
    (∀ (i j : Fin n) (t t' : ℝ) (w w' : ℂ), h i (t, w) = h j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) ∧
    ∀ (i : Fin n) (t : ℝ), h i (t, 0) ∉ Set.range (fun y : L.complement => g y)

end Manifold3
