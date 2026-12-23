/-
Spin structures on an oriented Riemannian manifold, as principal bundles for the spin group over
the bundle of positively oriented orthonormal frames.
-/
import Canon.Manifold.FrameBundle
import Canon.Topology.FiberBundle.RightPrincipal
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Spin structures as lifts of the oriented orthonormal frame bundle

Let `M` be a smooth manifold of dimension `n` with an orientation `o` and a Riemannian metric.
The positively oriented orthonormal frames of its tangent spaces form a space `P_SO(M)` over `M`,
on which the special orthogonal group acts from the right: the matrix `A` sends the frame
`(v₁, …, vₙ)` to the frame whose `j`-th vector is `∑ i, A i j • vᵢ`.  The spin group `Spin(n)`
maps to the special orthogonal group by `ρ`, an element `g` going to the rotation
`v ↦ g v g⁻¹` of `ℝⁿ`.

A spin structure on `M` is a principal `Spin(n)`-bundle `P → M` with a continuous map
`φ : P → P_SO(M)` over `M` such that `φ (p · g) = φ p · ρ g`.  Two of them are the same spin
structure when an isomorphism of principal bundles carries one map `φ` to the other.

## Main definitions

* `Manifold.OrientedOrthonormalFrameBundle o`: the space `P_SO(M)`.
* `Manifold.Orientation.SpinStructure.Pair o`: the pairs `(P, φ)`.
* `Manifold.Orientation.SpinStructure.Pair.proj ξ`: the projection of `P` to `M`.
* `Manifold.Orientation.SpinStructure.Pair.Equivalent ξ ξ'`: the pairs `ξ` and `ξ'` are the same
  spin structure.
* `Manifold.Orientation.SpinStructure o`: the spin structures of `M`, the classes of pairs.
* `Manifold.Orientation.SpinStructure.mk ξ`: the spin structure of the pair `ξ`.
-/

open scoped Manifold ContDiff
open Module MulOpposite InnerProductSpace Bundle

noncomputable section

universe u v

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The bundle `P_SO(M)` of positively oriented orthonormal frames of the manifold `M` with
orientation `o` and a Riemannian metric: the space of the positively oriented frames
`(x, (v₁, …, vₙ))` of `M`, `n` the dimension, whose vectors are orthonormal for the inner product
of the tangent space at `x`.  It is a subspace of the oriented frame bundle, so of `M × (TM)ⁿ`,
and has the subspace topology; its projection to `M` sends a frame to the point `x`. -/
abbrev OrientedOrthonormalFrameBundle (o : Orientation I M) : Type _ :=
  {p : OrientedFrameBundle o // Orthonormal ℝ p.vec}

namespace Orientation

/-- A pair `(P, φ)` giving a spin structure on the smooth manifold `M` of dimension `n` with
orientation `o` and a Riemannian metric.  Here `P = TotalSpace` is a space with a right action of
the spin group `Spin(n)`, written `op g • p` for `p · g`, and `φ = toFrame` is a continuous map
from `P` to the bundle `P_SO(M)` of positively oriented orthonormal frames of `M`.  The
projection of `P` to `M` sends `p` to the point at which the frame `φ p` is based, so that `φ`
lies over the identity of `M`, and this projection is a principal `Spin(n)`-bundle.  The map `φ`
satisfies `φ (p · g) = φ p · ρ g` for `p` in `P` and `g` in `Spin(n)`.  Here `ρ g` is the rotation
`v ↦ g v g⁻¹` of `ℝⁿ`, the image of `g` under the double covering `ρ` of the special orthogonal
group by the spin group, and a rotation `A` sends a frame `(v₁, …, vₙ)` to the frame whose `j`-th
vector is `∑ i, A i j • vᵢ`, where `A i j` is the `i`-th coordinate of `A eⱼ`: so the `j`-th
vector of `φ (p · g)` is the sum over `i` of the `i`-th coordinate of `g eⱼ g⁻¹` times the `i`-th
vector of `φ p`.  The dimension `n` is `finrank ℝ E`, for the model vector space `E` of `M`, and
`Spin(n)` is the spin group of `EuclideanSpace ℝ (Fin n)`.

Two pairs may be the same spin structure, see `SpinStructure.Pair.Equivalent`; the spin
structures of `M`, the classes of pairs, form the type `SpinStructure o`.

For `n = 0` the definition is kept as a default.  There the only frame at a point is the empty
one, which is positively oriented exactly where the orientation of `M` is the positive sign, and
the spin group is `{1, -1}`: a pair is a principal bundle for that group, and `M` has one only
if all its points have the positive sign.  If `E` has infinite dimension then `n = 0` as well,
and `M`, if not empty, has no frames and no pair.

See more: bohn-intro-sw-3-manifolds p.159
Convention: a term is one pair `(P, φ)`, Definition (D, 2.1); pairs up to sameness form `SpinStructure o`; `P → M` is the base point of `φ`; continuous, not smooth; boundary allowed; default for `n = 0`: a nonempty `M` has a pair only if `E = 0` and all points have sign `+`. -/
structure SpinStructure.Pair (o : Orientation I M)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] where
  /-- The total space `P` of the principal bundle. -/
  TotalSpace : Type u
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The right action of the spin group on the total space. -/
  [mulAction : MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ TotalSpace]
  /-- The map `φ` to the bundle of positively oriented orthonormal frames. -/
  toFrame : C(TotalSpace, OrientedOrthonormalFrameBundle o)
  /-- The projection of the total space to the manifold, the base point of `φ`, is a principal
  bundle for the spin group. -/
  isRightPrincipalBundle :
    IsRightPrincipalBundle (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      fun p : TotalSpace ↦ OrientedFrameBundle.proj (toFrame p).1
  /-- The map `φ` is equivariant: `φ (p · g) = φ p · ρ g`. -/
  toFrame_smul :
    ∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : TotalSpace) (j : Fin (finrank ℝ E)),
      (toFrame (op g • p)).1.1.2 j =
        ⟨(toFrame p).1.1.1, ∑ i, spinAd g (EuclideanSpace.single j 1) i • (toFrame p).1.vec i⟩

namespace SpinStructure.Pair

variable {o : Orientation I M} [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The topology of the total space of a pair. -/
instance instTopologicalSpaceTotalSpace (ξ : SpinStructure.Pair.{u} o) :
    TopologicalSpace ξ.TotalSpace :=
  ξ.topologicalSpace

/-- The right action of the spin group on the total space of a pair. -/
instance instMulActionTotalSpace (ξ : SpinStructure.Pair.{u} o) :
    MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ ξ.TotalSpace :=
  ξ.mulAction

/-- The projection of the total space of a pair to the manifold: a point `p` goes to the point
of `M` at which the frame `φ p` is based. -/
def proj (ξ : SpinStructure.Pair.{u} o) (p : ξ.TotalSpace) : M :=
  OrientedFrameBundle.proj (ξ.toFrame p).1

/-- The pairs `ξ = (P, φ)` and `ξ' = (P', φ')` on the oriented Riemannian manifold `M` are the
same spin structure: there is an isomorphism `ψ : P → P'` of principal `Spin(n)`-bundles, that
is, a homeomorphism of the total spaces over the identity of `M` with `ψ (p · g) = ψ p · g` for
all `p` in `P` and `g` in `Spin(n)`, such that `φ' ∘ ψ = φ`.  The total spaces may lie in
different universes. -/
def Equivalent (ξ : SpinStructure.Pair.{u} o) (ξ' : SpinStructure.Pair.{v} o) : Prop :=
  ∃ ψ : ξ.TotalSpace ≃ₜ ξ'.TotalSpace, (∀ p, ξ'.proj (ψ p) = ξ.proj p) ∧
    (∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace),
      ψ (op g • p) = op g • ψ p) ∧ ∀ p, ξ'.toFrame (ψ p) = ξ.toFrame p

end SpinStructure.Pair

variable {o : Orientation I M} [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (o) in
/-- The **spin structures** on the smooth manifold `M` of dimension `n` with orientation `o` and a
Riemannian metric.  A spin structure is given by a pair `(P, φ)`, a term of
`SpinStructure.Pair o`: a principal `Spin(n)`-bundle `P → M` with a continuous map `φ` from `P`
to the bundle `P_SO(M)` of positively oriented orthonormal frames of `M`, over the identity of
`M`, such that `φ (p · g) = φ p · ρ g`, where `ρ` is the double covering of the special orthogonal
group by the spin group.  Two pairs `(P, φ)` and `(P', φ')` are the same spin structure when some
isomorphism `ψ : P → P'` of principal `Spin(n)`-bundles satisfies `φ' ∘ ψ = φ`; this is the
relation `SpinStructure.Pair.Equivalent`.  So a spin structure is a class of pairs, and this type
is the quotient of the type of pairs by that relation; `SpinStructure.mk ξ` is the spin structure
of the pair `ξ`.

The source takes `n ≥ 1`; for `n = 0` the definition is kept as a default: a nonempty `M` has a
spin structure only if `E` is zero and all points of `M` have the positive sign.  The total
spaces of the pairs lie in one universe `u`, to be taken at least as large as that of `M`: the
projection of a pair is onto `M`.

See more: fnop-foundations-four-manifolds p.58
Convention: a spin structure is a class of pairs `(P, φ)` under the source's sameness; `P → M` is the base point of `φ`; continuous, not smooth; `P` in one universe; boundary allowed; default outside the source's `n ≥ 1`: if `n = 0`, a nonempty `M` has a pair only if `E = 0` and all points have sign `+`. -/
def SpinStructure : Type _ :=
  Quot fun ξ ξ' : SpinStructure.Pair.{u} o ↦ ξ.Equivalent ξ'

/-- The spin structure of the pair `ξ = (P, φ)`: the class of `ξ`. -/
def SpinStructure.mk (ξ : SpinStructure.Pair.{u} o) : SpinStructure.{u} o :=
  Quot.mk _ ξ

end Orientation

end Manifold
