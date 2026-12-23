/-
The signature of a closed oriented manifold of dimension divisible by four, as an integer.
-/
import Canon.Manifold.Signature
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# The signature `sign M` of a closed manifold

A compact oriented manifold `M` of dimension `4k` without boundary has an intersection form on
its middle cohomology `H^{2k}(M)`, and the signature of that form is an integer `sign M`, the
signature of `M`.  `Manifold.IsSignature k o s` says that the integer `s` is a signature of the
manifold with orientation `o`, for some fundamental cycle; on a closed manifold of dimension
`4k` exactly one integer is (`Manifold.existsUnique_isSignature`), and this file names it.

## Main definition

* `Manifold.signature k o`: the signature of the closed `4k`-manifold with orientation `o`.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]

/-- The **signature** `sign W` of the closed manifold `W` of dimension `4k` with orientation
`o`: the integer that is the signature of the intersection form of `W`, the symmetric form
`(a, b) ↦ ⟨a ∪ b, [W]⟩` on the middle cohomology `H^{2k}(W)`, in the sense of
`Manifold.IsSignature`.  The manifold is of class `C¹`, Hausdorff, compact and without boundary,
and `o` orients its tangent spaces.  There is exactly one such integer: the definition carries
the proof, `Manifold.existsUnique_isSignature`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.87.
See more: Freed, Bordism: Old and New, Definition 11.14; Cohen, Bundles, Manifolds, and Homotopy;
Nicolaescu, Lectures on the Geometry of Manifolds
Convention: manifolds are of class `C¹`, an atlas that carries the orientation of tangent spaces, the differential-topology setting; real coefficients give the signature of the integral form on `H^{2k}(W; ℤ)` modulo torsion; the value is `0` if the dimension of `W` is not `4 * k`. -/
def signature [T2Space W] [CompactSpace W] [BoundarylessManifold J W] (k : ℕ)
    (o : Orientation J W) : ℤ :=
  if hE : finrank ℝ E = 2 * k + 2 * k then
    Exists.choose (ExistsUnique.exists (show ∃! s : ℤ, IsSignature k o s from
      existsUnique_isSignature hE o))
  else 0

end Manifold
