/-
Framings of an oriented 3-manifold given by singular chains of its oriented frame bundle.
-/
import Canon.Manifold.FrameBundle
import Canon.Manifold.FundamentalCycle

/-!
# Framings of a 3-manifold by singular chains

Let `M` be an oriented 3-manifold, `F(TM)` the bundle of its positively oriented frames and
`π : F(TM) → M` the projection.  A framing of `M`, in the sense of singular chains, is an integral
singular 3-chain `a` of `F(TM)` whose boundary is carried by the part of `F(TM)` over `∂M` and
whose image `π_* a` represents the fundamental class of `M` in `H_3(M, ∂M; ℤ)`.  A section of
`F(TM)` gives such a chain, the image of a fundamental cycle of `M` under the section.  Two
framings are equivalent when their difference is the boundary of a 4-chain of `F(TM)`; they then
have the same boundary.  A framed 3-manifold, in this sense, is an oriented 3-manifold with a
class of framings.

## Main definitions

* `Manifold.SingularFraming o`: the classes of framings of the manifold with orientation `o`.

Its helpers, in the namespace `Manifold.SingularFraming`:

* `IsFramingChain o a`: the 3-chain `a` of the oriented frame bundle is a framing.
* `Equivalent a b`: the 3-chains `a` and `b` differ by the boundary of a 4-chain.
-/

open scoped Manifold
open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace SingularFraming

/-- The integral singular 3-chain `a` of the oriented frame bundle `F(TM)` of the manifold `M`
with orientation `o` is a framing of `M`: the boundary of `a` is carried by the frames at the
boundary points of `M`, and the image of `a` in `M` under the projection of the frame bundle is a
fundamental cycle of `M` for `o`, a chain which represents the fundamental class of `M` in
`H_3(M, ∂M; ℤ)`. -/
def IsFramingChain (o : Orientation I M) (a : singularChain (OrientedFrameBundle o) 3) : Prop :=
  singularChainBoundary (OrientedFrameBundle o) 3 a ∈
      singularChainsIn (OrientedFrameBundle o) (OrientedFrameBundle.proj ⁻¹' I.boundary M) 2 ∧
    IsFundamentalCycle o (Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom (OrientedFrameBundle.proj (o := o)))).app (op ⦋3⦌)) a)

/-- The singular 3-chains `a` and `b` of the oriented frame bundle differ by a boundary: there is
a singular 4-chain `c` of the frame bundle with `∂c = a - b`. -/
def Equivalent {o : Orientation I M} (a b : singularChain (OrientedFrameBundle o) 3) : Prop :=
  ∃ c : singularChain (OrientedFrameBundle o) 4,
    singularChainBoundary (OrientedFrameBundle o) 4 c = a - b

end SingularFraming

/-- The **framings** of the 3-manifold `M` with orientation `o`, given by singular chains and
taken up to equivalence.  Let `F(TM)` be the bundle of positively oriented frames of the tangent
bundle of `M`, with projection `π : F(TM) → M`, and let all chains have integer coefficients.  A
framing of `M` is a singular 3-chain `a` of `F(TM)` whose boundary `∂a` is carried by the part
`∂F(TM)` of the frame bundle over the boundary of `M`, and whose image `π_* a` is a relative
cycle which represents the fundamental class of `M` in `H_3(M, ∂M; ℤ)`
(`Manifold.SingularFraming.IsFramingChain`).  Two framings `a` and `b` are equivalent when
`a - b = ∂c` for a singular 4-chain `c` of `F(TM)` (`Manifold.SingularFraming.Equivalent`); then
`∂a = ∂b`, and `a - b` is a cycle which bounds.  An element of this type is an equivalence class
of framings, and a framed 3-manifold is an oriented 3-manifold together with such a class.

The image under a section of `F(TM)` of a fundamental cycle of `M` is a framing, and so is the
sum of a framing and a boundary, which is equivalent to it.

See more: standard textbooks
Convention: M need not be compact and may have corners, with a C^1 atlas; without a fundamental cycle (for instance if M is not compact, or not of dimension 3) there is no framing and the type is empty. Frames are positively oriented bases of the tangent spaces, Manifold.OrientedFrameBundle. -/
def SingularFraming (o : Orientation I M) : Type u :=
  Quot fun a b : {a : singularChain (OrientedFrameBundle o) 3 //
      SingularFraming.IsFramingChain o a} =>
    SingularFraming.Equivalent a.1 b.1

end Manifold
