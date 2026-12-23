/-
The Rokhlin invariant of a closed 3-manifold with a spin structure.
-/
import Canon.Manifold.SpinBoundary
import Canon.Manifold.Signature
import Canon.Manifold3.HomologySphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Data.ZMod.Basic

/-!
# The Rokhlin invariant

A closed connected oriented 3-manifold `M` with a spin structure `σ` is the spin boundary of a
smooth compact 4-manifold `W` with a spin structure, and by Rokhlin's theorem the signature of
`W` taken modulo `16` does not depend on `W`.  This class is the Rokhlin invariant `μ(M, σ)`.
For an integral homology sphere there is only one spin structure, the signature of `W` is
divisible by `8`, and the Rokhlin invariant of `M` is the class of `signature / 8` modulo `2`.

Neither the existence of `W` nor the independence of the signature is proved here, so both
invariants are given as relations between the manifold and a residue class.  Each is stated
directly through the bounding 4-manifold; the invariant modulo `2` of an integral homology
sphere is the class of `k` exactly when some spin structure has the invariant `8 k` modulo `16`
(`Manifold3.isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant` in the tests).

## Main definitions

* `Manifold3.IsRokhlinInvariant σ m`: the class `m` modulo `16` is the Rokhlin invariant of the
  3-manifold with spin structure `σ`.
* `Manifold3.IsRokhlinInvariantMod2 o c`: the class `c` modulo `2` is the Rokhlin invariant of
  the integral homology sphere with orientation `o`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The class `m` modulo `16` is the **Rokhlin invariant** `μ(M, σ)` of the connected
3-manifold `M` with orientation `o` and spin structure `σ`: there is a smooth compact connected
oriented 4-manifold `W` with a spin structure `τ` whose spin boundary is `(M, σ)`, by a smooth
map `j : M → W`, such that `m` is the class of the signature of `W`.

Here `W` is a Hausdorff space with a smooth atlas modelled on the closed half-space of
dimension four, the spin boundary is `Manifold.SpinStructureB.IsBoundaryOf`, so `M` has the
boundary orientation by the rule outward normal first, and the signature is
`Manifold.IsSignature`.

See more: ohtsuki-problems-invariants p.142
See more: klug-arf-proper-link p.28
Convention: `M` is connected, a hypothesis of the definition, and `W` is taken connected; a relation, since the existence of `W` and Rokhlin's theorem that its signature modulo `16` depends only on `(M, σ)` are not part of the definition; the underlying type of `W` is in the lowest universe. -/
def IsRokhlinInvariant [ConnectedSpace M] {o : Manifold.Orientation I M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀) (m : ZMod 16) :
    Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
    (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : ConnectedSpace W) (oW : Manifold.Orientation (𝓡∂ 4) W)
    (j : M → W) (F : C(Manifold.OrientedFrameBundle o, Manifold.OrientedFrameBundle oW))
    (τ : Manifold.SpinStructureB oW (F p₀)) (s : ℤ),
    T2Space W ∧ CompactSpace W ∧ ContMDiff I (𝓡∂ 4) ∞ j ∧
      σ.IsBoundaryOf j F τ ∧ Manifold.IsSignature 1 oW s ∧ m = (s : ZMod 16)

/-- The class `c` modulo `2` is the **Rokhlin invariant** `μ(M)` of the integral homology sphere
`M` with orientation `o`: `M` is an integral homology 3-sphere, and there are a smooth compact
connected oriented 4-manifold `W` with a spin structure `τ` and boundary `M`, by a smooth map
`j : M → W`, and an integer `k` of class `c` such that the signature of `W` is `8 * k`.  In other
words `c` is the class modulo `2` of one eighth of the signature of a smooth compact spin
4-manifold with boundary `M`.

That `M` is the boundary of `W` is said with the spin boundary
`Manifold.SpinStructureB.IsBoundaryOf`: some spin structure `σ` of `M`, at some base frame, is
induced by `τ` along a map of frame bundles that puts an outward normal first, so that `o` is the
boundary orientation of `W`.  The signature is `Manifold.IsSignature`.

See more: fnop-foundations-four-manifolds p.78
See more: meilhan-borromean-casson p.2
See more: habiro-unified-wrt p.44
Convention: a relation: that such a 4-manifold exists, that its signature is divisible by `8` and that the eighth modulo `2` is the same for all of them is not part of the definition; `W` is connected, with underlying type in the lowest universe; a manifold that is not an integral homology sphere has no such invariant. -/
def IsRokhlinInvariantMod2 (o : Manifold.Orientation I M) (c : ZMod 2) : Prop :=
  IsIntegralHomologySphere I M ∧
    ∃ (_ : ConnectedSpace M) (p₀ : Manifold.OrientedFrameBundle o)
      (σ : Manifold.SpinStructureB o p₀)
      (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : ConnectedSpace W) (oW : Manifold.Orientation (𝓡∂ 4) W)
      (j : M → W) (F : C(Manifold.OrientedFrameBundle o, Manifold.OrientedFrameBundle oW))
      (τ : Manifold.SpinStructureB oW (F p₀)) (k : ℤ),
      T2Space W ∧ CompactSpace W ∧ ContMDiff I (𝓡∂ 4) ∞ j ∧
        σ.IsBoundaryOf j F τ ∧ Manifold.IsSignature 1 oW (8 * k) ∧ c = (k : ZMod 2)

end Manifold3
