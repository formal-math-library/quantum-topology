/-
The stated skein algebra of a marked surface without boundary relations.
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Links5.Proofs.StatedTangle.BonahonWong
import Canon.Other.Proofs.Skein.QuantumTrace.Family

/-!
# The stated skein algebra of Bonahon and Wong of a marked surface

The quantum trace is defined on the algebra of stated tangles over the surface without its marked
points, modulo the Kauffman relations.  For tangles of framed curves this is the skein algebra
`Skein.CoarseStatedSkein` of tangles of bands over the same surface, with the opposite product.

## Main results

* `Links5.exists_bwSkeinEquiv`: the isomorphism.
-/

noncomputable section

open MulOpposite
open scoped Manifold ContDiff

namespace Links5

/-- The stated skein algebra of Bonahon and Wong of a marked surface is the skein algebra of stated
tangles of bands over the surface without its marked points, with the opposite product; the class of
a tangle of framed curves goes to that of its thickenings. -/
theorem exists_bwSkeinEquiv (S : Canon.MarkedSurface) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ e : S.BWSkein A ≃ₐ[R] (Skein.CoarseStatedSkein
        ((Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured) R A)ᵐᵒᵖ,
      ∀ (α : Canon.Skein.StatedTangle S.punctured)
        (T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured), Thickens α T →
        e (Canon.Skein.BWStatedSkein.mk S.puncturedOrientation A α) =
          op (Skein.CoarseStatedSkein.mk _ R A T) := by
  let o := Manifold.Orientation.ofOther S.puncturedOrientation
  have h : (Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured = o :=
    congrArg Manifold.Orientation.ofOther (Manifold.Orientation.toOther_restrictOpens
      (Manifold.Orientation.ofOther S.orientation) S.punctured)
  rw [h]
  exact ⟨bwStatedSkeinEquiv o R A, fun α T hT => bwStatedSkeinEquiv_mk (o := o) hT⟩

end Links5
