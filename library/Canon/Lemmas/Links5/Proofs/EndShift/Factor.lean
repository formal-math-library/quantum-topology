/-
The slide of the ends of links factors through the skein algebra of marked tangles.
-/
import Canon.Bridge.Proofs.Manifold.PuncturedOrientation
import Canon.Lemmas.Links5.Proofs.EndShift.Existence
import Canon.Lemmas.Links5.Proofs.EndShift.ShiftHom
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Relators

/-!
# The slide of the ends of links on the skein algebra of marked tangles

The homomorphism that slides the ends of links off the marked points, with values in the reduced
stated skein algebra, factors through the map from the skein algebra of links to that of marked
tangles: the ends of tangles can be moved as well.

## Main results

* `Links5.exists_statedSkeinHom`: the stated skein algebra of bands maps to the reduced one of
  framed curves.
* `Links5.exists_algHom_apply_eq_shiftHom`: the slide of links on the skein algebra of tangles.
-/

open scoped Manifold ContDiff
open Canon Canon.MarkedSurface Published5 Published5.EndShift

noncomputable section

namespace Links5

variable {S : Canon.MarkedSurface} {R : Type*} [CommRing R]

/-- The stated skein algebra of bands maps to the reduced one of framed curves, over the
orientation that the punctured surface has as an open subset. -/
theorem exists_statedSkeinHom (S : Canon.MarkedSurface) (v : Rˣ) :
    ∃ π : Skein.StatedSkein
        ((Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured) R v →ₐ[R]
          Canon.Skein.ReducedStatedSkeinAlgebra S v,
      ∀ α T, Thickens α T → π (Skein.StatedSkein.mk _ R v T) =
        Canon.Skein.ReducedStatedSkeinAlgebra.mk S v α := by
  rw [S.restrictOpens_punctured]
  have h := hasSameRelations (Manifold.Orientation.ofOther S.puncturedOrientation) v
  exact ⟨(Canon.Skein.ReducedStatedSkeinAlgebra.quotientMap S v).comp (statedSkeinEquiv h).toAlgHom,
    fun _ _ hT => congrArg (Canon.Skein.ReducedStatedSkeinAlgebra.quotientMap S v)
      (statedSkeinEquiv_mk h hT)⟩

/-- **The slide of links on the skein algebra of tangles.**  The homomorphism that slides the ends
of links off the marked points is that of links to tangles followed by a homomorphism, which moves
the ends of tangles. -/
theorem exists_algHom_apply_eq_shiftHom (B : ShiftBoxes S) (hS : S.BoundaryMarked) (v : Rˣ)
    {ψ : MullerAlgebra S R v →ₐ[R] Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R (v ^ 2)}
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hS (Manifold.Orientation.ofOther S.orientation) v L) :
    ∃ g : Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R (v ^ 2) →ₐ[R] Canon.Skein.ReducedStatedSkeinAlgebra S v,
      ∀ x, g (ψ x) = B.shiftHom v x := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  obtain ⟨f, hf⟩ := exists_algHom_of_movesForward (isPunctured_punctured hS)
    (Manifold.Orientation.ofOther S.orientation) (-Manifold.Orientation.ofOther S.orientation) R v
  obtain ⟨π, hπ⟩ := exists_statedSkeinHom S v
  refine ⟨π.comp f, (forall_isSlid_iff B hS hπ hψ).1 fun T T₁ h => ?_⟩
  obtain ⟨Φ, hΦ, he⟩ := h.exists_movesForward
  exact congrArg π (hf Φ hΦ T T₁ h.1 he)

end Links5
