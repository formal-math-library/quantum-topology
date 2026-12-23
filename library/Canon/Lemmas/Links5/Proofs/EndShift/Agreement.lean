/-
The homomorphism that moves the ends off the marked points is the slide of links.
-/
import Canon.Bridge.Proofs.Manifold.PuncturedOrientation
import Canon.Bridge.Proofs.MullerSkein.Comparison
import Canon.Lemmas.Links5.Proofs.EndShift.Existence
import Canon.Lemmas.Links5.Proofs.EndShift.ShiftHom
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Relators
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc

/-!
# The two homomorphisms that move the ends off the marked points

The skein algebra of links maps to that of marked tangles of bands, and the reduced stated skein
algebras of bands and of framed curves are isomorphic.  Between them the homomorphism that moves the
ends of tangles off the marked points is the slide of the ends of links.

## Main results

* `Links5.exists_reducedSkeinEquiv`: the isomorphism of the reduced stated skein algebras.
* `Links5.exists_algHom_eq_shiftHom`: the homomorphisms that move the ends agree.
-/

open scoped Manifold ContDiff
open Canon Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes Published5

noncomputable section

namespace Links5

/-- The reduced stated skein algebras of bands and of framed curves are isomorphic, over the
orientation that the punctured surface has as an open subset. -/
theorem exists_reducedSkeinEquiv (S : Canon.MarkedSurface) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ ρ : Skein.ReducedStatedSkein
        ((Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured) R v ≃ₐ[R]
          Canon.Skein.ReducedStatedSkeinAlgebra S v,
      ∀ α T, Thickens α T → ρ (Skein.ReducedStatedSkein.ofStatedSkein _ R v
        (Skein.StatedSkein.mk _ R v T)) = Canon.Skein.ReducedStatedSkeinAlgebra.mk S v α := by
  rw [S.restrictOpens_punctured]
  exact ⟨reducedSkeinEquiv (hasSameRelations _ v) (image_badArcs _),
    fun _ _ => reducedSkeinEquiv_mk _ _⟩

/-- **The homomorphisms that move the ends off the marked points agree.**  Between the maps from the
skein algebra of links to that of tangles and from the reduced stated skein algebra of bands to that
of framed curves, the homomorphism that moves the ends of tangles is the slide of links. -/
theorem exists_algHom_eq_shiftHom {S : Canon.MarkedSurface} (B : ShiftBoxes S)
    (hS : S.BoundaryMarked) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ (ψ : MullerAlgebra S R v →ₐ[R] Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R (v ^ 2))
      (f : Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
          (S.marked : Set S.carrier) R (v ^ 2) →ₐ[R]
        Skein.ReducedStatedSkein
          ((Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured) R v)
      (ρ : Skein.ReducedStatedSkein
          ((Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured) R v ≃ₐ[R]
        Canon.Skein.ReducedStatedSkeinAlgebra S v),
      (∀ L, ψ (MullerAlgebra.mk R v L) =
        liftValue hS (Manifold.Orientation.ofOther S.orientation) v L) ∧
      (∀ T T₁, IsSlid T T₁ → f (Skein.MullerSkein.mk _ _ R (v ^ 2) T) =
        Skein.ReducedStatedSkein.ofStatedSkein _ R v (Skein.StatedSkein.mk _ R v T₁)) ∧
      (∀ α T, Thickens α T → ρ (Skein.ReducedStatedSkein.ofStatedSkein _ R v
        (Skein.StatedSkein.mk _ R v T)) = Canon.Skein.ReducedStatedSkeinAlgebra.mk S v α) ∧
      ∀ x, ρ (f (ψ x)) = B.shiftHom v x := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  obtain ⟨ψ, hψ⟩ := (hasLiftExchange hS v).exists_liftHom
  obtain ⟨f, hf⟩ := exists_algHom_of_movesForward (isPunctured_punctured hS)
    (Manifold.Orientation.ofOther S.orientation) (-Manifold.Orientation.ofOther S.orientation) R v
  obtain ⟨ρ, hρ⟩ := exists_reducedSkeinEquiv S v
  have key : ∀ T T₁, IsSlid T T₁ → (Skein.ReducedStatedSkein.ofStatedSkein _ R v).comp f
      (Skein.MullerSkein.mk _ _ R (v ^ 2) T) =
        Skein.ReducedStatedSkein.ofStatedSkein _ R v (Skein.StatedSkein.mk _ R v T₁) :=
    fun T T₁ h => by
      obtain ⟨Φ, hΦ, he⟩ := h.exists_movesForward
      exact congrArg _ (hf Φ hΦ T T₁ h.1 he)
  exact ⟨ψ, _, ρ, hψ, key, hρ, (forall_isSlid_iff B hS
    (π := ρ.toAlgHom.comp (Skein.ReducedStatedSkein.ofStatedSkein _ R v)) hρ hψ
    (g := ρ.toAlgHom.comp ((Skein.ReducedStatedSkein.ofStatedSkein _ R v).comp f))).1
      fun T T₁ h => congrArg ρ (key T T₁ h)⟩

end Links5
