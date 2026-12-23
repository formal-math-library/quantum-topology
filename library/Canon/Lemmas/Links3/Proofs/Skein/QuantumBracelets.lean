/-
Quantum bracelets of integer laminations of a marked surface in the two parts of the library.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main
import Canon.Bridge.Proofs.MullerSkein.Main

/-!
# Quantum bracelets

`Canon.MarkedSurface.IntegerLamination.quantumBracelet` is an element of the algebra of links of a
marked surface; `Skein.MullerSkein.IsBraceletClass` speaks of the skein algebra of framed tangles
whose ends lie over the marked points.  On a triangulated surface with marked points on the boundary
the two algebras are isomorphic, and the quantum bracelets of the one are the bracelet classes of
the other.

## Main results

* `Published3.Links.exists_algEquiv_isBraceletClass_iff`: the isomorphism and its values.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- **Quantum bracelets.**  On a triangulated surface whose marked points lie on the boundary, the
algebra of links is isomorphic to the skein algebra of tangles by an isomorphism that sends a link
to the class of its lifts.  Through it the quantum bracelet of a lamination is the only bracelet
class of the sets of points of its curves with the same weights, and every bracelet class is the
quantum bracelet of some lamination. -/
theorem exists_algEquiv_isBraceletClass_iff (TT : Canon.IdealTriangulation S)
    (hS : S.BoundaryMarked) (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ ψ : MullerAlgebra S R v ≃ₐ[R] Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R (v ^ 2),
      (∀ L, ψ (MullerAlgebra.mk R v L) =
        liftValue hS (Manifold.Orientation.ofOther S.orientation) v L) ∧
      (∀ (X : IntegerLamination S) x, Skein.MullerSkein.IsBraceletClass
          (Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) R v
          X.weightedImage x ↔ x = ψ (X.quantumBracelet R v)) ∧
      ∀ μ x, Skein.MullerSkein.IsBraceletClass (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R v μ x →
          ∃ X : IntegerLamination S, x = ψ (X.quantumBracelet R v) := by
  obtain ⟨ψ, hψ, hL⟩ := TT.exists_bijective_algHom_liftValue hS v
  have hclass := fun X : IntegerLamination S => X.isBraceletClass_weightedImage hS
    (hasLiftExchange hS v) ψ hL fun i j hij => X.not_ambientIsotopic_component hS TT hij
  refine ⟨AlgEquiv.ofBijective ψ hψ, hL, fun X x => ⟨fun hx => ?_, fun h => h ▸ hclass X⟩,
    fun μ x hx => ?_⟩
  · obtain ⟨n, y, hy⟩ := hx.2.2.1
    exact (hx.2.2.2 n y hy).trans ((hclass X).2.2.2 n y hy).symm
  · obtain ⟨X, -, hX⟩ := exists_lamination_of_isBraceletClass hS (hasLiftExchange hS v) ψ hL hx
    exact ⟨X, hX⟩

end Published3.Links
