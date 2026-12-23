import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.SatakeTheory.Existence.Framed.StartFrames
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts

/-!
# Frames of the first bundle of a chain

A section of the first bundle of a chain is a frame of the chain, if its operation is connected, as
the operation with one step is.

## Main results

* `SatakeTheory.isConnectedHecke_identity`
* `SatakeTheory.LocalHecke.nonempty_startFrame`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsStatement.FactorisationOperation (identity Label)
open SatakeTheory.OneLabel (HasFrame chainsOver cutAt)

namespace SatakeTheory

/-- The operation with one step is connected. -/
theorem isConnectedHecke_identity : IsConnectedHecke (identity (heckeColour.{u} 0)) :=
  ⟨rfl, fun i j => by
    have : Subsingleton (Label (identity (heckeColour.{u} 0))) :=
      inferInstanceAs (Subsingleton (Fin 1))
    rw [Subsingleton.elim i j]⟩

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Over (Spec (.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A section of the first bundle is a frame. -/
theorem nonempty_startFrame {ρ : FactorisationOperation.{u + 1}} (hρ : IsConnectedHecke ρ)
    {b : (chainsOver k H X ρ).obj}
    (h : HasFrame b.1 (aroundAll (cutAt (ChainPoint.startNode hρ.isHecke) b) ∅)) :
    Nonempty (StartFrame b.1) := by
  obtain ⟨b, rfl⟩ := b
  exact ⟨⟨hρ, h.choose, h.choose_spec⟩⟩

end LocalHecke

end SatakeTheory

end
