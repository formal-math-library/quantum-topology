import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Normal sheets

A sheet is normal when on a band about the filled sutures it climbs as a function of the suture
function, all its circles parallel to filled sutures are there, and off the band no leaf caps to a
disc or a coherent annulus. A component of the edge off the band that caps to a sphere is the case
in which there is no such sheet.

## Main definitions

* `Canon.Sutured.Piece.IsNormal`
* `Canon.Sutured.Piece.HasFilledSphere`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Piece N)

/-- On a band about the filled sutures the sheet climbs as a function of the suture function, so
its circles there are parallel and coherent; all circles parallel to filled sutures are there, and
off the band no leaf closes to a disc or a coherent annulus when the filled sutures are capped:
as both signs occur at each circle in the band, incoherence is read on the circles off it. -/
def IsNormal (φ : N → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    P.HasBandRimOfWidth φ δ ∧
    let C := P.rim φ \ P.filledBand δ
    ∀ L x, (x ∈ P.rPlus \ C ∧ L = connectedComponentIn (P.rPlus \ C) x ∨
        x ∈ P.rMinus \ C ∧ L = connectedComponentIn (P.rMinus \ C) x) →
      Disjoint (closure L) (P.sutures \ P.filled) → (closure L ∩ C).Nonempty →
      let c := eulerCharacteristic (closure L) +
        (connectedComponentIn P.filled '' (P.filled ∩ closure L)).ncard
      c < 0 ∨ c = 0 ∧ (∃ a ∈ C ∩ closure L, ∃ᶠ y in 𝓝[L] a, 0 < (φ y).im) ∧
        ∃ b ∈ C ∩ closure L, ∃ᶠ y in 𝓝[L] b, (φ y).im < 0

/-- A component of the edge outside the band about the filled sutures caps to a sphere; then the
filling is a ball. -/
def HasFilledSphere : Prop :=
  ∃ y ∈ P.edge \ P.filledBand 1,
    let K := connectedComponentIn (P.edge \ P.filledBand 1) y
    eulerCharacteristic (closure K) +
      (connectedComponentIn (closure K \ K) '' (closure K \ K)).ncard = 2

variable {P} in
theorem IsNormal.hasBandRim {φ : N → ℂ} (h : P.IsNormal φ) : P.HasBandRim φ :=
  let ⟨δ, hδ, hδ1, hb, _⟩ := h
  ⟨δ, hδ, hδ1, hb⟩

end Canon.Sutured.Piece

end
