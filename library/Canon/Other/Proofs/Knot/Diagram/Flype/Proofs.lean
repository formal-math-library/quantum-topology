import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Knot.Diagram.Flype
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Assembly
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermReadings

/-!
# Proof: the flyping theorem
-/

noncomputable section

namespace Canon

open Flyping

/-- Two reduced alternating diagrams of one prime link are related by flypes and by isotopy in
the sphere.

Route: departs from Kindred's proof, and from that of Menasco and Thistlethwaite, in these
points. His Fact 2.1 is `Flyping.isConnected_of_isPrime` with `Flyping.isReduced_ofDiagram`.
Crossing numbers, writhes and numbers of black faces of the two diagrams agree
(`Flyping.numBlack_ofDiagram_eq`, `Flyping.exists_orientedLayouts`); this uses the invariants of
Jones and Khovanov, where he argues with definite surfaces. In place of his good position of one
surface (his Lemmas 3.3 and 3.26), one homeomorphism carries the negative surface of the second
diagram across the positive one of the first in general position, twisted monotonely along the
link, and the intersection is read as a state in each frame
(`Flyping.FrameCells.exists_readings_of_traces`); by Euler characteristics both have excess at
least the number of black faces less one (`Flyping.FrameCells.Reading.eulerChar_add_le`). His
Theorem 5.4 becomes `Flyping.State.flypeEquiv_code`: a state of that excess has a code flype
equivalent to that of its frame, proved by counting on the two spheres of the state instead of
re-plumbings. His intermediate diagram of the surfaces B' and W (his Theorem 2.30) becomes the
code of the states, which the two readings give as mirror images of each other
(`Flyping.FrameCells.Reading.exists_systemHalfEquiv`, `Flyping.flypeEquiv_of_readings`). -/
theorem flypeEquiv_of_isReduced_isAlternating_proved (L : Link) (hL : L.IsPrime)
    (D D' : UnorientedDiagram) (hD : D.Represents L) (hD' : D'.Represents L)
    (halt : D.IsAlternating) (hred : D.IsReduced) (halt' : D'.IsAlternating)
    (hred' : D'.IsReduced) : D.FlypeEquiv D' := by
  classical
  obtain ⟨hp, hc, -, hn⟩ := isConnected_of_isPrime hD hL hred halt
  obtain ⟨hp', hc', -, hn'⟩ := isConnected_of_isPrime hD' hL hred' halt'
  obtain ⟨S₁, S₂, hlink, Q₁, Q₂, hk⟩ :=
    exists_readings hL hD hD' halt halt' hred hred'
  obtain ⟨ψ, hturn, hlk, hacross⟩ := FrameCells.Reading.exists_systemHalfEquiv
    (isReduced_ofDiagram halt hp hred) (isReduced_ofDiagram halt' hp' hred').mirror hlink.symm Q₁ Q₂
  refine flypeEquiv_of_readings hL hD hD' halt halt' hred hred' Q₁ Q₂ hk ?_ ψ hturn hlk hacross
  have e := Nat.card_congr ψ
  rw [Nat.card_congr (Equiv.subtypeSum (p := fun x => Q₁.state.IsSystemHalf x = true)),
    Nat.card_congr (Equiv.subtypeSum (p := fun x => Q₂.state.IsSystemHalf x = true))] at e
  have hnn := (numBlack_ofDiagram_eq halt halt' hD hD' hL hred hred').1
  simp only [Flyping.Marks.Endpoint, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_fin] at hk ⊢
  simp [Flyping.ArcSystem.IsSystemHalf, Q₁.band_eq, Q₂.band_eq] at e
  omega

end Canon
