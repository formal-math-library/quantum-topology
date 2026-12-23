import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.PresentedPair
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Descending

/-!
# Generators over the discs of Morse windows

Codes that come by moves and one list of strips from crossingless codes which join their ends alike
with one circle in all have a generator of characteristic one, and those from crossingless codes
as before and after a saddle one of characteristic minus one. These are the codes of the fillings
of the disc of a layered Morse window at its two times.

## Main results

* `hasGenerator_of_alike_presentations`, `hasGenerator_of_saddle_presentations`;
* `hasGenerator_of_layeredWindow`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram

variable {n m : ℕ} {T T' : VirtualTangleDiagram m}

/-- Codes presented from crossingless ones joined alike with one circle in all have a generator of
characteristic one. -/
theorem hasGenerator_of_alike_presentations (hn : 0 < n)
    (h : HavePresentations AreAlikeJoined T T') : HasGenerator n T T' 1 := by
  obtain ⟨D₀, D₀', D, D', Bs, -, -, hc, hc', hε, ⟨hfree, hedge⟩, hBs, hs, hs', he, he'⟩ := h
  have : IsEmpty (Fin D₀.numCrossings) := hc ▸ Fin.isEmpty'
  have : IsEmpty (Fin D₀'.numCrossings) := hc' ▸ Fin.isEmpty'
  have key := hasGenerator_of_partner_eq (n := n) hn (D := D₀) (D' := D₀') hε <| funext fun i => by
    obtain ⟨j, hj, hj'⟩ := hedge i
    rw [edge_inr] at hj hj'
    exact (Sum.inr_injective hj').trans (Sum.inr_injective hj).symm
  rw [show (D₀.numFreeCircles : ℤ) + D₀'.numFreeCircles = 1 by exact_mod_cast hfree] at key
  exact key.of_presentations hn hBs hs hs' he he'

/-- Codes presented from crossingless ones joined as before and after a saddle have a generator of
characteristic minus one. -/
theorem hasGenerator_of_saddle_presentations (hn : 0 < n)
    (h : HavePresentations AreSaddleJoined T T') : HasGenerator n T T' (-1) := by
  obtain ⟨D₀, D₀', D, D', Bs, -, -, hc, hc', hε,
    ⟨hf, hf', i₀, i₁, j₀, j₁, h₀, h₁, hi, hj, hi', -, hrest⟩, hBs, hs, hs', he, he'⟩ := h
  have : IsEmpty (Fin D₀.numCrossings) := hc ▸ Fin.isEmpty'
  have : IsEmpty (Fin D₀'.numCrossings) := hc' ▸ Fin.isEmpty'
  rw [edge_inr] at hi hj hi'
  have key := KhovanovRozansky.hasGenerator_of_saddle (n := n) hn (D := D₀) (D' := D₀') hε h₀
    (by rwa [Sum.inr_injective hi]) (Sum.inr_injective hi') fun x hx₀ hx₁ hy₀ hy₁ => by
      rw [Sum.inr_injective hi] at hx₁
      rw [Sum.inr_injective hj] at hy₁
      obtain ⟨y, hy, hy'⟩ := hrest x hx₀ hx₁ hy₀ hy₁
      rw [edge_inr] at hy hy'
      exact (Sum.inr_injective hy').trans (Sum.inr_injective hy).symm
  rw [hf, hf', Nat.cast_zero, zero_add, zero_sub] at key
  exact key.of_presentations hn hBs hs hs' he he'

variable {L₀ L₁ : Link} {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- **The fillings of the disc of a layered Morse window have a generator** of the degree of its
critical point, where their codes have such presentations. -/
theorem hasGenerator_of_layeredWindow (hn : 0 < n) (h : G.IsLayeredWindow c r a b)
    (hX : (∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
        IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) →
      HavePresentations AreAlikeJoined T T')
    (hS : (∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
        ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) →
      HavePresentations AreSaddleJoined T T')
    {d : ℤ} (hd : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) :
    HasGenerator n T T' d := by
  obtain ⟨p, hp, hnd, hall, -⟩ := h.exists_critical
  rcases hd p hp hnd.1 with ⟨rfl, hpe⟩ | ⟨rfl, hps⟩
  · exact hasGenerator_of_alike_presentations hn (hX fun q hq hqc => hall q hq hqc ▸ hpe)
  · exact hasGenerator_of_saddle_presentations hn (hS fun q hq hqc => hall q hq hqc ▸ hps)

end Canon.LinkHomology.KhovanovRozansky

end
