import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.Markov.Theorem
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Braided
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Stabilisation

/-!
# Closures of Markov equivalent braids

The closed links of words of Markov equivalent braids are isotopic. A link that is a closure of a
braid is isotopic to a braided link in general position, whose word is Markov equivalent to the
braid by Markov's theorem and whose closed link it is; so closures of Markov equivalent braids are
isotopic.
-/

namespace Canon

namespace BraidGroup

/-- The closed links of words of Markov equivalent braids are isotopic. -/
theorem MarkovEquivalent.isIsotopic_closedLink {m n : ℕ} {v : BraidWord m} {w : BraidWord n}
    (h : MarkovEquivalent (ofWord v) (ofWord w)) : v.closedLink.IsIsotopic w.closedLink := by
  suffices key : ∀ x y : Σ k, BraidGroup k, Relation.EqvGen MarkovMove x y →
      ∀ (a : BraidWord x.1) (b : BraidWord y.1), ofWord a = x.2 → ofWord b = y.2 →
        a.closedLink.IsIsotopic b.closedLink from key _ _ h v w rfl rfl
  intro x y h
  induction h with
  | rel x y h =>
    intro a b ha hb
    cases h with
    | conjugation α β => exact BraidWord.isIsotopic_closedLink_conj α (by rw [hb, ha])
    | stabilization hn β p =>
      exact (BraidWord.isIsotopic_closedLink_stabilization a hn p b (by rw [hb, ha])).symm
    | destabilization hn β p =>
      exact BraidWord.isIsotopic_closedLink_stabilization b hn p a (by rw [ha, hb])
  | refl x => exact fun a b ha hb => BraidWord.isIsotopic_closedLink_of_ofWord_eq (ha.trans hb.symm)
  | symm x y _ ih => exact fun a b ha hb => (ih b a hb ha).symm
  | trans x y z _ _ ih₁ ih₂ =>
    intro a b ha hb
    obtain ⟨c, hc⟩ := ofWord_surjective y.2
    exact (ih₁ a c ha hc).trans (ih₂ c b hc hb)

/-- A closure of the braid of a word is isotopic to the closed link of the word. -/
theorem IsClosure.isIsotopic_closedLink {n : ℕ} {w : BraidWord n} {L : Link}
    (h : IsClosure (ofWord w) L) : L.IsIsotopic w.closedLink := by
  obtain ⟨M, hLM, hb, hg⟩ := L.exists_isIsotopic_isBraided_isGeneric
  obtain ⟨k, u, hu, huM⟩ := hb.exists_isIsotopic_closedLink hg
  exact hLM.trans (huM.trans (hu.markovEquivalent h hLM.symm).isIsotopic_closedLink)

/-- Closures of Markov equivalent braids are isotopic. -/
theorem MarkovEquivalent.isIsotopic {m n : ℕ} {β : BraidGroup m} {γ : BraidGroup n}
    {L L' : Link} (h : MarkovEquivalent β γ) (hL : IsClosure β L) (hL' : IsClosure γ L') :
    L.IsIsotopic L' := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, rfl⟩ := ofWord_surjective γ
  exact hL.isIsotopic_closedLink.trans (h.isIsotopic_closedLink.trans
    hL'.isIsotopic_closedLink.symm)

end BraidGroup

end Canon
