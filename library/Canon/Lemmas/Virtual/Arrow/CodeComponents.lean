/-
The number of components of a signed Gauss code under the moves.
-/
import Canon.Lemmas.Virtual.Arrow.CodeMoves

/-!
# The components of a signed Gauss code

The components of a code are the cycles of its successor permutation and the components without
crossings.  Renaming, removing crossings and exchanging the passages along a triangle keep their
number.

* `Virtual.Arrow.componentCount`: the number of components.
* `Virtual.Arrow.componentCount_of_embeds`, `Virtual.Arrow.componentCount_of_deletion`,
  `Virtual.Arrow.componentCount_of_conj`: it is kept.
-/

open Equiv Finset Reidemeister

namespace Virtual.Arrow

variable {C C₀ : Type*} [Fintype C] [DecidableEq C] [Fintype C₀] [DecidableEq C₀]

/-- The number of components of a code. -/
def componentCount (G : GaussCode C) : ℕ := Diagram.numCycles G.nxt + G.loops

/-- A renaming of the crossings keeps the number of components. -/
theorem componentCount_of_embeds {G₀ : GaussCode C₀} {G : GaussCode C} {φ : C₀ → C}
    (h : G₀.Embeds G φ) (hφ : Function.Surjective φ) : componentCount G = componentCount G₀ := by
  let e : C₀ × Bool ≃ C × Bool :=
    Equiv.prodCongr (Equiv.ofBijective φ ⟨h.1, hφ⟩) (Equiv.refl Bool)
  have := congrArg Multiset.card
    (cycleSums_of_equiv e (φ := G.nxt) (ψ := G₀.nxt) (g := fun _ => 0) fun p => h.2.1 p)
  rw [card_cycleSums, card_cycleSums] at this
  rw [componentCount, componentCount, this, h.2.2.2]

/-- Removing crossings keeps the number of components: those left without crossings are counted
among the components without crossings. -/
theorem componentCount_of_deletion {G₀ : GaussCode C₀} {G : GaussCode C} {cs : List C}
    {φ : C₀ → C} (h : G₀.Embeds (G.killList cs) φ) (hcs : cs.Nodup)
    (hrange : ∀ c, c ∈ cs ↔ ∀ b, φ b ≠ c) : componentCount G = componentCount G₀ := by
  have hn := numCycles_of_straight (σ := G.nxt) (R := GaussCode.passagesOf cs) (σ₀ := G₀.nxt)
    (ι := fun q : C₀ × Bool => (φ q.1, q.2)) (GaussCode.nodup_passagesOf hcs)
    (fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (h.1 hq.1) hq.2)
    (fun q => by
      rw [GaussCode.mem_passagesOf, hrange]
      refine ⟨fun hq x hx => hq x.1 (congrArg Prod.fst hx), fun hq b hb => hq (b, q.2) ?_⟩
      exact Prod.ext hb rfl)
    fun x => by rw [← GaussCode.killList_nxt]; exact h.2.1 x
  rw [componentCount, componentCount, hn, h.2.2.2, GaussCode.killList_loops]
  omega

omit [Fintype C₀] [DecidableEq C₀] in
/-- Exchanging passages keeps the number of components. -/
theorem componentCount_of_conj {G G' : GaussCode C} (π : Perm (C × Bool))
    (hnxt : ∀ q, G'.nxt (π q) = π (G.nxt q)) (hloops : G'.loops = G.loops) :
    componentCount G' = componentCount G := by
  have := congrArg Multiset.card
    (cycleSums_of_equiv π (φ := G'.nxt) (ψ := G.nxt) (g := fun _ => 0) hnxt)
  rw [card_cycleSums, card_cycleSums] at this
  rw [componentCount, componentCount, this, hloops]

end Virtual.Arrow
