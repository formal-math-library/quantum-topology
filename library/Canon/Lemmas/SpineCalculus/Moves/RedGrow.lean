/-
Absorbing commutes with growing.
-/
import Canon.Lemmas.SpineCalculus.Moves.Grow
import Canon.Lemmas.SpineCalculus.Moves.RerouteFlip

/-!
# Absorbing commutes with growing

The face at which a mark is absorbed has a vertex at the mark, so it is not the side across which
the star grows. It survives the growing move, and the rerouted triangulations differ by the same
2–3 move, up to a renaming.

## Main results

* `SpineCalculus.LinkedTriangulation.Marked.Red.exists_flip_of_grow`: absorption after growing.
-/

open TuraevViro SpineCalculus.Flip

noncomputable section

namespace SpineCalculus.LinkedTriangulation.Marked

variable {M : Type*} [TopologicalSpace M] [T2Space M] {P Q : Marked M}

private theorem exists_name_ne : ∀ a b : Fin 5, ∃ q ∈ polesᶜ, q ≠ a ∧ q ≠ 0 ∧ q ≠ b := by
  decide

/-- After a growing move the mark is still absorbed, and the two absorptions differ by a 2–3 move
up to a renaming. -/
theorem Red.exists_flip_of_grow {x : LinkedTriangulation M} (h : P.Red x) (g : Grow P Q) :
    ∃ y, Q.Red y ∧ ∃ (t : x.FlipSite poles) (ord : ↥polesᶜ → Equiv.Perm (Fin 4)),
      Nonempty (Carrying (Homeomorph.refl M) (t.flip ord) y) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨hm, s, ord, hs, ⟨C⟩⟩ := g
  have hnr : ∀ e, ¬ s.toPatch.Removed e := fun e => s.toPatch.not_removed (by decide) e
  obtain ⟨c', hc', he⟩ := s.exists_reroute_flip ord c (hnr _) (hnr _) fun p hp => by
    obtain rfl | rfl := eq_nearPole_or_farPole p
    · have h0 : c.mid = place 1 (s.order nearPole) 0 := by
        refine cornerPoint_injective P.base.quasiRegular c.tet ?_
        refine Eq.trans (hc.trans hs.cornerPoint_eq.symm) ?_
        rw [hp]
      rw [show name ((nearPole : ↥poles) : Fin 5) (s.order nearPole) c.mid = 0 by
        rw [h0]; exact name_place _ (by decide)]
      exact exists_name_ne _ _
    · exact absurd hc (fun e => hs.cornerPoint_ne c.mid ((congrArg (cornerPoint P.base.quasiRegular
        · c.mid) hp).trans e))
  have hr : (P.grown s ord).Red c'.reroute := ⟨c', hc'.trans hc, rfl⟩
  obtain ⟨y, hy, ⟨D⟩⟩ := hr.of_carrying C hm
  exact ⟨y, hy, s.rerouteSite c (hnr _) (hnr _), ord, ⟨he ▸ D⟩⟩

end SpineCalculus.LinkedTriangulation.Marked

end
