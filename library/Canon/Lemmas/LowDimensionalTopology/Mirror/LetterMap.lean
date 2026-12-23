/-
Homomorphisms of mirror groups that keep reflections apart are injective.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Reflection

/-!
# Injective maps of mirror groups

A homomorphism of mirror groups that is injective on the groups mirrored, sends mirrors to
reflections and is injective on reflections carries reduced words to reduced words, so it is
injective.

## Main results

* `LowDimensionalTopology.MirrorGroup.injective_of_injective_reflection`: the criterion.
-/

namespace LowDimensionalTopology.MirrorGroup

variable {G K ι κ : Type*} [Group G] [Group K] {H : ι → Subgroup G} {L : κ → Subgroup K}

/-- **A map of mirror groups that keeps the reflections apart is injective.** -/
theorem injective_of_injective_reflection (Ψ : MirrorGroup H →* MirrorGroup L) (φ : G →* K)
    (hφ : Function.Injective φ) (hincl : ∀ g, Ψ (incl H g) = incl L (φ g))
    (hmirror : ∀ j, ∃ t, Ψ (mirror H j) = reflection L t)
    (hinj : Function.Injective fun s => Ψ (reflection H s)) : Function.Injective Ψ := by
  have hletter : ∀ s : Letter H, ∃ t, Ψ (reflection H s) = reflection L t := by
    rintro ⟨j, q⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨t, ht⟩ := hmirror j
      refine ⟨smulLetter (φ g) t, ?_⟩
      rw [reflection_mk, map_mul, map_mul, map_inv, hincl, ht, incl_mul_reflection,
        mul_inv_cancel_right]
  choose c hc using hletter
  have hcinj : Function.Injective c := fun s t h => hinj (by simp only [hc, h])
  have hword : ∀ l : List (Letter H), Ψ (wordVal H l) = wordVal L (l.map c) := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih => simp [hc, ih]
  rw [injective_iff_map_eq_one]
  intro x hx
  rw [← wordVal_word_mul_incl x, map_mul, hword, hincl] at hx
  have hred : IsReducedWord ((word x).map c) :=
    (List.isChain_map _).2 ((isReducedWord_word x).imp fun _ _ h => hcinj.ne h)
  have hnil := word_wordVal_mul_incl hred (φ (toBase H x))
  rw [hx, ← map_one (incl L), word_incl] at hnil
  rw [← hnil, wordVal_nil, one_mul, ← map_one (incl L)] at hx
  have hg : toBase H x = 1 := hφ (by rw [map_one]; exact injective_incl L hx)
  rw [← wordVal_word_mul_incl x, List.map_eq_nil_iff.1 hnil.symm, hg, wordVal_nil, map_one,
    mul_one]

end LowDimensionalTopology.MirrorGroup
