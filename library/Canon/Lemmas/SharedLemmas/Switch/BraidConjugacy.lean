import Canon.Braid.BandWord
import Canon.Lemmas.SharedLemmas.Switch.BraidConjugacy.Decision
import Canon.Lemmas.Braid.DualSummit
import Canon.Lemmas.Braid.WordProblem

/-!
# The conjugacy problem of the braid groups, with one notion of cycling

The theorem `Braid.conjugacy_problem_decidable` on the band generators and the element `δ_n`, proved
with `Garside.IsCycling` and `Garside.IsDecycling`, the cycling and the decycling of left-canonical
forms, in every step. The first proof in the library works with a second notion of cycling, defined
by greatest lower bounds in the prefix order.
-/

namespace SharedLemmas.BraidConjugacy

open Braid

/-- Every braid is the braid of a word in the band generators and their inverses. -/
theorem bandMk_surjective {n : ℕ} (hn : 2 ≤ n) : Function.Surjective (bandMk n) := by
  rw [← MonoidHom.range_eq_top, ← top_le_iff, ← (dualSummitHyp n hn).gen, Subgroup.closure_le]
  rintro _ ⟨t, s, -, rfl⟩
  exact ⟨FreeGroup.of (t, s), FreeGroup.lift_apply_of⟩

end SharedLemmas.BraidConjugacy

namespace Braid

open SharedLemmas.BraidConjugacy

/-- **Decidability of the conjugacy problem through super summit sets** (Birman, Ko and Lee,
Theorems 5.1 and 5.2 with the algorithm that follows them), proved again from the left-canonical
form alone.

Route: as in Birman, Ko and Lee, section 5. Cycling and decycling are functions, because the
left-canonical form is unique; their iterates repeat, because neither lowers the infimum or raises
the supremum (`exists_lt_iterate_eq`); a repeat of cycling has the greatest infimum of its conjugacy
class by the argument of ElRifai and Morton, and a repeat of decycling the least supremum
(`iterate_mem_superSummitSet`); the super summit set is swept out by conjugation with canonical
factors, by convexity (`superSummitSet_eq_sInter`). The left-canonical form of a word is found by a
bounded search, and infimum, supremum, cycling and decycling are read off it. Departures: decycling
is treated as the cycling of the inverse (`isCycling_inv_of_isDecycling`); and conjugacy is decided
by two searches side by side, for a conjugating word and for a finite set of conjugates of one
braid that is closed under bounded conjugation with canonical factors and misses the other
(`computablePred_isConj`). -/
theorem conjugacy_problem_decidable_switched (n : ℕ) (hn : 2 ≤ n) :
    ∃ c d : BraidGroup n → BraidGroup n,
      (∀ W W' : BraidGroup n,
        Garside.IsCycling (bandGenerators n) (dualGarside n) W W' ↔ W' = c W) ∧
      (∀ W W' : BraidGroup n,
        Garside.IsDecycling (bandGenerators n) (dualGarside n) W W' ↔ W' = d W) ∧
      (∃ cw dw : List ((Fin n × Fin n) × Bool) → List ((Fin n × Fin n) × Bool),
        Computable cw ∧ Computable dw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            bandMk n (FreeGroup.mk (cw w)) = c (bandMk n (FreeGroup.mk w)) ∧
              bandMk n (FreeGroup.mk (dw w)) = d (bandMk n (FreeGroup.mk w))) ∧
      (∃ infw supw : List ((Fin n × Fin n) × Bool) → ℤ,
        Computable infw ∧ Computable supw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            infw w =
                Garside.inf (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w)) ∧
              supw w =
                Garside.sup (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w))) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        bandMk n (FreeGroup.mk p.1) = bandMk n (FreeGroup.mk p.2)) ∧
      (Garside.simples (bandGenerators n) (dualGarside n)).Finite ∧
      (∀ W : BraidGroup n,
        (∃ i j : ℕ, i < j ∧ c^[i] W = c^[j] W) ∧ ∃ k l : ℕ, k < l ∧ d^[k] W = d^[l] W) ∧
      (∀ (W V W' V' : BraidGroup n) (i j k l i' j' k' l' : ℕ),
        i < j → c^[i] W = c^[j] W → k < l → d^[k] (c^[j] W) = d^[l] (c^[j] W) →
        W' = d^[l] (c^[j] W) →
        i' < j' → c^[i'] V = c^[j'] V → k' < l' → d^[k'] (c^[j'] V) = d^[l'] (c^[j'] V) →
        V' = d^[l'] (c^[j'] V) →
          W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) W ∧
          V' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V ∧
          ((Garside.inf (bandGenerators n) (dualGarside n) W' ≠
                Garside.inf (bandGenerators n) (dualGarside n) V' ∨
              Garside.sup (bandGenerators n) (dualGarside n) W' ≠
                Garside.sup (bandGenerators n) (dualGarside n) V') →
            ¬∃ X : BraidGroup n, X⁻¹ * W * X = V) ∧
          (Garside.superSummitSet (bandGenerators n) (dualGarside n) V).Finite ∧
          Garside.superSummitSet (bandGenerators n) (dualGarside n) V =
            ⋂₀ {T : Set (BraidGroup n) | V' ∈ T ∧
              ∀ X ∈ T, ∀ A ∈ Garside.simples (bandGenerators n) (dualGarside n),
                Garside.inf (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                    Garside.inf (bandGenerators n) (dualGarside n) V' →
                  Garside.sup (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                      Garside.sup (bandGenerators n) (dualGarside n) V' →
                    A⁻¹ * X * A ∈ T} ∧
          ((∃ X : BraidGroup n, X⁻¹ * W * X = V) ↔
            W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V)) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        ∃ X : BraidGroup n,
          X⁻¹ * bandMk n (FreeGroup.mk p.1) * X = bandMk n (FreeGroup.mk p.2)) := by
  have h := dualSummitHyp n hn
  have hφ := bandMk_surjective hn
  have heq : PrimrecPred fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
      bandMk n (FreeGroup.mk p.1) = bandMk n (FreeGroup.mk p.2) := primrecPred_bandWord_eq n
  have hconj : ∀ W V : BraidGroup n, (∃ X : BraidGroup n, X⁻¹ * W * X = V) ↔ IsConj W V :=
    fun W V => ((Equiv.inv _).exists_congr fun X => by simp).trans isConj_iff.symm
  choose c hc hc' using existsUnique_isCycling h
  choose d hd hd' using existsUnique_isDecycling h
  obtain ⟨cw, hcw, hcws⟩ := exists_primrec_cycling h hφ heq
  obtain ⟨dw, hdw, hdws⟩ := exists_primrec_decycling h hφ heq
  refine ⟨c, d, fun W W' => ⟨hc' W W', fun e => e ▸ hc W⟩,
    fun W W' => ⟨hd' W W', fun e => e ▸ hd W⟩,
    ⟨cw, dw, hcw.to_comp, hdw.to_comp, fun w => ⟨hc' _ _ (hcws w), hd' _ _ (hdws w)⟩⟩,
    ⟨_, _, (primrec_inf h hφ heq).to_comp, (primrec_sup h hφ heq).to_comp, fun w => ⟨rfl, rfl⟩⟩,
    heq.computablePred, h.finite_simples, fun W => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨j, hj, hrep⟩ := exists_lt_iterate_eq h (fun W => bounds_of_isCycling h (hc W))
      (le_refl _)
    exact ⟨_, j, hj, hrep⟩
  · obtain ⟨j, hj, hrep⟩ := exists_lt_iterate_eq h (fun W => bounds_of_isDecycling h (hd W))
      (le_refl _)
    exact ⟨_, j, hj, hrep⟩
  · intro W V W' V' i j k l i' j' k' l' hij hW hkl hW' hWeq hij' hV hkl' hV' hVeq
    have hWm : W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) W := by
      rw [hWeq, ← hW', ← hW]
      exact iterate_mem_superSummitSet h hc hd hij hW hkl (by rw [hW, hW'])
    have hVm : V' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V := by
      rw [hVeq, ← hV', ← hV]
      exact iterate_mem_superSummitSet h hc hd hij' hV hkl' (by rw [hV, hV'])
    simp only [hconj]
    exact ⟨hWm, hVm, not_isConj_of_inf_ne_or_sup_ne hWm hVm, h.superSummitSet_finite V,
      superSummitSet_eq_sInter h hVm, isConj_iff_mem_superSummitSet hWm⟩
  · simp only [hconj]
    exact computablePred_isConj h hφ heq

end Braid
