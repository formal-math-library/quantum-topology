import Mathlib.GroupTheory.PushoutI

/-!
# Powers in an amalgam

A product of two elements of different factors outside the amalgamated group has no positive power
in the second of these factors.

## Main results

* `Monoid.PushoutI.pow_ne_of`
-/

namespace Monoid.PushoutI

variable {ι H : Type*} {G : ι → Type*} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- In an amalgam a positive power of a product of elements of two factors outside the amalgamated
group does not lie in the second factor. -/
theorem pow_ne_of (hφ : ∀ i, Function.Injective (φ i)) {i j : ι} (hij : i ≠ j) {a : G i} {b : G j}
    (ha : a ∉ (φ i).range) (hb : b ∉ (φ j).range) (m : ℕ) (β : G j) :
    (PushoutI.of i a * PushoutI.of j b : PushoutI φ) ^ (m + 1) ≠ PushoutI.of j β := by
  classical
  have ha1 : a ≠ 1 := fun h => ha (h ▸ one_mem _)
  have hb1 : b ≠ 1 := fun h => hb (h ▸ one_mem _)
  have key : ∀ m, ∃ N : CoprodI.NeWord G i i,
      N.prod = (CoprodI.of a * CoprodI.of b) ^ m * CoprodI.of a ∧
        ∀ g ∈ N.toList, g.2 ∉ (φ g.1).range := by
    intro m
    induction m with
    | zero => exact ⟨.singleton a ha1, by simp, fun g hg => by
      obtain rfl := List.mem_singleton.1 hg
      exact ha⟩
    | succ m ih =>
      obtain ⟨N, hN, hN'⟩ := ih
      refine ⟨(CoprodI.NeWord.singleton a ha1).append hij
        ((CoprodI.NeWord.singleton b hb1).append hij.symm N), ?_, ?_⟩
      · simp [hN, pow_succ', mul_assoc]
      · simp only [CoprodI.NeWord.toList, List.mem_append, List.mem_singleton]
        rintro g (rfl | rfl | hg)
        exacts [ha, hb, hN' g hg]
  have hred : ∀ {i' j'} (N : CoprodI.NeWord G i' j'), (∀ g ∈ N.toList, g.2 ∉ (φ g.1).range) →
      ofCoprodI (φ := φ) N.prod ∉ (base φ).range := by
    intro i' j' N hN h
    have hw := Reduced.eq_empty_of_mem_range hφ (w := N.toWord) hN h
    exact N.toList_ne_nil (congrArg CoprodI.Word.toList hw)
  obtain ⟨N, hN, hN'⟩ := key m
  intro h
  rw [pow_succ, ← mul_assoc, ← eq_mul_inv_iff_mul_eq, ← map_inv, ← map_mul] at h
  have hval : ofCoprodI (φ := φ) N.prod = PushoutI.of j (β * b⁻¹) := by
    simpa [hN, map_mul, map_pow, mul_assoc] using h
  by_cases hβ : β * b⁻¹ ∈ (φ j).range
  · obtain ⟨w, hw⟩ := hβ
    exact hred N hN' ⟨w, by rw [hval, ← hw, of_apply_eq_base]⟩
  · have hβ' : (β * b⁻¹)⁻¹ ∉ (φ j).range := fun h => hβ (inv_mem_iff.1 h)
    refine hred (N.append hij (.singleton (β * b⁻¹)⁻¹ fun h => hβ' (by rw [h]; exact one_mem _)))
      ?_ ?_
    · simp only [CoprodI.NeWord.toList, List.mem_append, List.mem_singleton]
      rintro g (hg | rfl)
      exacts [hN' g hg, hβ']
    · simp [hval]

end Monoid.PushoutI
