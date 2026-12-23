/-
The standard maps in the word Torelli group.
-/
import Canon.Lemmas.StableMappingClass.Johnson.Tau
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps

/-!
# The standard maps in the word Torelli group

A separating twist about consecutive handles is trivial modulo the term `2` of the lower central
series, so it lies in the kernel of the Johnson homomorphism.  The bounding pair maps act
trivially on exponent vectors.

## Main results

* `StableMappingClass.Johnson.sepTwist_mem_ker_tau`.
* `StableMappingClass.Johnson.bpMap_mem_wordTorelli`.
-/

open scoped commutatorElement IsMulCommutative
open Surface.Johnson (Homology Values wordStabilizer form bracket val expo cls cls_commutator
  val_zero val_add trilinear form_single J_entries expo_of expo_mul expo_inv expo_one)
open StableMappingClass.Torelli

noncomputable section

namespace StableMappingClass.Johnson

variable {g : ℕ}

/-- The class of a conjugate is shifted by the bracket of the exponent vectors. -/
theorem cls_conj (w x : FreeGroup (Fin g ⊕ Fin g)) :
    cls (w * x * w⁻¹) = val (bracket (expo w) (expo x)) * cls x := by
  rw [← cls_commutator, ← map_mul]
  congr 1
  simp [commutatorElement_def]

/-- The exponent vector of a commutator vanishes. -/
theorem expo_commutator (x y : FreeGroup (Fin g ⊕ Fin g)) : expo ⁅x, y⁆ = 0 := by
  rw [commutatorElement_def, expo_mul, expo_mul, expo_mul, expo_inv, expo_inv]
  abel

/-- The exponent vector of the word of a block vanishes. -/
theorem expo_seg (p q : ℕ) : expo (seg g p q) = 0 := by
  rcases le_total q p with h | h
  · rw [seg_of_le h, expo_one]
  · induction q, h using Nat.le_induction with
    | base => rw [seg_of_le le_rfl, expo_one]
    | succ q hq ih => rw [seg_succ hq, expo_mul, ih, expo_commutator, add_zero]

/-- The exponent vectors of the two generators of a handle. -/
theorem expo_handle (i : Fin g) :
    expo (handleA g i) = Finsupp.single (.inl i) 1 ∧
      expo (handleB g i) = Finsupp.single (.inr i) 1 := by
  simp [handleA, handleB]

/-- The generators are the handle elements. -/
theorem of_eq_handle (i : Fin g) :
    (FreeGroup.of (.inl i) : FreeGroup (Fin g ⊕ Fin g)) = handleA g i ∧
      (FreeGroup.of (.inr i) : FreeGroup (Fin g ⊕ Fin g)) = handleB g i := by
  simp [handleA, handleB]

/-- An element of the stabiliser is in the word Torelli group when it moves no exponent vector of
a generator. -/
theorem mem_wordTorelli_of_handles {α : wordStabilizer g}
    (h : ∀ i < g, expo ((α : MulAut (HandleFree g)) (handleA g i)) = expo (handleA g i) ∧
      expo ((α : MulAut (HandleFree g)) (handleB g i)) = expo (handleB g i)) :
    (α : MulAut (HandleFree g)) ∈ wordTorelli g := by
  refine mem_wordTorelli_iff.2 ⟨α.2, fun f => ?_⟩
  induction f using FreeGroup.induction_on with
  | C1 => rw [map_one]
  | of x =>
    rcases x with i | i
    · rw [(of_eq_handle i).1]
      exact (h i i.isLt).1
    · rw [(of_eq_handle i).2]
      exact (h i i.isLt).2
  | inv_of x hx => rw [map_inv, expo_inv, expo_inv, hx]
  | mul a b ha hb => rw [map_mul, expo_mul, expo_mul, ha, hb]

/-- Separating twists lie in the word Torelli group. -/
theorem sepTwist_mem_wordTorelli (p q : ℕ) (hq : q ≤ g) :
    (sepTwist p q hq : MulAut (HandleFree g)) ∈ wordTorelli g := by
  refine mem_wordTorelli_of_handles fun i hi => ?_
  by_cases h : p ≤ i ∧ i < q
  · rw [(sepTwist_mem h.1 h.2).1.1, (sepTwist_mem h.1 h.2).1.2]
    simp [expo_seg]
  · rw [(sepTwist_out hi (by omega)).1.1, (sepTwist_out hi (by omega)).1.2]
    exact ⟨rfl, rfl⟩

/-- Bounding pair maps lie in the word Torelli group. -/
theorem bpMap_mem_wordTorelli (p h : ℕ) (hh : h < g) :
    (bpMap p h hh : MulAut (HandleFree g)) ∈ wordTorelli g := by
  refine mem_wordTorelli_of_handles fun i hi => ?_
  by_cases hm : p ≤ i ∧ i < h
  · rw [(bpMap_mem hm.1 hm.2).1.1, (bpMap_mem hm.1 hm.2).1.2]
    constructor <;> simp only [expo_mul, expo_inv] <;> abel
  · by_cases hp : p ≤ i ∧ i = h
    · obtain ⟨hp, rfl⟩ := hp
      rw [(bpMap_pivot hp).1.1, (bpMap_pivot hp).1.2, expo_mul, expo_seg, zero_add]
      exact ⟨rfl, rfl⟩
    · rw [(bpMap_out hi (by omega)).1.1, (bpMap_out hi (by omega)).1.2]
      exact ⟨rfl, rfl⟩

/-- **Separating twists have value zero.** -/
theorem sepTwist_mem_ker_tau (p q : ℕ) (hq : q ≤ g) :
    (⟨_, sepTwist_mem_wordTorelli p q hq⟩ : wordTorelli g) ∈ (tau g).ker := by
  refine mem_ker_tau_of_generators _ ?_
  rintro (i | i)
  all_goals
    first
    | rw [(of_eq_handle i).1]
    | rw [(of_eq_handle i).2]
    by_cases h : p ≤ (i : ℕ) ∧ (i : ℕ) < q
  · show cls ((sepTwist p q hq : MulAut (HandleFree g)) _) = _
    rw [(sepTwist_mem h.1 h.2).1.1, cls_conj, expo_seg, map_zero, LinearMap.zero_apply, val_zero,
      one_mul]
  · show cls ((sepTwist p q hq : MulAut (HandleFree g)) _) = _
    rw [(sepTwist_out i.isLt (by omega)).1.1]
  · show cls ((sepTwist p q hq : MulAut (HandleFree g)) _) = _
    rw [(sepTwist_mem h.1 h.2).1.2, cls_conj, expo_seg, map_zero, LinearMap.zero_apply, val_zero,
      one_mul]
  · show cls ((sepTwist p q hq : MulAut (HandleFree g)) _) = _
    rw [(sepTwist_out i.isLt (by omega)).1.2]

end StableMappingClass.Johnson
