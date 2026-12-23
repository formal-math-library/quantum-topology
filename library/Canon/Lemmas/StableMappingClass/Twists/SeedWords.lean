/-
The separating twist of the first handle as a product of twists of that handle.
-/
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Lemmas.StableMappingClass.Twists.HandleTwist

/-!
# The first handle

The separating twist round the first handle is the sixth power of the product of the first chain
twist and the twist `a 0 ↦ a 0 b 0`.

## Main results

* `StableMappingClass.Twists.sepTwist_zero_one_eq`: the separating twist.
* `StableMappingClass.Twists.eq_conj_of_braid`: braiding elements are conjugate.
-/

open scoped commutatorElement

namespace StableMappingClass.Twists

open Surface Surface.Johnson Torelli

variable {g : ℕ}

/-- Of two braiding elements the second is a conjugate of the first. -/
theorem eq_conj_of_braid {G : Type*} [Group G] {x y : G} (h : x * y * x = y * x * y) :
    y = x * y * x * (x * y)⁻¹ := by
  rw [h]
  group

/-- The twist of a handle on the numbered generators. -/
theorem handleTwist_aGen {k : ℕ} (hk : k < g) (i : ℕ) :
    (handleTwist g k : MulAut (HandleFree g)) (handleA g i) =
        (if i = k then handleA g k * handleB g k else handleA g i) ∧
      (handleTwist g k : MulAut (HandleFree g)) (handleB g i) = handleB g i := by
  rcases lt_or_ge i g with hi | hi
  · have h := handleTwist_of (⟨k, hk⟩ : Fin g)
    constructor
    · rw [show handleA g i = genA ⟨i, hi⟩ from dif_pos hi, h]
      rcases eq_or_ne i k with rfl | hne
      · simp [handleA, handleB, hi]
      · simp [hne]
    · rw [show handleB g i = genB ⟨i, hi⟩ from dif_pos hi, h]
      simp
  · simp [handleA_of_le hi, handleB_of_le hi, show i ≠ k by omega]

/-- The first chain twist on the numbered generators. -/
theorem chainTwist_zero_aGen (hg : 0 < g) (i : ℕ) :
    (chainTwist g 0 : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (chainTwist g 0 : MulAut (HandleFree g)) (handleB g i) =
        if i = 0 then handleB g 0 * (handleA g 0)⁻¹ else handleB g i := by
  rcases lt_or_ge i g with hi | hi
  · have h : ∀ x, (chainTwist g 0 : MulAut (HandleFree g)) (FreeGroup.of x) = _ :=
      fun x => chainTwist_even (⟨0, hg⟩ : Fin g) x
    constructor
    · rw [show handleA g i = genA ⟨i, hi⟩ from dif_pos hi, h]
      simp
    · rw [show handleB g i = genB ⟨i, hi⟩ from dif_pos hi, h]
      rcases eq_or_ne i 0 with rfl | hne
      · simp [handleA, handleB, hi]
      · simp [hne]
  · simp [handleA_of_le hi, handleB_of_le hi, show i ≠ 0 by omega]

/-- **The twist round the first handle as a product of twists.** -/
theorem sepTwist_zero_one_eq (hg : 1 ≤ g) :
    Torelli.sepTwist 0 1 hg = (chainTwist g 0 * handleTwist g 0) ^ 6 := by
  refine Torelli.ext_handles fun i hi => ?_
  simp only [pow_succ, pow_zero, one_mul, Subgroup.coe_mul, MulAut.mul_apply]
  have hB := handleTwist_aGen (g := g) (k := 0) hg
  have hA := chainTwist_zero_aGen (g := g) hg
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · have e : (Torelli.sepTwist 0 1 hg : MulAut (HandleFree g)) (handleA g 0) =
          Torelli.seg g 0 1 * handleA g 0 * (Torelli.seg g 0 1)⁻¹ ∧
        (Torelli.sepTwist 0 1 hg : MulAut (HandleFree g)) (handleB g 0) =
          Torelli.seg g 0 1 * handleB g 0 * (Torelli.seg g 0 1)⁻¹ :=
      (Torelli.sepTwist_mem (hq := hg) le_rfl one_pos).1
    rw [e.1, e.2, Torelli.seg_single 0]
    simp [commutatorElement_def, (hB 0).1, (hB 0).2, (hA 0).1, (hA 0).2, mul_assoc]
  · have e : (Torelli.sepTwist 0 1 hg : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
        (Torelli.sepTwist 0 1 hg : MulAut (HandleFree g)) (handleB g i) = handleB g i :=
      (Torelli.sepTwist_out (hq := hg) hi (Or.inr h1)).1
    obtain ⟨bA, bB⟩ := hB i
    obtain ⟨cA, cB⟩ := hA i
    rw [if_neg (by omega)] at bA cB
    simp only [e.1, e.2, bA, bB, cA, cB, and_self]

end StableMappingClass.Twists
