import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Interlaced chords

Two chords interlace when the ends of one are separated by those of the other. A set of chords is
regular when its interlacement matrix over the field with two elements is invertible. The smoothing
of all its chords then leaves one circle.

## Main definitions

* `Canon.FiniteType.Interlaced`: two chords with given ends interlace.
* `Canon.FiniteType.markingColour`: the parity of the marked ends up to a place.
* `Canon.FiniteType.IsBalanced`: a marking that marks evenly many chords interlaced with each one.
* `Canon.FiniteType.interlacementWeight`: `1` on regular sets of chords, `0` on the others.
-/

namespace Canon.FiniteType

variable {α β : Type*} [LinearOrder β]

/-- The chords `a` and `b`, with ends at `pos`, interlace: exactly one end of `b` lies between
those of `a`. -/
def Interlaced (pos : α × Bool → β) (a b : α) : Prop :=
  ¬((pos (a, false) < pos (b, false) ↔ pos (b, false) < pos (a, true)) ↔
    (pos (a, false) < pos (b, true) ↔ pos (b, true) < pos (a, true)))

theorem not_interlaced_self (pos : α × Bool → β) (a : α) : ¬Interlaced pos a a := by
  rw [Interlaced, not_not]
  simp only [lt_self_iff_false, false_iff, iff_false]

/-- Whether a point lies between two others does not depend on the order of the two. -/
theorem between_comm {β : Type*} [LinearOrder β] {x x' y : β} (h : x ≠ y)
    (h' : x' ≠ y) : (x' < y ↔ y < x) ↔ (x < y ↔ y < x') := by
  rcases lt_or_gt_of_ne h with h | h <;> rcases lt_or_gt_of_ne h' with h' | h' <;>
    simp [h, h', h.not_gt, h'.not_gt]

/-- Interlacement keeps under a strictly increasing relabelling of the places and exchanges of
the two ends of some chords. -/
theorem interlaced_iff_of_xor {α γ β δ : Type*} [LinearOrder β] [LinearOrder δ]
    {pos : α × Bool → β} {pos' : γ × Bool → δ} {e : γ → α} {g : δ → β}
    (hg : StrictMono g) (hinj : Function.Injective pos') (s : γ → Bool)
    (h : ∀ b γ', pos (e b, γ') = g (pos' (b, xor γ' (s b)))) (a b : γ) :
    Interlaced pos (e a) (e b) ↔ Interlaced pos' a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp only [not_interlaced_self]
  have hne : ∀ i j, pos' (a, i) ≠ pos' (b, j) := fun i j hij =>
    hab (congrArg Prod.fst (hinj hij))
  have hb : ∀ j, (pos' (a, true) < pos' (b, j) ↔ pos' (b, j) < pos' (a, false)) ↔
      (pos' (a, false) < pos' (b, j) ↔ pos' (b, j) < pos' (a, true)) := fun j =>
    between_comm (hne _ _) (hne _ _)
  simp only [Interlaced, h, hg.lt_iff_lt]
  rcases s a <;> rcases s b <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, hb]
  all_goals exact not_congr iff_comm

variable [Fintype α]

/-- The colour of the arc after the place `x`: the parity of the marked ends up to there. -/
def markingColour (pos : α × Bool → β) (p : α → ZMod 2) (x : β) : ZMod 2 :=
  ∑ y with pos y ≤ x, p y.1

theorem markingColour_add (pos : α × Bool → β) (p q : α → ZMod 2) (x : β) :
    markingColour pos (p + q) x = markingColour pos p x + markingColour pos q x :=
  Finset.sum_add_distrib

/-- The colour after an end is the colour before it changed by its mark. -/
theorem markingColour_eq_add {pos : α × Bool → β} (hinj : Function.Injective pos)
    (p : α → ZMod 2) (y : α × Bool) :
    markingColour pos p (pos y) = ∑ z with pos z < pos y, p z.1 + p y.1 := by
  classical
  have h : (Finset.univ.filter fun z => pos z ≤ pos y) =
      insert y (Finset.univ.filter fun z => pos z < pos y) := by
    ext z
    simp [le_iff_lt_or_eq, hinj.eq_iff, or_comm]
  rw [markingColour, h, Finset.sum_insert (by simp), add_comm]

/-- The colours after the two ends of a chord differ by its mark and the marked chords
interlaced with it. -/
theorem markingColour_add_other_end {pos : α × Bool → β} (hinj : Function.Injective pos)
    (p : α → ZMod 2) (a : α) [DecidablePred (Interlaced pos a)] :
    markingColour pos p (pos (a, false)) + markingColour pos p (pos (a, true)) =
      p a + ∑ b with Interlaced pos a b, p b := by
  classical
  rw [markingColour_eq_add hinj, markingColour_eq_add hinj, add_add_add_comm,
    CharTwo.add_self_eq_zero (p a), add_zero]
  have ha : ∑ b with b = a, p b = p a := by rw [Finset.sum_filter]; simp
  rw [← ha, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  by_cases hab : b = a
  · subst hab
    simp only [not_interlaced_self, ↓reduceIte, lt_self_iff_false]
    rcases lt_or_gt_of_ne (hinj.ne (show (b, false) ≠ (b, true) by simp)) with h | h <;>
      simp [h, h.not_gt]
  · have h : ∀ c d, (pos (a, d) < pos (b, c) ↔ ¬pos (b, c) < pos (a, d)) := fun c d =>
      ⟨fun hlt => hlt.not_gt, fun hlt => (not_lt.1 hlt).lt_of_ne fun e =>
        hab (congrArg Prod.fst (hinj e.symm))⟩
    simp only [if_neg hab, Interlaced, h]
    by_cases h₁ : pos (b, false) < pos (a, false) <;>
      by_cases h₂ : pos (b, false) < pos (a, true) <;>
      by_cases h₃ : pos (b, true) < pos (a, false) <;>
      by_cases h₄ : pos (b, true) < pos (a, true) <;>
      simp [h₁, h₂, h₃, h₄, CharTwo.add_self_eq_zero]

open scoped Classical in
/-- The marking `p` is carried by the chords in `J` and marks, for each of them, evenly many of
the chords interlaced with it: it is in the kernel of the interlacement matrix of `J`. -/
def IsBalanced (pos : α × Bool → β) (J : Finset α) (p : α → ZMod 2) : Prop :=
  (∀ a ∉ J, p a = 0) ∧ ∀ a ∈ J, ∑ b with Interlaced pos a b, p b = 0

theorem isBalanced_zero (pos : α × Bool → β) (J : Finset α) : IsBalanced pos J 0 :=
  ⟨fun _ _ => rfl, fun _ _ => Finset.sum_eq_zero fun _ _ => rfl⟩

open scoped Classical in
/-- `1` if the interlacement matrix of the chords in `J` is invertible over the field with two
elements, `0` if not. -/
noncomputable def interlacementWeight (pos : α × Bool → β) (J : Finset α) : ℚ :=
  if ∀ p, IsBalanced pos J p → p = 0 then 1 else 0

theorem interlacementWeight_empty (pos : α × Bool → β) : interlacementWeight pos ∅ = 1 :=
  if_pos fun _ hp => funext fun a => hp.1 a (Finset.notMem_empty a)

theorem interlacementWeight_eq_zero {pos : α × Bool → β} {J : Finset α} {p : α → ZMod 2}
    (hp : IsBalanced pos J p) (h : p ≠ 0) : interlacementWeight pos J = 0 :=
  if_neg fun hall => h (hall p hp)

/-- If no chord inside `S` interlaces one outside, a balanced marking of the part in `S` of a set
is one of the whole set. -/
theorem IsBalanced.of_inter [DecidableEq α] {pos : α × Bool → β} {S J : Finset α}
    (h : ∀ a b, Interlaced pos a b → (a ∈ S ↔ b ∈ S)) {p : α → ZMod 2}
    (hp : IsBalanced pos (J ∩ S) p) : IsBalanced pos J p := by
  classical
  refine ⟨fun a ha => hp.1 a fun h' => ha (Finset.mem_inter.1 h').1, fun a ha => ?_⟩
  by_cases hS : a ∈ S
  · exact hp.2 a (Finset.mem_inter.2 ⟨ha, hS⟩)
  · refine Finset.sum_eq_zero fun b hb => hp.1 b fun h' => hS ?_
    exact (h a b (Finset.mem_filter.1 hb).2).2 (Finset.mem_inter.1 h').2

/-- If no chord inside `S` interlaces one outside, a balanced marking restricts to the part
in `S`. -/
theorem IsBalanced.restrict [DecidableEq α] {pos : α × Bool → β} {S J : Finset α}
    (h : ∀ a b, Interlaced pos a b → (a ∈ S ↔ b ∈ S)) {p : α → ZMod 2}
    (hp : IsBalanced pos J p) : IsBalanced pos (J ∩ S) fun a => if a ∈ S then p a else 0 := by
  classical
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only
    split_ifs with hS
    · exact hp.1 a fun h' => ha (Finset.mem_inter.2 ⟨h', hS⟩)
    · rfl
  · obtain ⟨haJ, haS⟩ := Finset.mem_inter.1 ha
    refine Eq.trans (Finset.sum_congr rfl fun b hb => ?_) (hp.2 a haJ)
    exact if_pos ((h a b (Finset.mem_filter.1 hb).2).1 haS)

/-- If no chord inside `S` interlaces one outside, the weight is the product over the two parts. -/
theorem interlacementWeight_inter_sdiff [DecidableEq α] {pos : α × Bool → β} {S : Finset α}
    (h : ∀ a b, Interlaced pos a b → (a ∈ S ↔ b ∈ S)) (J : Finset α) :
    interlacementWeight pos J =
      interlacementWeight pos (J ∩ S) * interlacementWeight pos (J \ S) := by
  have h' : ∀ a b, Interlaced pos a b → (a ∈ Sᶜ ↔ b ∈ Sᶜ) := fun a b hab => by
    simp only [Finset.mem_compl, h a b hab]
  rw [Finset.sdiff_eq_inter_compl]
  by_cases hJ : ∀ p, IsBalanced pos J p → p = 0
  · rw [interlacementWeight, if_pos hJ, interlacementWeight,
      if_pos fun p hp => hJ p (hp.of_inter h), interlacementWeight,
      if_pos fun p hp => hJ p (hp.of_inter h'), mul_one]
  · push Not at hJ
    obtain ⟨p, hp, hp0⟩ := hJ
    rw [interlacementWeight_eq_zero hp hp0]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hp0
    by_cases hS : a ∈ S
    · rw [interlacementWeight_eq_zero (hp.restrict h)
        (Function.ne_iff.2 ⟨a, by simpa [hS] using ha⟩), zero_mul]
    · rw [interlacementWeight_eq_zero (hp.restrict h')
        (Function.ne_iff.2 ⟨a, by simpa [Finset.mem_compl.2 hS, hS] using ha⟩), mul_zero]

/-- Renaming chords by a map that keeps interlacement keeps the weights. -/
theorem interlacementWeight_map {γ δ : Type*} [Fintype γ] [LinearOrder δ] {pos : α × Bool → β}
    {pos' : γ × Bool → δ} (e : γ ↪ α)
    (h : ∀ a b, Interlaced pos (e a) (e b) ↔ Interlaced pos' a b) (K : Finset γ) :
    interlacementWeight pos (K.map e) = interlacementWeight pos' K := by
  classical
  have hsum : ∀ (p : α → ZMod 2), (∀ b ∉ K.map e, p b = 0) → ∀ a,
      ∑ b with Interlaced pos (e a) b, p b = ∑ b with Interlaced pos' a b, p (e b) := by
    intro p hp a
    simp only [Finset.sum_filter]
    refine (Fintype.sum_of_injective e e.injective (fun b => if Interlaced pos' a b then p (e b)
      else 0) _ (fun b hb => ?_) fun b => ?_).symm
    · rw [hp b fun hK => hb ?_, ite_self]
      obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hK
      exact ⟨c, rfl⟩
    · rw [h]
  by_cases hK : ∀ p, IsBalanced pos' K p → p = 0
  · rw [interlacementWeight, interlacementWeight, if_pos hK, if_pos fun p hp => ?_]
    have := hK (p ∘ e) ⟨fun a ha => hp.1 _ fun h' => ha ((Finset.mem_map' e).1 h'),
      fun a ha => (hsum p hp.1 a).symm.trans (hp.2 _ (Finset.mem_map_of_mem e ha))⟩
    funext b
    by_cases hb : b ∈ K.map e
    · obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hb
      exact congrFun this c
    · exact hp.1 b hb
  · push Not at hK
    obtain ⟨q, hq, hq0⟩ := hK
    have hext : ∀ a, Function.extend e q 0 (e a) = q a := e.injective.extend_apply q 0
    have hout : ∀ b ∉ K.map e, Function.extend e q 0 b = 0 := fun b hb => by
      by_cases hr : ∃ a, e a = b
      · obtain ⟨a, rfl⟩ := hr
        rw [hext]
        exact hq.1 a fun ha => hb (Finset.mem_map_of_mem e ha)
      · exact Function.extend_apply' q _ b hr
    rw [interlacementWeight_eq_zero hq hq0, interlacementWeight_eq_zero (p := Function.extend e q 0)
      ⟨hout, fun b hb => ?_⟩]
    · intro h0
      exact hq0 (funext fun a => (hext a).symm.trans (congrFun h0 _))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      rw [hsum _ hout a]
      simpa only [hext] using hq.2 a ha

end Canon.FiniteType
