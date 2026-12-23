/-
The sums of a pulled-back cocycle along closed walks.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.IsoSign
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.PairingClasses

/-!
# Pullbacks along images of loops

When the images of the loops of a component sum as the loops do under a second cocycle, the
pulled-back value is a cocycle with the sums of the part of that second cocycle on the component.

## Main results

* `LowDimensionalTopology.ListedGroup.inComponent_iff`.
* `LowDimensionalTopology.ListedGroup.walkSum_pullback`.
-/

noncomputable section

namespace LowDimensionalTopology.ListedGroup

variable {d : ℕ × List (List ℕ)} {v a b : ℕ} {Q : List (List ℕ)}

/-- The pairs of a component are those of one member that the root reaches. -/
theorem inComponent_iff (h : componentTest d v Q = true) :
    InComponent d Q a b ↔ SameMember d a b ∧ ∃ l, isWalk d v a l :=
  ⟨fun hi => ⟨hi.1, _, isWalk_getD h hi.1.1 hi.2⟩,
    fun ⟨hs, _, hl⟩ => ⟨hs, getD_ne_nil_of_isWalk h hl⟩⟩

/-- The part on a class has the sum of the cocycle on closed walks there and none elsewhere. -/
theorem walkSum_classPart (c : ℕ → ℕ → ℤ) {u : ℕ} {l : List ℕ} (hl : isWalk d u u l) :
    ((∃ m, isWalk d v u m) → walkSum (classPart d v c) l = walkSum c l) ∧
      (¬ (∃ m, isWalk d v u m) → walkSum (classPart d v c) l = 0) := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    exact walkSum_congr hl fun p q hpq ⟨n, hn⟩ =>
      if_pos ⟨hpq, _, (isWalk_append hm hn).1⟩
  · intro hno
    rw [walkSum_congr (c := fun _ _ => 0) (c' := classPart d v c) hl fun p q hpq ⟨n, hn⟩ =>
      if_neg fun hh => hno (hh.2.elim fun m hm =>
        ⟨_, (isWalk_append hm (isWalk_reverse hn).1).1⟩)]
    simp [walkSum]

/-- **The sums of a pullback.** -/
theorem walkSum_pullback (h : componentTest d v Q = true) {c σ : ℕ → ℕ → ℤ}
    (hσ : IsMemberCocycle d σ) {W : ℕ → ℕ → List ℕ}
    (hW : ∀ a b, InComponent d Q a b → walkSum c (W a b) = walkSum σ (edgeLoop Q a b)) :
    IsMemberCocycle d (pullback d Q c W) ∧ ∀ u l, isWalk d u u l →
      walkSum (pullback d Q c W) l = walkSum (classPart d v σ) l := by
  classical
  let f : ℕ → ℤ := fun a => walkSum σ (Q.getD a [])
  have hedge : ∀ a b, InComponent d Q a b →
      walkSum σ (edgeLoop Q a b) = f a + σ a b - f b := by
    intro a b hi
    have hne := (componentTest_iff.1 h).2.2.2 a b hi.1 hi.2
    have ha := isWalk_getD h hi.1.1 hi.2
    have hb := isWalk_getD h hi.1.2.1 hne
    obtain ⟨h₁, -⟩ := isWalk_concat ha hi.1
    obtain ⟨h₂, -⟩ := isWalk_reverse hb
    have heq : Q.getD a [] ++ [b] ++ (Q.getD b []).reverse.tail = edgeLoop Q a b := by
      rw [List.append_assoc, List.singleton_append, ← eq_cons_of_isWalk h₂, edgeLoop]
    rw [← heq, walkSum_append hσ h₁ h₂, walkSum_concat hσ ha hi.1, walkSum_reverse hσ hb]
    ring
  have hval : ∀ a b, SameMember d a b → pullback d Q c W a b =
      classPart d v (fun a b => f a + σ a b - f b) a b := by
    intro a b hab
    by_cases hi : InComponent d Q a b
    · rw [pullback, if_pos hi, hW a b hi, hedge a b hi, classPart,
        if_pos ((inComponent_iff h).1 hi)]
    · rw [pullback, if_neg hi, classPart, if_neg fun hh => hi ((inComponent_iff h).2 hh)]
  have hgauge : IsMemberCocycle d (fun a b => f a + σ a b - f b) :=
    fun m hm p hp q hq r hr h1 h2 h3 => by
      have := hσ m hm p hp q hq r hr h1 h2 h3
      linarith
  refine ⟨fun m hm p hp q hq r hr h1 h2 h3 => ?_, fun u l hl => ?_⟩
  · rw [hval p q ⟨h1, h2, m, hm, hp, hq⟩, hval q r ⟨h2, h3, m, hm, hq, hr⟩,
      hval p r ⟨h1, h3, m, hm, hp, hr⟩]
    exact hgauge.classPart v m hm p hp q hq r hr h1 h2 h3
  · rw [walkSum_congr hl fun p q hpq _ => hval p q hpq]
    by_cases hr : ∃ m, isWalk d v u m
    · rw [(walkSum_classPart _ hl).1 hr, (walkSum_classPart _ hl).1 hr,
        walkSum_gauge f hl fun p q _ _ => rfl]
      ring
    · rw [(walkSum_classPart _ hl).2 hr, (walkSum_classPart _ hl).2 hr]

end LowDimensionalTopology.ListedGroup

end
